{-# LANGUAGE RecordWildCards  #-}
--
-- INFOB3CC Concurrency
-- Practical 2: Single Source Shortest Path
--
--    Δ-stepping: A parallelisable shortest path algorithm
--    https://www.sciencedirect.com/science/article/pii/S0196677403000762
--
-- https://ics.uu.nl/docs/vakken/b3cc/assessment.html
--
-- https://cs.iupui.edu/~fgsong/LearnHPC/sssp/deltaStep.html
--

module DeltaStepping (

  Graph, Node, Distance,
  deltaStepping,

) where

import Sample
import Utils

import Control.Concurrent
import Control.Concurrent.MVar
import Control.Monad
import Data.Bits
import Data.Graph.Inductive                                         ( Gr )
import Data.IORef
import Data.IntMap.Strict                                           ( IntMap )
import Data.IntSet                                                  ( IntSet )
import Data.Vector.Storable                                         ( Vector )
import Data.Word
import Foreign.Ptr
import Foreign.Storable
import Text.Printf
import qualified Data.Graph.Inductive                               as G
import qualified Data.IntMap.Strict                                 as Map
import qualified Data.IntSet                                        as Set
import qualified Data.Vector.Mutable                                as V
import qualified Data.Vector.Storable                               as S ( unsafeFreeze )
import qualified Data.Vector.Storable.Mutable                       as S
--import qualified Data.Graph.Inductive.Internal.Heap as Set


type Graph    = Gr String Distance  -- Graphs have nodes labelled with Strings and edges labelled with their distance
type Node     = Int                 -- Nodes (vertices) in the graph are integers in the range [0..]
type Distance = Float               -- Distances between nodes are (positive) floating point values


-- | Find the length of the shortest path from the given node to all other nodes
-- in the graph. If the destination is not reachable from the starting node the
-- distance is 'Infinity'.
--
-- Nodes must be numbered [0..]
--
-- Negative edge weights are not supported.
--
-- NOTE: The type of the 'deltaStepping' function should not change (since that
-- is what the test suite expects), but you are free to change the types of all
-- other functions and data structures in this module as you require.
--
deltaStepping
    :: Bool                             -- Whether to print intermediate states to the console, for debugging purposes
    -> Graph                            -- graph to analyse
    -> Distance                         -- delta (step width, bucket width)
    -> Node                             -- index of the starting node
    -> IO (Vector Distance)
deltaStepping verbose graph delta source = do
  threadCount <- getNumCapabilities             -- the number of (kernel) threads to use: the 'x' in '+RTS -Nx'

  print (1 / infinity)

  -- Initialise the algorithm
  (buckets, distances)  <- initialise graph delta source
  printVerbose verbose "initialse" graph delta buckets distances

  let
    -- The algorithm loops while there are still non-empty buckets
    loop = do
      -- print "!!!!!!!!!!!!!!!!!!!!!!!!"
      -- print "deltaStepping loop"
      done <- allBucketsEmpty buckets
      if done
      then do
        -- print "!!!!!!!!!!!!!!!!!!!!!!!!"
        -- print "done"
        return ()
      else do
        -- print "!!!!!!!!!!!!!!!!!!!!!!!!"
        -- print "NOT DONE"
        printVerbose verbose "result" graph delta buckets distances
        step verbose threadCount graph delta buckets distances
        loop
  loop
  printVerbose verbose "result" graph delta buckets distances
  -- Once the tentative distances are finalised, convert into an immutable array
  -- to prevent further updates. It is safe to use this "unsafe" function here
  -- because the mutable vector will not be used any more, so referential
  -- transparency is preserved for the frozen immutable vector.
  --
  -- NOTE: The function 'Data.Vector.convert' can be used to translate between
  -- different (compatible) vector types (e.g. boxed to storable)
  --
  S.unsafeFreeze distances

-- Initialise algorithm state
--
initialise
    :: Graph
    -> Distance
    -> Node
    -> IO (Buckets, TentativeDistances)
initialise graph delta source = do
  let
    maxDistance = maximum (map (\(_, _, edge) -> edge) (G.labEdges graph))
    nodeCount   = G.noNodes graph
    bucketCount = ceiling ((maxDistance + delta) / delta)

  firstBucket <- newIORef 0
  distances <- S.replicate nodeCount infinity :: IO (S.MVector S.RealWorld Float)
  
  bucketArr <- V.replicate bucketCount Set.empty
  let buckets = Buckets { firstBucket = firstBucket, bucketArray = bucketArr }
  
  _ <- relax buckets distances delta (source, 0)
  return (buckets, distances)
  
  -- let isFirst i = if i==0 then Set.singleton 0
  --                         else Set.empty
  -- bucketArr <- V.generate bucketCount isFirst

  --We need to add the source to the buckets, something like this?
  --V.write bucketArr source (Set.singleton 0)

  -- let isSource i = if i == source then 0
  --                                 else infinity
  -- distances <- S.generate nodeCount isSource


-- Take a single step of the algorithm.
-- That is, one iteration of the outer while loop.

  -- In this function, you need to implement the body of the outer while loop,
  -- which contains another while loop.
  -- See function 'deltaStepping' for inspiration on implementing a while loop
  -- in a functional language.
  -- For debugging purposes, you may want to place:
  --   printVerbose verbose "inner step" graph delta buckets distances
  -- in the inner loop.

step
    :: Bool
    -> Int
    -> Graph
    -> Distance
    -> Buckets
    -> TentativeDistances
    -> IO ()
step verbose threadCount graph delta buckets@(Buckets startBucketRef _) distances = do
  startBucket <- readIORef startBucketRef
  refR <- newIORef Set.empty

  let
    loop' i refR' = do
      printVerbose verbose "inner step" graph delta buckets distances -- Debug

      bucket <- readBucket buckets i
      req <- findRequests threadCount (<= delta) graph bucket distances

      r <- readIORef refR'
      writeIORef refR' (Set.union r bucket)
      writeBucket buckets i Set.empty
      relaxRequests threadCount buckets distances delta req

      bucket' <- readBucket buckets i
      unless (Set.null bucket') $ loop' i refR'

  loop' startBucket refR
  r <- readIORef refR
  req <- findRequests threadCount (> delta) graph r distances
  relaxRequests threadCount buckets distances delta req
  nextBucket <- findNextBucket buckets
  writeIORef startBucketRef nextBucket

-- Once all buckets are empty, the tentative distances are finalised and the
-- algorithm terminates.

allBucketsEmpty :: Buckets -> IO Bool
allBucketsEmpty (Buckets _ bucketArr) = do
  V.foldl' (\start bucket -> start && Set.null bucket) True bucketArr

-- Return the index of the first non-empty bucket. Assumes that there is at
-- least one non-empty bucket remaining.
--

findNextBucket :: Buckets -> IO Int
findNextBucket b@(Buckets startRef _) = do
  start <- readIORef startRef
  findNextBucket' b start

findNextBucket' :: Buckets -> Int -> IO Int
findNextBucket' buckets@(Buckets _ bucketArr) i  = do
  bucket <- readBucket buckets i
  if Set.null bucket
  then do
    let bucketArrLength = V.length bucketArr
    findNextBucket' buckets (i + 1 `mod` bucketArrLength)
  else return i

-- Create requests of (node, distance) pairs that fulfil the given predicate
--
findRequests
    :: Int
    -> (Distance -> Bool)
    -> Graph
    -> IntSet
    -> TentativeDistances
    -> IO (IntMap Distance)
findRequests threadCount p graph v' distances = do
  let dict = Map.empty
  dictMVar <- newMVar dict
  --_ <- forkThreads threadCount (\n -> findRequestsThread n threadCount p graph v' distances dictMVar) 
  loop (Set.toList v') p graph distances dictMVar
  readMVar dictMVar

findRequestsThread :: Int -> Int -> (Distance -> Bool) -> Graph -> IntSet -> TentativeDistances -> MVar(IntMap Distance) -> IO ()
findRequestsThread i ths p graph v' distances dictMVar = do
  let
    work  = searchRangeSet v' i ths
    workl = Set.toList work
  loop workl p graph distances dictMVar
  return ()

loop :: [Node] -> (Distance -> Bool) ->  Graph -> TentativeDistances -> MVar(IntMap Distance) -> IO ()
loop [] _ _ _ _ = return ()
loop (node:nodes) p graph distances dictMVar = do
  let
    n = G.lneighbors graph node
    pn = filter (\(b, _) -> p b) n
  distance <- S.read distances node

  let
    mn = map (\(b, node') -> (node', distance + b)) pn
    dictmn = Map.fromList mn

  dict <- takeMVar dictMVar

  let unitedDict = Map.unionWith min dictmn dict

  putMVar dictMVar unitedDict
  loop nodes p graph distances dictMVar


searchRangeSet :: IntSet -> Int -> Int -> IntSet
searchRangeSet v' n ths =
  let s     = Set.size v'
      dev   = s `div` ths
      rest  = s `mod` ths
      begin = n * dev + min n rest
      end   = begin + dev - 1 + if n < rest then 1 else 0
      l     = Set.toList v'
  in
    Set.fromList (drop (begin - 1) (take end l))


-- Execute requests for each of the given (node, distance) pairs
--
relaxRequests
    :: Int
    -> Buckets
    -> TentativeDistances
    -> Distance
    -> IntMap Distance
    -> IO ()
relaxRequests threadCount buckets distances delta req = do
  --forkThreads threadCount (\n -> relaxRequestsThread n threadCount buckets distances delta req)
--  print "!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!"
--  print "relaxRequests"
 mapM_ (relax buckets distances delta) (Map.toList req)

relaxRequestsThread :: Int -> Int -> Buckets -> TentativeDistances -> Distance -> IntMap Distance -> IO ()
relaxRequestsThread n threadCount buckets distances delta req = do
  let work = Map.toList (searchRangeMap req n threadCount)
  mapM_ (relax buckets distances delta) work

-- Execute a single relaxation, moving the given node to the appropriate bucket
-- as necessary
--
relax :: Buckets
      -> TentativeDistances
      -> Distance
      -> (Node, Distance) -- (w, x) in the paper
      -> IO ()
relax buckets distances delta (node, newDistance) = do
  oldDistance <- S.read distances node
  when (newDistance < oldDistance) $ do
    -- Remove node from old bucket 
    let len = V.length (bucketArray buckets)
    -- let jhgjv = floor (oldDistance / delta)
    -- let prevBucketIndex = jhgjv `rem` len
    -- -- debug prints
    -- printf "%d %d %d %.5f %.5f \n" len prevBucketIndex jhgjv oldDistance delta
    -- S.mapM_ (printf "%.5f ") distances
    -- printf "\n"

    when (oldDistance /= infinity) $ do
      let prevBucketIndex = floor (oldDistance / delta)
      prevBucket <- readBucket buckets prevBucketIndex
      let newPrevBucket = Set.delete node prevBucket
      _ <- writeBucket buckets prevBucketIndex newPrevBucket
      
      let len = V.length (bucketArray buckets)
      let jhgjv = floor (oldDistance / delta)
      let prevBucketIndex = jhgjv `rem` len
    -- debug prints
      printf "%d %d %d %.5f %.5f \n" len prevBucketIndex jhgjv oldDistance delta
      S.mapM_ (printf "%.5f ") distances
      printf "\n"
      
      return ()

    -- Put node in new bucket
    let nextBucketIndex = floor (newDistance / delta) `rem` len
    nextBucket <- readBucket buckets nextBucketIndex
    let newNextBucket = Set.insert node nextBucket
    _ <- writeBucket buckets nextBucketIndex newNextBucket

    -- Update distance 
    S.write distances node newDistance


searchRangeMap :: IntMap a -> Int -> Int -> IntMap a
searchRangeMap v' n ths =
  let s     = Map.size v'
      dev   = s `div` ths
      rest  = s `mod` ths
      begin = n * dev + min n rest
      end   = begin + dev - 1 + if n < rest then 1 else 0
      l     = Map.toList v'
  in
      Map.fromList (drop (begin - 1) (take end l))

-- -----------------------------------------------------------------------------
-- Starting framework
-- -----------------------------------------------------------------------------
--
-- Here are a collection of (data)types and utility functions that you can use.
-- You are free to change these as necessary.
--

type TentativeDistances = S.IOVector Distance

data Buckets = Buckets
  { firstBucket   :: {-# UNPACK #-} !(IORef Int)           -- real index of the first bucket (j)
  , bucketArray   :: {-# UNPACK #-} !(V.IOVector IntSet)   -- cyclic array of buckets
  }

readBucket :: Buckets -> Int -> IO IntSet
readBucket (Buckets _ bucketArray) index = do
  let len = V.length bucketArray
  let realIndex = index `rem` len
  V.read bucketArray realIndex

writeBucket :: Buckets -> Int -> IntSet -> IO ()
writeBucket (Buckets _ bucketArray) index set = do
  let length = V.length bucketArray
  let realIndex = index `rem` length
  V.write bucketArray realIndex set

-- The initial tentative distance, or the distance to unreachable nodes

infinity :: Distance
infinity = 1/0

-- Forks 'n' threads. Waits until those threads have finished. Each thread
-- runs the supplied function given its thread ID in the range [0..n).
--
forkThreads :: Int -> (Int -> IO ()) -> IO ()
forkThreads n action = do
  -- Fork the threads and create a list of the MVars which per thread tell
  -- whether the action has finished.
  finishVars <- mapM work [0 .. n - 1]
  -- Once all the worker threads have been launched, now wait for them all to
  -- finish by blocking on their signal MVars.
  mapM_ takeMVar finishVars
  where
    -- Create a new empty MVar that is shared between the main (spawning) thread
    -- and the worker (child) thread. The main thread returns immediately after
    -- spawning the worker thread. Once the child thread has finished executing
    -- the given action, it fills in the MVar to signal to the calling thread
    -- that it has completed.
    --
    work :: Int -> IO (MVar ())
    work index = do
      done <- newEmptyMVar
      _    <- forkOn index (action index >> putMVar done ())  -- pin the worker to a given CPU core
      return done


printVerbose :: Bool -> String -> Graph -> Distance -> Buckets -> TentativeDistances -> IO ()
printVerbose verbose title graph delta buckets distances = when verbose $ do
  putStrLn $ "# " ++ title
  printCurrentState graph distances
  printBuckets graph delta buckets distances
  putStrLn "Press enter to continue"
  _ <- getLine
  return ()

-- Print the current state of the algorithm (tentative distance to all nodes)
--
printCurrentState
    :: Graph
    -> TentativeDistances
    -> IO ()
printCurrentState graph distances = do
  printf "  Node  |  Label  |  Distance\n"
  printf "--------+---------+------------\n"
  forM_ (G.labNodes graph) $ \(v, l) -> do
    x <- S.read distances v
    if isInfinite x
       then printf "  %4d  |  %5v  |  -\n" v l
       else printf "  %4d  |  %5v  |  %f\n" v l x
  --
  printf "\n"

printBuckets
    :: Graph
    -> Distance
    -> Buckets
    -> TentativeDistances
    -> IO ()
printBuckets graph delta Buckets{..} distances = do
  first <- readIORef firstBucket
  mapM_
    (\idx -> do
      let idx' = first + idx
      printf "Bucket %d: [%f, %f)\n" idx' (fromIntegral idx' * delta) ((fromIntegral idx'+1) * delta)
      b <- V.read bucketArray (idx' `rem` V.length bucketArray)
      printBucket graph b distances
    )
    [ 0 .. V.length bucketArray - 1 ]

-- Print the current bucket
--
printCurrentBucket
    :: Graph
    -> Distance
    -> Buckets
    -> TentativeDistances
    -> IO ()
printCurrentBucket graph delta Buckets{..} distances = do
  j <- readIORef firstBucket
  b <- V.read bucketArray (j `rem` V.length bucketArray)
  printf "Bucket %d: [%f, %f)\n" j (fromIntegral j * delta) (fromIntegral (j+1) * delta)
  printBucket graph b distances

-- Print a given bucket
--
printBucket
    :: Graph
    -> IntSet
    -> TentativeDistances
    -> IO ()
printBucket graph bucket distances = do
  printf "  Node  |  Label  |  Distance\n"
  printf "--------+---------+-----------\n"
  forM_ (Set.toAscList bucket) $ \v -> do
    let ml = G.lab graph v
    x <- S.read distances v
    case ml of
      Nothing -> printf "  %4d  |   -   |  %f\n" v x
      Just l  -> printf "  %4d  |  %5v  |  %f\n" v l x
  --
  printf "\n"

