-- Chapter 3: the effects shell around Spec.step.
-- Try: printf 'add 5 7 1\nadd 1 7 2\nscan 1 5\n' | .lake/build/bin/store-model
import Examples.Ch03Model
open Spec

partial def loop (stdin : IO.FS.Stream)
    (st : Array Triple) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return   -- end of input
  let (st', out) := Spec.step st (words line)
  IO.println out
  loop stdin st'

def main : IO Unit := do
  loop (← IO.getStdin) #[]
