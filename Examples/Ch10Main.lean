-- Chapter 10: the G3 sort-certificate gate.
-- Reads two lines (input, claimed output); exits 0 only if the
-- output is a sorted rearrangement of the input.
-- Try: printf '4 4\n4\n' | .lake/build/bin/check-sort; echo $?
import Examples.Ch10Certificates
open Spec

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let inp ← stdin.getLine
  let out ← stdin.getLine
  match parseNats inp, parseNats out with
  | some i, some o =>
    if checkSort i o then
      return 0
    IO.eprintln "G3: sort certificate rejected"
    return 1
  | _, _ =>
    IO.eprintln "G3: malformed input"
    return 1
