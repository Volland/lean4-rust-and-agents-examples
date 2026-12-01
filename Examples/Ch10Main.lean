-- Chapter 10: the G3 sort-certificate gate.
-- Reads all of stdin: the input, then the claimed output, one line each.
-- Exit 0 only if the output is a sorted rearrangement of the input;
-- 1 if the answer is wrong, 2 if the message is malformed (fails closed).
-- Try: printf '4 4\n4\n' | .lake/build/bin/check-sort; echo $?
import Examples.Ch10Certificates
open Spec

def main : IO UInt32 := do
  let msg ← (← IO.getStdin).readToEnd
  match parseFrame msg with
  | some (i, o) =>
    if checkSort i o then
      return 0
    IO.eprintln "G3: sort certificate rejected"
    return 1
  | none =>
    IO.eprintln "G3: malformed input"
    return 2
