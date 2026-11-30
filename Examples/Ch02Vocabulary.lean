/-! # Chapter 2: Rosetta I — Data, Behaviour and Errors
The store's vocabulary. Later chapters import this file. -/

namespace Spec

abbrev NodeId := Nat

structure Triple where
  s : NodeId   -- subject
  p : NodeId   -- predicate
  o : NodeId   -- object
deriving Repr, BEq, DecidableEq, Hashable

def alice : Triple := { s := 1, p := 7, o := 2 }
#eval alice.p      -- 7

structure Pattern where
  s : Option NodeId := none
  p : Option NodeId := none
  o : Option NodeId := none
deriving Repr

def byPred : Pattern := { p := some 7 }

def Pattern.matches (q : Pattern) (t : Triple) : Bool :=
  q.s.all (· == t.s) && q.p.all (· == t.p)
    && q.o.all (· == t.o)

#eval byPred.matches alice           -- true
#eval ({} : Pattern).matches alice   -- true

inductive QueryError where
  | emptyRange (lo hi : NodeId)
  | unknownPredicate (p : NodeId)
deriving Repr

def QueryError.message : QueryError → String
  | .emptyRange lo hi   => s!"empty range {lo}..{hi}"
  | .unknownPredicate p => s!"unknown predicate {p}"

class TripleStore (σ : Type) where
  empty : σ
  add   : Triple → σ → σ
  query : Pattern → σ → List Triple

instance listStore : TripleStore (List Triple) where
  empty      := []
  add t st   := t :: st
  query q st := st.filter q.matches

def countMatches [TripleStore σ] (q : Pattern) (st : σ) : Nat :=
  (TripleStore.query q st).length

/-- Closed range: both ends included. -/
def inRange (lo hi : NodeId) (t : Triple) : Bool :=
  lo ≤ t.s && t.s ≤ hi

def rangeScan (lo hi : NodeId) (st : List Triple) :
    Except QueryError (List Triple) := do
  if lo > hi then throw (.emptyRange lo hi)
  return st.filter (inRange lo hi)

def countInRange (lo hi : NodeId) (st : List Triple) :
    Except QueryError Nat := do
  let ts ← rangeScan lo hi st
  return ts.length

end Spec
