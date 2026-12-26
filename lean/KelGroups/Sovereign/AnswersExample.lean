/-
  KelGroups.Sovereign.AnswersExample — what a member can prove with what the
  server signed, and what it cannot be accused of.
-/
import KelGroups.Sovereign.Answers
import KelGroups.Sovereign.PlaceExample

namespace KelGroups.Sovereign.Moving

open Trace (alice bob)

def data (w : Server) (n : Nat) : Action := signs w 1 bob (.app n)
def answer (w : Server) (a : Action) : Answer := w.answer C 1 yes 1 a
def after (w : Server) (a : Action) : Server := ask w (.admit 1 a)
def history (w : Server) : List Action := w.state.chain alice

/-- Bob's action is recorded, and the answer says at which place. -/
def said : Answer := answer two (data two 7)
#guard said == .last alice 3 (some (C.digest (.ixn (data two 7)))) 1

-- A history that lacks it, or has another one there, contradicts the answer.
#guard !said.contradicts C alice (history (after two (data two 7)))
#guard said.contradicts C alice (history two)
#guard said.contradicts C alice (history (after two (data two 8)))
-- What was recorded afterwards does not.
#guard !said.contradicts C alice (history (does (after two (data two 7)) 1 alice .present))

-- Two answers for the same place are two histories, and so are fewer actions
-- later on; an answer from before and one from after are not.
#guard said.clash (answer two (data two 8))
#guard said.clash (two.tells C alice 2)
#guard !said.clash ((does (after two (data two 7)) 1 alice .present).tells C alice 2)

-- An answer counts for who has the group when its key is the one accepted there:
-- once the admins accept another, what is signed with the old one does not.
#guard (two.says C alice 1).counts C 1 (history two)
#guard !(rekeyed.says C alice 1).counts C 1 (history rekeyed)

-- Sent again it is refused, on a history that has it.
#guard answer (after two (data two 7)) (data two 7) ==
  .refused (data two 7) (some (C.digest (.ixn (data two 7))))
    (some (C.digest (.ixn (data two 7)))) 1

end KelGroups.Sovereign.Moving
