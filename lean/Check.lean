import CutoffDescent
/-! Axiom audit: the three statements of Lemma `lem:onedescent` must depend only on the standard
axioms `propext`, `Classical.choice` and `Quot.sound` (no `sorryAx`, no added axioms). -/
#print axioms CutoffDescent.Inst.descent_correct
#print axioms CutoffDescent.Inst.descent_k
#print axioms CutoffDescent.Inst.descent_steps
#print axioms CutoffDescent.ex_run6
