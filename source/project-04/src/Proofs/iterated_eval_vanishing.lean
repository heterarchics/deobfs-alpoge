import Proofs.homogeneous_system_transcendence
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace iterated_eval_vanishing

def iterated_eval_vanishing_property (k : Type) [Field k] : Prop := ∀ (ι : Type) [Fintype ι] (f : ι → Polynomial k) (x : ι → k)
  (W : Set (MvPolynomial ι k)),
  E291425.is_arithmetic_progression_set {n | ∀ A ∈ W, MvPolynomial.eval (fun i => (fun a => (f i).eval a)^[n] (x i)) A = 0}

def matrix_split_data : Prop := ∀ (k : Type) [Field k] [CharZero k], iterated_eval_vanishing_property k

end iterated_eval_vanishing
