import Mathlib

section

namespace elimination_height_bounds

open NumberField Height MvPolynomial Module

def choice_admissibility {ι B : Type} [DecidableEq B] (β : ι → B) (n : ℕ) (G : MvPolynomial ι ℤ) : Prop :=
  (∃ k : B → ℕ, G.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) ∧ G.totalDegree ≤ n ∧
    ∀ α, (G.coeff α).natAbs ≤ n

noncomputable def log_height_of_fiber {ι B F : Type} [Field F] [NumberField F] (β : ι → B) (x : ι → F)
    (b : B) : ℝ :=
  logHeight fun l : {l // β l = b} => x l

end elimination_height_bounds
