module

public import Proofs.weighted_smul_module

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.Pair

open spectral_character_approximation.cone_evaluation_bounds

variable {Φ : Type} {r : ℕ}

def pair_reverse_or_shift {m : ℕ} (v : option_int_type) (e : Φ × Fin (r + 1) → ZMod m) : Φ × Fin (r + 1) → ZMod m :=
  match v with
  | none => fun p => e (p.1, Fin.rev p.2)
  | some u => fun p => binomial_power_matrix (u : ZMod m) (fun l => e (p.1, l)) p.2

def wt (ρ₀ : ℝ≥0) (α : Φ × Fin (r + 1)) : ℝ≥0 := ((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀

end spectral_character_approximation.Pair
