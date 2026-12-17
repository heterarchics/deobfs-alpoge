module

public import Proofs.entropy_weight_construction

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I : Finset Nat_index_type} {E : Finset ℝ}

abbrev coeff_sum_abbreviation (s : zeta_function_structure Nat_index_type ρ κ) (I : Finset Nat_index_type) (E : Finset ℝ) (j n : ℕ) (τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ) :
    (bool_or_finset_sum E → Fin n → pair_type_definition ρ κ I j) → ℚ :=
  color_indicator (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (pairing_map s I E j) n τ

def beta_correction_function (s : zeta_function_structure Nat_index_type ρ κ) (I : Finset Nat_index_type) (E : Finset ℝ) (j : ℕ) : bool_or_finset_sum E → κ ⊕ ρ → ℝ
  | .inl false, .inl i => s.β i - scaled_entropy_integral (s.x i) I j
  | _, _ => 0

abbrev tau_at_kappa (τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ) (i : κ) : ℕ := τ (.inl false) (.inl i)
abbrev tau_at_rho (τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ) (r : ρ) : ℕ := τ (.inl true) (.inr r)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
