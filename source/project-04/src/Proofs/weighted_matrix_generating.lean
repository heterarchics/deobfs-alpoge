module
public import Proofs.rational_modular_forms

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

def diag_matrix_t_one (t : ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![t, 0; 0, 1]

def ceil_div_three (i : ℕ) : ℕ := i / 3 + 1

def filter_satisfies_on_option (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  X.det = (ceil_div_three i : ZMod p) ∧
    (i % 3 = 0 ∧ X ≠ 0 ∧ matrix_trace_product_adjugate X ψ = 0 ∨ i % 3 = 1 ∧ X ≠ 0 ∧ (∃ k : ZMod p, X = k • ψ) ∨
      i % 3 = 2 ∧ X = 0)

open Classical in
noncomputable def level_i_finsupp (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  ∑ X ∈ Finset.univ.filter (filter_satisfies_on_option ψ i), Finsupp.single (ceil_div_three i, X) 1

noncomputable def exponential_weight_valuation_height_bounds_5 (p : ℕ) (i : ℕ) : ℝ :=
  (if i % 3 = 1 then 0 else exp (-2 * π * ceil_div_three i / √p)) +
    (if i % 3 = 0 then 0 else exp (-2 * π * ceil_div_three i / (p * √p)))

open Classical in
noncomputable def base_finsupp (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  ∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.det = 0 ∧ matrix_trace_product_adjugate X ψ = 0),
      Finsupp.single (0, X) 1 + Finsupp.single (0, 0) 1

noncomputable def weighted_generating_finsupp (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (n : ℕ) (w' : ℕ → ℚ) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  base_finsupp ψ + ∑ i ∈ Finset.range n, w' i • level_i_finsupp ψ i

end valuation_height_bounds_4
