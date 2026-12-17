module
public import Proofs.modular_form_quotient

@[expose] public section

namespace valuation_height_bounds_3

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

noncomputable def interleaved_sequence_from_two_sequences (h_world cone_correction : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if i % 3 = 1 then 0 else h_world (ceil_div_three i)) + (if i % 3 = 0 then 0 else cone_correction (ceil_div_three i))

open Classical in
noncomputable def base_finsupp_from_singular_matrices (q : ℚ) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  ∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.det = 0 ∧ matrix_trace_product_adjugate X ψ = 0),
      Finsupp.single (0, X) 1 + q • Finsupp.single (0, 0) 1

noncomputable def finsupp_with_weighted_sum (q : ℚ) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (n : ℕ) (w' : ℕ → ℚ) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  base_finsupp_from_singular_matrices q ψ + ∑ i ∈ Finset.range n, w' i • level_i_finsupp ψ i

end valuation_height_bounds_3
