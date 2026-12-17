import Proofs.bounded_complexity_polynomials
import Proofs.aeval_rename_composition
set_option autoImplicit false

namespace hilbert_function_degree_bounds.C.approximation_maps_construction
open MvPolynomial bounded_height_framework_2.V.primcodable_structure
open Fintype (card)

section
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
theorem monotone_in_degree_ball_containment_valuation_properties (h : g ≤ g') (p : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g' P := (trace_ball σ σ g g' P P).1 h p
theorem busemann_b_zero_left : bounded_height_number_field_conditions g (0 : MvPolynomial σ ℤ) := (trace_ball σ σ g g 0 0).2.1
theorem X_degree_one (i : σ) : bounded_height_number_field_conditions 1 (X i : MvPolynomial σ ℤ) := (trace_ball σ σ 0 0 0 0).2.2.1 i
theorem valuation_one_ball_containment_valuation_properties : bounded_height_number_field_conditions 0 (1 : MvPolynomial σ ℤ) := (trace_ball σ σ 0 0 0 0).2.2.2.1 1 le_rfl
theorem valuation_sub_ball_containment_valuation_properties (p : bounded_height_number_field_conditions g P) (q : bounded_height_number_field_conditions g Q) : bounded_height_number_field_conditions (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact (trace_ball σ σ g g P (-Q)).2.2.2.2.2.1 p ((trace_ball σ σ g g Q Q).2.2.2.2.1 q)
theorem valuation_mul_ball_containment_valuation_properties (p : bounded_height_number_field_conditions g P) (q : bounded_height_number_field_conditions g' Q) : bounded_height_number_field_conditions (g + g') (P * Q) := (trace_ball σ σ g g' P Q).2.2.2.2.2.2.1 p q
theorem valuation_pow_ball_containment_valuation_properties (p : bounded_height_number_field_conditions g P) (k : ℕ) : bounded_height_number_field_conditions (k * g) (P ^ k) := (trace_ball σ σ g g P P).2.2.2.2.2.2.2.1 p k
theorem valuation_rename_ball_containment_valuation_properties (p : bounded_height_number_field_conditions g P) (f : σ → τ) : bounded_height_number_field_conditions g (rename f P) := (trace_ball σ τ g g P P).2.2.2.2.2.2.2.2.2.1 p f
theorem valuation_aeval_ball_containment_valuation_properties (p : bounded_height_number_field_conditions g P) {f : σ → MvPolynomial τ ℤ} (q : ∀ i, bounded_height_number_field_conditions g' (f i)) : bounded_height_number_field_conditions (g + g * g') (aeval f P) :=
  (trace_ball σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 p f q
theorem valuation_finsum_finprod [Fintype τ] {f : τ → MvPolynomial σ ℤ} (q : ∀ i, bounded_height_number_field_conditions g (f i)) :
    bounded_height_number_field_conditions (g + card τ) (∑ i, f i) ∧ bounded_height_number_field_conditions (card τ * g) (∏ i, f i) :=
  (trace_ball σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ f fun i _ => q i
theorem valuation_matrix_det_ball_containment_valuation_properties [Fintype τ] [DecidableEq τ] {M : Matrix τ τ (MvPolynomial σ ℤ)} (q : ∀ i j, bounded_height_number_field_conditions g (M i j)) :
    bounded_height_number_field_conditions (card τ * (g + card τ)) M.det := (trace_ball σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M q
theorem valuation_coeff_sum_alg_equiv {R : MvPolynomial (σ ⊕ τ) ℤ} (q : bounded_height_number_field_conditions g R) (a) : bounded_height_number_field_conditions g ((sumAlgEquiv ℤ σ τ R).coeff a) :=
  (trace_ball σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R q a
end

end hilbert_function_degree_bounds.C.approximation_maps_construction
