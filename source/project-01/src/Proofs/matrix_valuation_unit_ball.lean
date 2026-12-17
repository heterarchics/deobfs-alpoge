import Proofs.witt_vector_approximation_bounds
import Proofs.submatrix_reindex_identity
import Proofs.injective_rows_span
import Proofs.infinite_place_norm_bound
import Proofs.integrality_valuation_equiv
import Proofs.finite_place_valuation_2
import Proofs.pad_vector_submatrix
import Proofs.cramer_submatrix_determinant
import Proofs.place_wise_determinant
import Proofs.integral_lattice_basis_det
import Proofs.finite_place_integral_bound
import Proofs.discriminant_log_inequality
import Proofs.valuation_index_bound
import Proofs.matrix_height_bounds
import Proofs.lattice_matrix_approximation
import Proofs.finite_place_integrality
import Proofs.weak_approximation_property
import Proofs.finite_place_valuation_3
import Proofs.integral_ball_matrix_valuation
import Proofs.block_diag_valuation_decomp
import Proofs.matrix_valuation_bounds
import Proofs.matrix_valuation_determinant
import Proofs.finite_place_row_bound
import Proofs.subgroup_index_bound

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Module Matrix
open scoped Classical

namespace matrix_valuation_unit_ball
open integrality_statement
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem matrix_vec_mul_valuation_bound_iff (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) (a : Fin n → F) :
    a ∈ valuation_ball_comap_matrix w B ↔ ∀ k, w ((B *ᵥ a) k) ≤ 1 := Iff.rfl

theorem matrix_vec_mul_valuation_bound (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F)
    (hB : ∀ i k, w (B i k) ≤ 1) (a : Fin n → F) (ha : ∀ k, w (a k) ≤ 1) (r : Fin n) :
    w ((B *ᵥ a) r) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine nonarchimedean_sum_le_one_minor_determinant_scaling w _ _ fun k _ => ?_
  rw [map_mul]
  calc w (B r k) * w (a k) ≤ 1 * 1 :=
        mul_le_mul (hB r k) (ha k) (AbsoluteValue.nonneg w.1 _) zero_le_one
    _ = 1 := one_mul 1

theorem instance_matrix_valuation_unit_ball : det_valuation_implies_subgroup_bound := by
  intro hA h_local_bound_2 F _ _ n B w G hG det_bound_divisibility hB
  have h_mem_iff_4 : ∀ a, a ∈ G ↔ (∀ r, w ((B *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1 := by
    intro a; rw [← SetLike.mem_coe, hG]; rfl
  have hI : G ⊓ valuation_unit_ball_addsubgroup n w = integral_vectors_add_subgroup F n := by
    ext a
    simp only [AddSubgroup.mem_inf, h_mem_iff_4]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩ k
      refine finite_place_le_one_implies_integral fun v => ?_
      by_cases ratio_le_sum_cross : v = w
      · subst ratio_le_sum_cross; exact h2 k
      · exact h1 v ratio_le_sum_cross k
    · intro ha
      have ha' : ∀ v : FinitePlace F, ∀ k, v (a k) ≤ 1 := fun v k => integral_element_weight_bound v (ha k)
      exact ⟨⟨matrix_vec_mul_valuation_bound w B hB a (ha' w), fun v _ k => ha' v k⟩, ha' w⟩
  have hS : G ⊔ valuation_unit_ball_addsubgroup n w = valuation_ball_comap_matrix w B := by
    apply le_antisymm
    · refine sup_le (fun a ha => ?_) (fun a ha => ?_)
      · exact ((h_mem_iff_4 a).mp ha).1
      · exact matrix_vec_mul_valuation_bound w B hB a ha
    · intro x hx
      choose a imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer using fun k => hA F w (x k)
      have hxa : x - a ∈ valuation_unit_ball_addsubgroup n w := fun k => imaginary_part_inequality k
      have haG : a ∈ G := by
        refine (h_mem_iff_4 a).mpr ⟨fun r => ?_, fun v ratio_le_sum_cross k => main_implication_one_holds_number_theoretic_transfer k v ratio_le_sum_cross⟩
        have e : B *ᵥ a = B *ᵥ x - B *ᵥ (x - a) := by
          rw [Matrix.mulVec_sub]; abel
        rw [e, Pi.sub_apply, sub_eq_add_neg]
        exact (FinitePlace.add_le w _ _).trans (max_le ((matrix_vec_mul_valuation_bound_iff w B x).mp hx r)
          (by rw [map_neg_eq_map]; exact matrix_vec_mul_valuation_bound w B hB _ hxa r))
      have : x = a + (x - a) := by abel
      rw [this]
      exact AddSubgroup.add_mem_sup haG hxa
  have hcard := h_local_bound_2 F n w B det_bound_divisibility hB
  rw [← hcard, infinite_place_index]
  apply le_of_eq
  change ((valuation_unit_ball_addsubgroup n w).relIndex (valuation_ball_comap_matrix w B) : ℝ) = ((integral_vectors_add_subgroup F n).relIndex G : ℝ)
  rw [← hS, AddSubgroup.relIndex_sup_right, ← hI, AddSubgroup.inf_relIndex_left]

end matrix_valuation_unit_ball

theorem instance_witt_vector_valuation_filtration_3_2 : matrix_valuation_unit_ball :=
  main_result_37 namespace_instance_witt_vector_valuation_filtration_3
    (height_bound_derivation_conclusion norm_attainment_statement_witt_vector_valuation_filtration_3_2 rows_span_full_corollary maximal_determinant_submatrix_exists_witt_vector_valuation_filtration_3_3 (approximation_implies_successive_minima_witt_vector_valuation_filtration_3_4 main_module_claim)
      (lattice_bound_derivation_witt_vector_valuation_filtration_3_3 main_integral_finite_place_equivalence lattice_and_region_are_additive_subgroups is_witt_vector_valuation_filtration_3_3
        (index_lower_bound_from_place_witt_vector_valuation_filtration_3_3 weak_approximation_property_main finite_places_index_one_dim main_theorem_59 valuation_mul_diagonal_scalar_theorem
          integral_matrix_smith_normal_form_exists holds_witt_vector_valuation_filtration_3_3 matrix_valuation_unit_ball.instance_matrix_valuation_unit_ball rows_span_full_corollary
          maximal_determinant_submatrix_exists_witt_vector_valuation_filtration_3_3 alias_matrix_row_expansion submatrix_subgroup_implies_index_lower_bound)
        index_multiplicativity_proof integral_subgroup_lattice_bound_holds) number_field_discriminant_inequality)

end bounded_height_framework_2.witt_vector_valuation_filtration
