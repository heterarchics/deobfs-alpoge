module
public import Proofs.submodule_step_truncation
public import Proofs.matrix_family_finite_step
public import Proofs.matrix_kernel_image
public import Proofs.bounded_step_function_props
public import Proofs.step_projection_volume
public import Proofs.step_function_transforms
public import Proofs.binary_form_coefficients
public import Proofs.submodule_convolution_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds
namespace submodule_step_entropy_bounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ}

theorem valuation_of_construction (E : h.matrix_family_structure k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : h.W.sub_module_closure_inductive (sub_infimum E s n e) := by
  unfold sub_infimum sub_step
  exact matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.filter_map_iInf fun v =>
    matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map _ (matrix_step_filtration_foundations.tensor_product_vandermonde_submodule.fintype_submodule_property fun _ => (E.fin v).2 _)

theorem top_if_divisible (E : h.matrix_family_structure k) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (m * s v)) (e : ℕ) : sub_infimum E s (-(m : ℤ)) e = ⊤ := by
  simp only [sub_infimum, sub_step]
  refine iInf_eq_top.mpr fun v => ?_
  have reduce_polynomial_identity_to_S : ∀ i : Fin e, (E.z v).step (((-(m : ℤ) * (s v : ℤ) : ℤ) : ℝ) - (i : ℝ)) = ⊤ := by
    intro i
    apply top_unique
    rw [← (hm v).2.1]
    apply (E.z v).anti
    push_cast
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    linarith
  simp only [reduce_polynomial_identity_to_S, matrix_step_filtration_foundations.pi_map_top]
  apply matroid_structure_entropy_decomposition_determinant_4.Sub.sub_module_image_top_of_surjective
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (matrix_step_filtration_foundations.matrix_map_det_nonzero (E.det v) e)

def extend_with_rank_data (E : h.matrix_family_structure k) (R : Fin k → ℕ) (hR : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (R v)) : matrix_step_filtration_foundations.matrix_step_function_data_structure h.W.M k where
  g := E.g
  det := E.det
  reduced_matrix_construction := E.reduced_matrix_construction
  z := E.z
  R := R
  int := hR

theorem extend_preserves_rank_extension_step_decomposition (E : h.matrix_family_structure k) (R : Fin k → ℕ) (hR : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (R v))
    (h₀ : E.bounded_prime_predicate (0, 1)) : (extend_with_rank_data E R hR).box_sum_over_finite_set (0, 1) = E.box_sum_over_finite_set (0, 1) := by
  have h₀' : (extend_with_rank_data E R hR).bounded_prime_predicate (0, 1) := h₀
  rw [← matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid _ h₀', ← matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid _ h₀]
  have key := matrix_step_filtration_foundations.shift_under_embedding E.tomatrix_step_function_data_structure (extend_with_rank_data E R hR) (Function.Embedding.refl _) (fun _ => 0)
    (fun v => ⟨1, by simp [extend_with_rank_data]⟩) (fun v => by simp [extend_with_rank_data])
    (fun w hw => (hw ⟨w, rfl⟩).elim) ((0 : L), (1 : L)) 1 one_ne_zero
  simpa using key

theorem integrality_of_special_element (E : h.matrix_family_structure k) (h₀ : E.bounded_prime_predicate (0, 1)) : h.finite_step_range_condition (E.box_sum_over_finite_set (0, 1)) := by
  exact energy_bounds_and_matrix_moves.field_element_property h E h₀

theorem divisibility_of_special_element (E : h.matrix_family_structure k) (h₀ : E.bounded_prime_predicate (0, 1)) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (m * s v)) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.box_sum_over_finite_set (0, 1)) (m * ∑ v, s v) := by
  have key := matrix_step_filtration_foundations.matrix_step_function_data_structure.bound_at_infinity (extend_with_rank_data E (fun v => m * s v) hm) (p := ((0 : L), (1 : L)))
    (by simp)
  have h₀' : (extend_with_rank_data E (fun v => m * s v) hm).bounded_prime_predicate (0, 1) := h₀
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid _ h₀', extend_preserves_rank_extension_step_decomposition E _ hm h₀] at key
  have h_matrix_eq : (extend_with_rank_data E (fun v => m * s v) hm).is_real_vector = m * ∑ v, s v := by
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, extend_with_rank_data, Finset.mul_sum]
  rwa [h_matrix_eq] at key

theorem step_function_vanishes_outside_range {y : h.W.M.F} {R : ℕ} (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) (x : ℤ)
    (hx : x < -(R : ℤ) + 1 ∨ (R : ℤ) + 1 ≤ x) : h.normalized_degree (y.step (x : ℝ)) = 0 := by
  rcases hx with hx | hx
  · have : y.step (x : ℝ) = ⊤ := by
      apply top_unique
      rw [← hy.2.1]
      apply y.anti
      have : (x : ℝ) ≤ -(R : ℝ) := by exact_mod_cast (by omega : x ≤ -(R : ℤ))
      exact this
    rw [this, h.height_top_submodule_zero]
  · have : y.step (x : ℝ) = ⊥ := by
      apply bot_unique
      rw [← hy.2.2]
      apply y.anti
      have : (R : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hx
      exact this
    rw [this, h.height_bot_submodule_zero]

theorem sum_of_step_function_values {y : h.W.M.F} (hy : h.finite_step_range_condition y) {R : ℕ} (hR : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) :
    h.conductor_sum y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, h.normalized_degree (y.step i) := by
  show -∫ a, h.normalized_degree (y.step a) = _
  rw [hR.integral_equals_finite_sum (fun S => h.normalized_degree S) h.height_bot_submodule_zero h.height_top_submodule_zero]

theorem sub_unit_cardinality_bound (S : h.W.M.Sub Unit) : finite_strict_complete_distance.theta_log_map S ≤ 1 := by
  calc _ ≤ finite_strict_complete_distance.theta_log_map (⊤ : h.W.M.Sub Unit) := finite_strict_complete_distance.val_strictMono_x.monotone le_top
    _ = 1 := by rw [finite_strict_complete_distance.rank_top_formula, h.W.mass]; simp

end submodule_step_entropy_bounds
end additive_combinatorics_sieve.Field
