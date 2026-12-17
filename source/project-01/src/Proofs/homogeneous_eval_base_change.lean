module
public import Proofs.ideal_flat_base_transfer
import Proofs.homogeneous_laurent_eval

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer

open MvPolynomial bounded_height_framework_2.graded_localization_algebra bounded_height_framework_2.gaussian_theta_transformations TensorProduct

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

private def homogeneous_component_eval_map (y : ι → K) (m : ℕ) : MvPolynomial ι B →ₗ[B] span_power B y m :=
  LinearMap.codRestrict _ ((aeval y).toLinearMap ∘ₗ homogeneousComponent m) fun G =>
    graded_piece_iff_homogeneous_aeval.2 ⟨_, homogeneousComponent_isHomogeneous m G, rfl⟩

variable (B) (T : Type) [CommRing T] [Algebra B T]

private def witt_vector_coefficient_evaluation (y : ι → K) (m : ℕ) : MvPolynomial ι T →ₗ[T] T ⊗[B] span_power B y m :=
  (homogeneous_component_eval_map y m).baseChange T ∘ₗ (algebraTensorAlgEquiv B T).symm.toLinearMap

variable {B T}

private theorem map_eval_eq_tensor_product (y : ι → K) (m : ℕ) (H : MvPolynomial ι B) :
    witt_vector_coefficient_evaluation B T y m (map (algebraMap B T) H) = 1 ⊗ₜ homogeneous_component_eval_map y m H := by
  simp [witt_vector_coefficient_evaluation, algebraTensorAlgEquiv_symm_map]

private theorem eval_vanishes_on_ideal_valuation_ring_division_transfer {y : ι → K} (hg : algebraically_independent_graded_localization_algebra B y) (m : ℕ)
    {G : MvPolynomial ι T} (hG : G ∈ mapped_ideal_mv_poly B T y) : witt_vector_coefficient_evaluation B T y m G = 0 := by
  suffices ∀ P, witt_vector_coefficient_evaluation B T y m (P * G) = 0 by simpa using this 1
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨H, hH, rfl⟩ := hx
    intro P
    induction P using MvPolynomial.induction_on' with
    | monomial d t =>
      have h0 : homogeneous_component_eval_map y m (monomial d 1 * H) = 0 :=
        Subtype.ext (hg _ (by rw [map_mul, RingHom.mem_ker.1 hH, mul_zero]) m)
      rw [show monomial d t * map (algebraMap B T) H =
          t • map (algebraMap B T) (monomial d 1 * H) by
        rw [map_mul, map_monomial, map_one, smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one],
        map_smul, map_eval_eq_tensor_product, h0, tmul_zero, smul_zero]
    | add P Q hP hQ => rw [add_mul, map_add, hP, hQ, add_zero]
  | zero => simp
  | add x z _ _ hx hz => exact fun P => by rw [mul_add, map_add, hx, hz, add_zero]
  | smul a x _ hx => exact fun P => by rw [smul_eq_mul, ← mul_assoc]; exact hx _

private theorem surjective_homogeneous_degree_m (y : ι → K) (m : ℕ) (z : T ⊗[B] span_power B y m) :
    ∃ G : MvPolynomial ι T, G.IsHomogeneous m ∧ witt_vector_coefficient_evaluation B T y m G = z := by
  induction z using TensorProduct.inductionOn with
  | tmul t s =>
    obtain ⟨H, hH, hs⟩ := graded_piece_iff_homogeneous_aeval.1 s.2
    refine ⟨t • map (algebraMap B T) H, ?_, ?_⟩
    · rw [smul_eq_C_mul]
      exact (hH.map _).C_mul t
    · rw [map_smul, map_eval_eq_tensor_product, smul_tmul', smul_eq_mul, mul_one]
      congr 1
      exact Subtype.ext (by simp [homogeneous_component_eval_map, homogeneousComponent_eq_self hH, hs])
  | add z w hz hw =>
    obtain ⟨G, hG, rfl⟩ := hz
    obtain ⟨H, hH, rfl⟩ := hw
    exact ⟨G + H, hG.add hH, map_add _ _ _⟩

private theorem base_change_eval_aeval {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) (m : ℕ)
    (G : MvPolynomial ι T) : (graded_component_map_valuation_ring_division_transfer B y o m).baseChange T (witt_vector_coefficient_evaluation B T y m G) =
      aeval (fun a => (tensor_right_unit B T hy o a : T ⊗[B] normalized_weyl_element B y))
        (homogeneousComponent m G) := by
  obtain ⟨x, rfl⟩ := (algebraTensorAlgEquiv (σ := ι) B T).surjective G
  induction x using TensorProduct.inductionOn with
  | tmul t H =>
    have hc : homogeneousComponent m (map (algebraMap B T) H) =
        map (algebraMap B T) (homogeneousComponent m H) := by
      ext d
      simp only [coeff_homogeneousComponent, coeff_map]
      split_ifs <;> simp
    have ratio_le_sum_cross : aeval (R := B) (fun a => (ratio_is_unit B hy o a : normalized_weyl_element B y))
        (homogeneousComponent m H) = graded_component_map_valuation_ring_division_transfer B y o m (homogeneous_component_eval_map y m H) := by
      refine Subtype.ext ?_
      have h := comp_aeval_apply (R := B) (f := fun a => (ratio_is_unit B hy o a : normalized_weyl_element B y))
        (normalized_weyl_element B y).val (homogeneousComponent m H)
      simp only [Subalgebra.coe_val] at h
      rw [h]
      simp only [graded_component_map_valuation_ring_division_transfer, homogeneous_component_eval_map, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.codRestrict_apply, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, ratio_is_unit, div_eq_inv_mul (y _)]
      rw [aeval_homogeneous_scaling_weighted_dehomogenization_cone (homogeneousComponent_isHomogeneous m H), inv_pow,
        inv_mul_eq_div]
    rw [algebraTensorAlgEquiv_tmul]
    simp only [map_smul]
    rw [hc, map_eval_eq_tensor_product, aeval_map_algebraMap, LinearMap.baseChange_tmul, ← ratio_le_sum_cross,
      ← Algebra.TensorProduct.includeRight_apply, comp_aeval_apply]
    rfl
  | add x w hx hw => simp only [map_add, hx, hw]

theorem injectivity_of_base_change_map_holds : injectivity_of_base_change_map := by
  intro B K ι T _ _ _ _ _ y hy o m hg hG
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨G, measurable_g, rfl⟩ := surjective_homogeneous_degree_m y m z
  refine eval_vanishes_on_ideal_valuation_ring_division_transfer hg m (hG G measurable_g ?_)
  rwa [base_change_eval_aeval hy, homogeneousComponent_eq_self measurable_g] at hz

end bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer
