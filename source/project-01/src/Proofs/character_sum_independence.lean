import Proofs.scaled_dual_submodule
import Proofs.matrix_rank_linear_independence

noncomputable section

open MvPolynomial bounded_height_framework_2.V.extended_scheme_height_properties

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} {Y : cone_data_transcendence_cone_existence k K}
  {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.fin2_decompose b)} (ψ : localization_subring_at_prime Y b q →+* ℂ)
  {data_structure_height_bounds_and_theta_series_approximation : Fin n → Derivation k K K} {z : Fin n → K}

theorem character_sum_product_identity (closed_under_d : ∀ m, ∀ w ∈ Y.germ_image_set b q, data_structure_height_bounds_and_theta_series_approximation m w ∈ Y.germ_image_set b q) (c : Fin n → ℂ)
    {u w : K} (hu : u ∈ Y.germ_image_set b q) (hw : w ∈ Y.germ_image_set b q) :
    ∑ m, c m * extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (data_structure_height_bounds_and_theta_series_approximation m (u * w)) =
      extend_ring_hom_to_complex_witt_vector_dual_submodule ψ u * ∑ m, c m * extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (data_structure_height_bounds_and_theta_series_approximation m w) +
        extend_ring_hom_to_complex_witt_vector_dual_submodule ψ w * ∑ m, c m * extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (data_structure_height_bounds_and_theta_series_approximation m u) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    ring_hom_preserves_addition_witt_vector_dual_submodule ψ (subring_closed_under_multiplication hu (closed_under_d m w hw)) (subring_closed_under_multiplication hw (closed_under_d m u hu)),
    ring_hom_preserves_multiplication_witt_vector_dual_submodule ψ hu (closed_under_d m w hw), ring_hom_preserves_multiplication_witt_vector_dual_submodule ψ hw (closed_under_d m u hu)]
  ring

theorem linear_independence_of_characters
    (hunit : ∀ t : Y.fin2_decompose b, t ∉ q.asIdeal → extend_ring_hom_to_complex_witt_vector_dual_submodule ψ t ≠ 0)
    (hDz : ∀ m i, data_structure_height_bounds_and_theta_series_approximation m (z i) = if i = m then 1 else 0)
    (closed_under_d : ∀ m, ∀ w ∈ Y.germ_image_set b q, data_structure_height_bounds_and_theta_series_approximation m w ∈ Y.germ_image_set b q)
    (hz : ∀ i, z i ∈ Y.germ_image_set b q) :
    LinearIndependent ℂ (fun m : Fin n => fun l : Fin (Y.M + 1) =>
      extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (data_structure_height_bounds_and_theta_series_approximation m (Y.x l / Y.x b))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hgen : ∀ l, ∑ m, c m * extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (data_structure_height_bounds_and_theta_series_approximation m (Y.x l / Y.x b)) = 0 := by
    intro l
    have := congrFun hc l
    simpa [Finset.sum_apply] using this
  have eventually_near_zero : ∀ w ∈ Y.fin2_decompose b, ∑ m, c m * extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (data_structure_height_bounds_and_theta_series_approximation m w) = 0 := by
    intro w hw
    change w ∈ Algebra.adjoin k _ at hw
    induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      obtain ⟨l, rfl⟩ := hw
      exact hgen l
    | algebraMap r => simp [Derivation.map_algebraMap, ring_hom_preserves_zero_witt_vector_dual_submodule]
    | add u w hu hw ih_applied_3 h_b_exists_3 =>
      have hu' := ring_element_in_localization Y b q hu
      have hw' := ring_element_in_localization Y b q hw
      simp only [map_add, ring_hom_preserves_addition_witt_vector_dual_submodule ψ (closed_under_d _ u hu') (closed_under_d _ w hw'), mul_add,
        Finset.sum_add_distrib, ih_applied_3, h_b_exists_3, add_zero]
    | mul u w hu hw ih_applied_3 h_b_exists_3 =>
      rw [character_sum_product_identity ψ closed_under_d c (ring_element_in_localization Y b q hu)
        (ring_element_in_localization Y b q hw), ih_applied_3, h_b_exists_3, mul_zero, mul_zero, add_zero]
  have hloc : ∀ w ∈ Y.germ_image_set b q, ∑ m, c m * extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (data_structure_height_bounds_and_theta_series_approximation m w) = 0 := by
    intro w hw
    obtain ⟨t, helper_prop_in_P, h_const_apply⟩ := id hw
    have h1 := eventually_near_zero _ h_const_apply
    have h2 := eventually_near_zero _ t.2
    rw [character_sum_product_identity ψ closed_under_d c (ring_element_in_localization Y b q t.2) hw, h2, mul_zero,
      add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (hunit t helper_prop_in_P)
  have := hloc _ (hz i)
  simp only [hDz, apply_ite (extend_ring_hom_to_complex_witt_vector_dual_submodule ψ), ring_hom_preserves_one_witt_vector_dual_submodule, ring_hom_preserves_zero_witt_vector_dual_submodule, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
  exact this

theorem nonvanishing_product_iff {a : Fin n → ℕ} (hz : ∀ i, z i ∈ Y.germ_image_set b q) :
    (∀ m, extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (log_barrier_function z a m) ≠ 0) ↔ extend_ring_hom_to_complex_witt_vector_dual_submodule ψ (∏ i, z i ^ a i) ≠ 0 := by
  rw [ring_hom_preserves_finset_prod ψ _ fun i _ => subring_closed_under_natural_power (hz i) (a i), Finset.prod_ne_zero_iff]
  refine forall_congr' fun m => ?_
  rw [ring_hom_preserves_nat_pow ψ (hz m)]
  simp only [Finset.mem_univ, true_implies, log_barrier_function]
  by_cases h : a m = 0
  · simp [h, ring_hom_preserves_one_witt_vector_dual_submodule]
  · simp only [Nat.pos_of_ne_zero h, ite_true]
    exact (pow_ne_zero_iff h).symm

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule
