import Proofs.approximation_divisibility

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data

namespace approximation_divisibility_specialization

theorem shifted_zp_admissible {L : Type} [Field L] {n n' k : ℕ} {A a : Fin n → L} {B b : Fin n' → L} {γ : L} {U : ValuationSubring L}
    (h0 : γ ≠ 0) (e : ∀ i j, A i * b j = γ ^ k * a i * B j) (ha : ∀ i, a i ∈ U) (hb : ∀ j, b j ∈ U) {i₀ j₀}
    (u : U.valuation (a i₀) = 1) (u' : U.valuation (b j₀) = 1) : sequence_growth_bounds U k A B γ := by
  have v : ∀ i j, U.valuation (A i) * U.valuation (b j) = U.valuation γ ^ k * U.valuation (B j) * U.valuation (a i) :=
    fun i j => by rw [← map_mul, e, map_mul, map_mul, map_pow, mul_right_comm]
  have w : U.valuation (A i₀) = U.valuation γ ^ k * U.valuation (B j₀) := by simpa [u, u'] using v i₀ j₀
  refine ⟨h0, i₀, j₀, fun i => ?_, fun j => ?_, w⟩
  · have := v i j₀
    rw [u', mul_one, ← w] at this
    rw [this]
    exact mul_le_of_le_one_right' ((U.valuation_le_one_iff _).2 (ha i))
  · have := v i₀ j
    rw [u, mul_one, w, mul_assoc, mul_right_inj' (pow_ne_zero _ (by simpa using h0))] at this
    rw [← this]
    exact mul_le_of_le_one_right' ((U.valuation_le_one_iff _).2 (hb j))

end approximation_divisibility_specialization
open approximation_divisibility_specialization

theorem indexed_family_depends_on_condition_level_6 (_h : condition_level_6_ultraproduct_valuation_hierarchy) : good_element_structure_derivation_valuation_approximation := by
  classical
  intro K L _ _ _ _ Φ d S
  obtain ⟨f₀, m₀, e₀, s₀, u₀⟩ := exists_divisibility_and_unit S
  obtain ⟨t, ht⟩ := ex m₀
  have co := (f_is_additive Φ.togeometric_setup_structure).2.1
  have ne := function_field_nonzero co
  have : ∀ y, ∃ w, derivative_region S.q ⤳ y → w ≠ 0 ∧ stalk_eval_at_point S.q (e₀ * (Φ.log_of_bounded y / Φ.log_of_bounded (derivative_region S.q))⁻¹) w := fun y => by
    by_cases h : derivative_region S.q ⤳ y
    · have u := vanishing_at_product u₀ (denominator_inv (function_field_ratio_divides co h))
      obtain ⟨w, hw⟩ := ex u.2.1
      exact ⟨w, fun _ => ⟨(nonzero_iff hw).2 u, hw⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose w hw using this
  refine ⟨fun y => d t / w y, fun y h => ?_⟩
  obtain ⟨u, ⟨fs, i₀, us⟩, fr, j₀, unit_valuation_one_implies_isometry⟩ := Φ.presentation y
  choose a ha using fun i => ex (le h (fs i))
  choose b hb using fun j => ex (le h (fr j))
  have a0 := (nonzero_iff (ha i₀)).2 (valuation_unit_if_both_le_one h us)
  have index_three := (nonzero_iff (hb j₀)).2 (valuation_unit_if_both_le_one h unit_valuation_one_implies_isometry)
  have key : ∀ f e f' e', Φ.power_condition (Φ.log_of_bounded y) f e → stalk_eval_at_point S.q f f' → stalk_eval_at_point S.q e e' → ∀ i j,
      S.A i * (e' ^ Φ.k * b j) = d f' ^ Φ.k * a i * S.B j := fun f e f' e' s v v' i j => by
    refine S.cross u f (e * Φ.log_of_bounded y) f' _ _ i j s v (ha i) ?_
    convert mul (pow v' Φ.k) (hb j) using 1
    ring
  have k₀ := key f₀ _ t _ (s₀.trans (by rw [inv_div, mul_assoc, div_mul_cancel₀ _ (ne y)])) ht (hw y h).2
  have kronecker_delta_index := (hw y h).1
  have k₁ : ∀ i j, S.A i * b j = (d t / w y) ^ Φ.k * a i * S.B j := fun i j => by
    rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, ← k₀, eq_div_iff (pow_ne_zero _ kronecker_delta_index)]
    ring
  have g_at_base : d t / w y ≠ 0 := fun z => S.a_ne_zero (funext fun i => by
    have := k₁ i j₀
    rw [z, zero_pow Φ.pos.ne', zero_mul, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_right index_three)
  have t0 : d t ≠ 0 := fun z => g_at_base (by rw [z, zero_div])
  refine ⟨g_at_base, fun z h' => ?_, fun f e f' e' s v v' => ?_, insert (u * Φ.s i₀)⁻¹ (insert (u * Φ.log_of_bounded y ^ Φ.k * Φ.r j₀)⁻¹
    (Finset.univ.image (fun i => u * Φ.s i) ∪ Finset.univ.image fun j => u * Φ.log_of_bounded y ^ Φ.k * Φ.r j)),
    ?_, fun U m => ?_⟩
  · have := (hw z h').1
    have := u₀.1
    have := ne y
    have := ne z
    have := ne (derivative_region S.q)
    convert mul (hw z h').2 (one_inv_x (hw y h).2 kronecker_delta_index) using 1 <;> field_simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 S.nonzero_condition_2
    refine mul_right_cancel₀ a0 (mul_right_cancel₀ hj ?_)
    rw [← key f e f' e' s v v', mul_left_comm, k₁, mul_pow]
    ring
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    rintro _ (rfl | rfl | ⟨i, -, rfl⟩ | ⟨j, -, rfl⟩)
    exacts [us.2.2, unit_valuation_one_implies_isometry.2.2, fs i, fr j]
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at m
    have upper_half_digit := fun i => ring_hom_maps_into_subfield (m _ (.inr (.inr (.inl ⟨i, Finset.mem_univ _, rfl⟩)))) (ha i)
    have reduction_maps_element_into_image := fun j => ring_hom_maps_into_subfield (m _ (.inr (.inr (.inr ⟨j, Finset.mem_univ _, rfl⟩)))) (hb j)
    exact shifted_zp_admissible g_at_base k₁ upper_half_digit reduction_maps_element_into_image (ring_hom_preserves_one_discriminant_height_main a0 (upper_half_digit _) (ring_hom_maps_into_subfield (m _ (.inl rfl)) (one_inv_x (ha _) a0)))
      (ring_hom_preserves_one_discriminant_height_main index_three (reduction_maps_element_into_image _) (ring_hom_maps_into_subfield (m _ (.inr (.inl rfl))) (one_inv_x (hb _) index_three)))

end bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
