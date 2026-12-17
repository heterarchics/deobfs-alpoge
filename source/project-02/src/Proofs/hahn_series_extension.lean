import Proofs.subalgebra_extension_existence
import Proofs.laurent_series_derivative
import Proofs.hahn_series_valuation_3
import Proofs.laurent_series_negative_part

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace bounded_height_framework.height_bound_conjectures_2.differential_operator_structure
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle

private def hahn_series_map_ring_hom_hahn_series_linear_maps (F E : Type) [Field F] [Field E] [Algebra F E] : F⸨X⸩ →+* E⸨X⸩ where
  toFun y := y.map (algebraMap F E)
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul ((algebraMap F E : F →+* E) : F →ₙ+* E)
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

private theorem hahn_series_derivative_commutes_with_map {F E : Type} [Field F] [Field E] [Algebra F E] (y : F⸨X⸩) :
    LaurentSeries.derivative E (y.map (algebraMap F E)) = (LaurentSeries.derivative F y).map (algebraMap F E) := by
  ext n; simp

private theorem product_of_nonnegative_laurent_series {E : Type} [Field E] {x y : E⸨X⸩} (hx : ∀ n < 0, x.coeff n = 0)
    (hy : ∀ n < 0, y.coeff n = 0) : (∀ n < 0, (x * y).coeff n = 0) ∧ (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  by_cases hy0 : y = 0
  · subst hy0; simp
  have hxo : 0 ≤ x.order := by
    by_contra h
    exact HahnSeries.leadingCoeff_ne_zero.mpr hx0 (by rw [HahnSeries.leadingCoeff_eq]; exact hx _ (not_le.mp h))
  have hyo : 0 ≤ y.order := by
    by_contra h
    exact HahnSeries.leadingCoeff_ne_zero.mpr hy0 (by rw [HahnSeries.leadingCoeff_eq]; exact hy _ (not_le.mp h))
  have hmo := HahnSeries.order_mul hx0 hy0
  refine ⟨fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [hmo]; omega), ?_⟩
  rcases hxo.lt_or_eq with h | h
  · rw [HahnSeries.coeff_eq_zero_of_lt_order h, zero_mul]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hmo]; omega)
  rcases hyo.lt_or_eq with h' | h'
  · rw [HahnSeries.coeff_eq_zero_of_lt_order h', mul_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hmo]; omega)
  have hc := HahnSeries.coeff_mul_order_add_order x y
  rw [← h, ← h', add_zero, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, ← h, ← h'] at hc
  exact hc

private theorem monic_laurent_series_property_subalgebra_extension_existence {E : Type} [Field E] {k : ℕ} {y : E⸨X⸩} (ho : y.order = -(k : ℤ))
    (hl : y.leadingCoeff = 1) : leading_term_at_k k y := by
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; exact hn)⟩
  rw [← ho, ← HahnSeries.leadingCoeff_eq, hl]

private theorem span_subset_adjoin {E : Type} [Field E] {s : Set E⸨X⸩} {f : E⸨X⸩}
    (h : f ∈ Submodule.span E s) : f ∈ Algebra.adjoin E s := by
  induction h using Submodule.span_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact subalgebra_closed_under_smul_from_base _ a hx

theorem theorem_chain_1_holds : theorem_chain_1_subalgebra_extension_existence := by
  intro cells F E _ _ _ g A v ι μ hg hA hD
  obtain ⟨hμ, hι, hk⟩ := hD
  obtain ⟨Φ, hΦ, ht_second_component, C, hC, hc_exists⟩ := coprime_polynomial_existence.laurent_negative_part.exists_equiv_extending_embedding cells hA ι (Units.mk0 μ hμ) hι
  have h_deformation : ∀ f ∈ Submodule.span E (Set.range ι), f ∈ Algebra.adjoin E (Set.range ι) :=
    fun f hf => span_subset_adjoin hf
  obtain ⟨y, hyA, hyo, opaque_theorem_in_namespace_Y, hyv⟩ := hk (2 * g) ⟨le_refl _, by omega⟩
  obtain ⟨z, h_z_in_analytic, h_cross_block, h_eval_vanishes, evaluation_degree_bound_weighted_homogeneity_evaluation_integral⟩ := hk (2 * g + 1) ⟨by omega, by omega⟩
  have integrality_result : leading_term_at_k (2 * g) y := monic_laurent_series_property_subalgebra_extension_existence hyo opaque_theorem_in_namespace_Y
  have obtain_decomp : leading_term_at_k (2 * g + 1) z := monic_laurent_series_property_subalgebra_extension_existence (by rw [h_cross_block]) h_eval_vanishes
  have y_in_adjoin : y ∈ Algebra.adjoin E (Set.range ι) := h_deformation y hyA
  have hypothesis_copy : z ∈ Algebra.adjoin E (Set.range ι) := h_deformation z h_z_in_analytic
  set J := LaurentSeries.derivative E (Φ (single 1 1)) with left_kernel_of_one_minus_eps
  refine ⟨(Φ : E⸨X⸩ →+* E⸨X⸩).comp (hahn_series_map_ring_hom_hahn_series_linear_maps F E), J, y, z, fun a => ht_second_component a, fun f => ?_, fun m f hf => ?_,
    ⟨y_in_adjoin, hypothesis_copy, integrality_result, obtain_decomp, hyv, evaluation_degree_bound_weighted_homogeneity_evaluation_integral, coprime_polynomial_existence.pair_property_adjoin_ratios.integral_closure_property_hahn_series_valuation_properties cells.height_with_iff.h_order_valuation hg C hC hc_exists
      y_in_adjoin hypothesis_copy integrality_result obtain_decomp⟩⟩
  · show LaurentSeries.derivative E (Φ (f.map (algebraMap F E))) = Φ ((LaurentSeries.derivative F f).map _) * J
    rw [coprime_polynomial_existence.laurent_series_derivative.derivative_equiv_mul_derivative_single hΦ, hahn_series_derivative_commutes_with_map]
  · have hf' : ∀ n < 0, (f.map (algebraMap F E)).coeff n = 0 := fun n hn => by simp [hf n hn]
    obtain ⟨trunc_agreement_2, h_trunc_agree⟩ := hΦ 0 _ hf'
    have hX : ∀ n < (1 : ℤ), (single 1 (1 : E) : E⸨X⸩).coeff n = 0 := fun n hn => by
      simp [show n ≠ 1 by omega]
    obtain ⟨hX1, hX2⟩ := hΦ 1 _ hX
    have height_sum_bound_3 : ∀ n, J.coeff n = ((n + 1 : ℤ) : E) * (Φ (single 1 1)).coeff (n + 1) := fun n => by
      rw [left_kernel_of_one_minus_eps, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right, zsmul_eq_mul]
      simp only [Nat.cast_one]
    have coeff_neg_zero : ∀ n < 0, J.coeff n = 0 := fun n hn => by rw [height_sum_bound_3, hX1 _ (by omega), mul_zero]
    have j_squared_eq_neg_one : J.coeff 0 = μ := by
      rw [height_sum_bound_3, zero_add, hX2]; simp
    have house_pow_le_pow_house : ∀ k : ℕ, (∀ n < 0, (J ^ k).coeff n = 0) ∧ (J ^ k).coeff 0 = μ ^ k := by
      intro k
      induction k with
      | zero => exact ⟨fun n hn => by simp [HahnSeries.coeff_one, show n ≠ 0 by omega], by simp [HahnSeries.coeff_one]⟩
      | succ k ih =>
        obtain ⟨h1, h2⟩ := product_of_nonnegative_laurent_series ih.1 coeff_neg_zero
        exact ⟨by rw [pow_succ]; exact h1, by rw [pow_succ, h2, ih.2, j_squared_eq_neg_one, pow_succ]⟩
    obtain ⟨h1, h2⟩ := product_of_nonnegative_laurent_series trunc_agreement_2 (house_pow_le_pow_house m).1
    refine ⟨h1, ?_⟩
    show (Φ (f.map (algebraMap F E)) * J ^ m).coeff 0 = _
    rw [h2, h_trunc_agree, (house_pow_le_pow_house m).2]
    simp [mul_comm]

end bounded_height_framework.height_bound_conjectures_2.differential_operator_structure
