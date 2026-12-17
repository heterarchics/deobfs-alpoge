import Proofs.valuation_approximation_hierarchy
import Proofs.teichmuller_expansion

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V IsLocalRing WithZero
open scoped Classical LaurentSeries
open smooth_proper_integral_curve.dvr_embedding_main_theorem

namespace compatible_extension_valuation
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : place_type_measure_minkowski_constructions K L} {u : L}

theorem valuation_ring_ordering_by_irreducible {z : L} (h : x.1 z < 1) : x.1 z ≤ exp (-1) := by
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  · have := (x.valuation_of_over_prime_positive z0).2 h
    rw [x.v_factors_through_W z0, exp_le_exp]
    omega

theorem map_ne_zero_2 (h : x.to_fin_conversion u = 1) : u ≠ 0 := fun e => by simp [e, place_type_measure_minkowski_constructions.to_fin_conversion] at h

theorem valuation_of_power_valuation_power_properties (h : x.to_fin_conversion u = 1) (n : ℤ) : x.1 (u ^ n) = exp (-n) := by
  rw [x.v_factors_through_W (zpow_ne_zero n (map_ne_zero_2 h)), x.valuation_int_pow_scales, h, mul_one]

theorem embedding_commutes_with_rational_function (h : x.to_fin_conversion u = 1) {z : L} (z0 : z ≠ 0) : x.1 (z / u ^ x.to_fin_conversion z) = 1 := by
  rw [map_div₀, valuation_of_power_valuation_power_properties h, x.v_factors_through_W z0, div_self exp_ne_zero]

theorem homomorphism_maps_power_to_hahn_series {J : L →ₐ[K] K⸨X⸩} (h : J u = HahnSeries.single 1 1) (n : ℤ) :
    J (u ^ n) = HahnSeries.single n 1 := by
  rw [map_zpow₀, h, ← RatFunc.single_zpow]

theorem sufficient_conditions_for_compatible_extension (h : x.to_fin_conversion u = 1) {J : L →ₐ[K] K⸨X⸩} (e : J u = HahnSeries.single 1 1)
    (r : ∀ z, x.1 z ≤ 1 → 0 ≤ (J z).order) : compatible_extension x u J := ⟨e, fun z => by
  rcases eq_or_ne z 0 with rfl | z0
  · simp [place_type_measure_minkowski_constructions.to_fin_conversion]
  have p0 := zpow_ne_zero (x.to_fin_conversion z) (map_ne_zero_2 h)
  have kronecker_delta_index : J (z / u ^ x.to_fin_conversion z) ≠ 0 := (map_ne_zero J).2 (div_ne_zero z0 p0)
  have h1 := r _ (embedding_commutes_with_rational_function h z0).le
  have h2 := r (z / u ^ x.to_fin_conversion z)⁻¹ (by rw [map_inv₀, embedding_commutes_with_rational_function h z0, inv_one])
  have h3 := order_mul_inv_eq_zero _ kronecker_delta_index
  have h4 := HahnSeries.order_mul kronecker_delta_index ((map_ne_zero J).2 p0)
  rw [← map_mul, div_mul_cancel₀ _ p0, homomorphism_maps_power_to_hahn_series e, HahnSeries.order_single one_ne_zero] at h4
  rw [map_inv₀] at h2
  omega⟩

theorem existence_of_compatible_extension_alg_closed [IsAlgClosed K] [transcendence_cone_data K L] (h : x.to_fin_conversion u = 1) : ∃ J, compatible_extension x u J := by
  have u0 := map_ne_zero_2 h
  have hu : x.1 u = exp (-1) := by rw [x.v_factors_through_W u0, h]
  have hu1 : x.1 u < 1 := (x.valuation_of_over_prime_positive u0).1 (by omega)
  obtain ⟨P, hP⟩ : ∃ P : ValuationSubring L, ∀ z, z ∈ P ↔ x.1 z ≤ 1 := ⟨x.1.valuationSubring, fun _ => Iff.rfl⟩
  let ι : K →+* P := (algebraMap K L).codRestrict P fun a => (hP _).2 (valuation_unit_bound_valuation_derivation_degree x a)
  let ϖ : P := ⟨u, (hP _).2 hu1.le⟩
  have h_varpi_ne_zero : ϖ ≠ 0 := fun e => u0 (congrArg Subtype.val e)
  have hϖ : ¬IsUnit ϖ := fun e => by
    have := (hP _).1 (unit_in_valuation_subring_inv e)
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 u0))] at this
    exact hu1.not_ge this
  have hd : ∀ z : P, ∃ c : K, ϖ ∣ z - ι c := fun z => by
    refine ⟨x.ev z, ⟨(z - algebraMap K L (x.ev z)) / u, (hP _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [map_div₀, hu]
      exact div_le_one_of_le₀ (valuation_ring_ordering_by_irreducible (x.valuation_sub_algebra_map_lt_one ((hP _).1 z.2))) zero_le
    · exact (mul_div_cancel₀ _ u0).symm
  let multiplicative_map_structure := J ι ϖ hd hϖ h_varpi_ne_zero
  have h_teichmuller : multiplicative_map_structure ϖ = PowerSeries.X := teichmuller_of_varpa ι ϖ hd hϖ h_varpi_ne_zero
  have height_sum_bound_3 : ∀ c, multiplicative_map_structure (ι c) = PowerSeries.C c := teichmuller_of_constant ι ϖ hd hϖ h_varpi_ne_zero
  have hinj : Function.Injective multiplicative_map_structure := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra kernel_nonzero
    have z0 : (z : L) ≠ 0 := fun e => kernel_nonzero (Subtype.ext e)
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((x.valuation_le_one_implies_int_val_nonneg z).2 ((hP _).1 z.2))
    have hw := embedding_commutes_with_rational_function h z0
    rw [hn, zpow_natCast] at hw
    have e : ϖ ^ n = z * ⟨(z / u ^ n)⁻¹, (hP _).2 (by rw [map_inv₀, hw, inv_one])⟩ := Subtype.ext (by
      change u ^ n = z * (z / u ^ n)⁻¹
      rw [inv_div, mul_div_cancel₀ _ z0])
    have := congrArg multiplicative_map_structure e
    rw [map_mul, hz, zero_mul, map_pow, h_teichmuller] at this
    exact pow_ne_zero n PowerSeries.X_ne_zero this
  let g : P →+* K⸨X⸩ := (HahnSeries.ofPowerSeries ℤ K).comp multiplicative_map_structure
  have hg : Function.Injective g := HahnSeries.ofPowerSeries_injective.comp hinj
  let iterated_ratio_product : L →+* K⸨X⸩ := IsFractionRing.lift hg
  have iterated_ratio_eq_g : ∀ z : P, iterated_ratio_product (z : L) = g z := fun z => IsFractionRing.lift_algebraMap hg z
  refine ⟨{ iterated_ratio_product with commutes' := fun c => ?_ }, sufficient_conditions_for_compatible_extension h ?_ fun z hz => ?_⟩
  · change iterated_ratio_product ((ι c : P) : L) = _
    rw [iterated_ratio_eq_g, RingHom.comp_apply, height_sum_bound_3, HahnSeries.ofPowerSeries_C, hahn_series_algebra_map_is_constant]
  · change iterated_ratio_product (ϖ : L) = _
    rw [iterated_ratio_eq_g, RingHom.comp_apply, h_teichmuller, HahnSeries.ofPowerSeries_X]
  · change 0 ≤ (iterated_ratio_product ((⟨z, (hP _).2 hz⟩ : P) : L)).order
    rw [iterated_ratio_eq_g, RingHom.comp_apply]
    exact j_map_adjoin_has_nonneg_order _

variable {J : L →ₐ[K] K⸨X⸩}

theorem over_coefficient_identity (h : compatible_extension x u J) : x.to_fin_conversion u = 1 := by rw [← h.2, h.1, HahnSeries.order_single one_ne_zero]

theorem tensor_val_log_bound (h : compatible_extension x u J) (z : L) (n : ℤ) : x.1 z ≤ exp n ↔ ∀ l < -n, (J z).coeff l = 0 := by
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  rw [← HahnSeries.le_order_iff_forall ((map_ne_zero J).2 z0), h.2, x.v_factors_through_W z0, exp_le_exp, neg_le]

theorem shift (h : compatible_extension x u J) (z : L) (n l : ℤ) : (J (z * u ^ n)).coeff (l + n) = (J z).coeff l := by
  rw [map_mul, homomorphism_maps_power_to_hahn_series h.1, HahnSeries.coeff_mul_single_add, mul_one]

theorem lead [IsAlgClosed K] [transcendence_cone_data K L] (h : compatible_extension x u J) (z : L) (n : ℤ) (hz : x.1 z ≤ exp n) :
    (J z).coeff (-n) = x.ev (z * u ^ n) := by
  have h1 : x.1 (z * u ^ n) ≤ 1 := by
    rw [map_mul, valuation_of_power_valuation_power_properties (over_coefficient_identity h), exp_neg]
    exact mul_inv_le_one_of_le₀ hz zero_le
  have h2 := (tensor_val_log_bound h _ _).1 (valuation_ring_ordering_by_irreducible (x.valuation_sub_algebra_map_lt_one h1)) 0 (by omega)
  rw [map_sub, J.commutes, hahn_series_algebra_map_is_constant, HahnSeries.coeff_sub, HahnSeries.C_apply,
    HahnSeries.coeff_single_same, sub_eq_zero] at h2
  rw [← h2, ← shift h z n, neg_add_cancel]

end compatible_extension_valuation

open compatible_extension_valuation in
theorem level_one_implies_laurent_expansion_property (_h : level_1_prop) : valuation_approximation_hierarchy.has_laurent_expansion_property := fun _ _ _ _ _ _ _ _ _ _ =>
  ⟨⟨existence_of_compatible_extension_alg_closed, fun ⟨_, h⟩ => over_coefficient_identity h⟩, fun _ h z => ⟨tensor_val_log_bound h z, lead h z, shift h z⟩⟩

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
