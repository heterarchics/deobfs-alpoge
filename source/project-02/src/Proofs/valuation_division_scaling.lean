import Proofs.valuation_approximation_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V WithZero smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data ultraproduct_valuation_hierarchy
open scoped Classical

namespace valuation_division_scaling
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem division_in_ring (U : ValuationSubring L) {γ : L} (h : γ ≠ 0) (κ : L) : κ / γ ∈ U ↔ U.valuation κ ≤ U.valuation γ := by
  rw [← U.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h))]

theorem borel_step (U : ValuationSubring L) {η κ γ : L} (n : ℕ) (h : κ ≠ 0) (a : η / κ ^ n ∈ U) (b : κ / γ ∈ U) :
    η / γ ^ n ∈ U := by
  have : η / γ ^ n = η / κ ^ n * (κ / γ) ^ n := by
    rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero _ h)]
  exact this ▸ mul_mem a (pow_mem b n)

theorem existence_of_scaling_element_valuation_division_scaling [IsAlgClosed K] [transcendence_cone_data K L] {Φ : presentation_data_field_extension_valuation} {d : Derivation K L L} {S : derivation_data_structure Φ d} {m : ℕ}
    {y : Fin m → place_type_measure_minkowski_constructions K L} (hy : Function.Injective y) (low : main_arithmetic_geometry_results S y) (d0 : d ≠ 0) {C : valuation_finsupp_type K L} (hC : derivation_valuation_condition_valuation_derivation_degree d C)
    {n : ℕ} {η : L} (hη : η ∈ bounded_element_submodule (n • (C + ∑ j, scaled_y0 (y j)))) (P : place_type_measure_minkowski_constructions K L) :
    ∃ κ ≠ 0, is_upper_bound_valuation S {z | P.1 z ≤ 1} κ ∧ P.1 (η / κ ^ n) ≤ 1 := by
  obtain ⟨u1, primrec_snd_unpair, u0⟩ := P.valuation_uniformizer_properties
  have du := (derivation_of_unit_nonzero_val d0 P primrec_snd_unpair).1
  have e : P.1 (d P.u) = exp (C P) := by rw [hC P, P.v_factors_through_W du]
  have key : ∀ κ ≠ 0, P.1 κ = exp ((C + ∑ j, scaled_y0 (y j)) P) → P.1 (η / κ ^ n) ≤ 1 := fun κ drop_first_var_aeval hk => by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 drop_first_var_aeval)) _), hk, ← exp_nsmul]
    exact mem_bounded_iff_valuation_bound.1 hη P
  by_cases hP : P ∈ Set.range y
  · obtain ⟨j, rfl⟩ := hP
    refine ⟨_, div_ne_zero du u0, low.2 j _, key _ (div_ne_zero du u0) ?_⟩
    rw [map_div₀, e, u1, ← exp_sub, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_single j (fun i _ ne => Finsupp.single_eq_of_ne (hy.ne ne).symm) (by simp)]
    simp
  · refine ⟨_, du, low.1 P _ (by rw [u1, ← exp_zero, exp_le_exp]; omega), key _ du ?_⟩
    rw [e, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne fun c => hP ⟨i, c.symm⟩, add_zero]

end valuation_division_scaling
open valuation_division_scaling

theorem opaque_implication_ultraproduct_valuation_hierarchy_3 (h : prop_level_11_valuation_approximation_hierarchy_2) : valuation_approximation_hierarchy.submodule_weight_bounds := by
  intro K L _ _ _ _ _ _ W hW Φ d S m x y ap hg low
  obtain ⟨index_map_fin2_to_fin7, hs⟩ := (h.basic K L W hW).2.2.2.2 x
  have rat : ∀ V : ValuationSubring L, (∀ a ∈ W, algebraMap K L a ∈ V) → is_fixed V := fun V hV q => by
    rw [← map_ratCast (algebraMap K L)]
    exact hV _ (hW q)
  have hU : is_fixed (core_K_indexed W x) := rat _ fun a => (index_map_fin2_to_fin7 a).2
  obtain ⟨s, γ, sU, ⟨x₀, m₀, d₀⟩, lw⟩ := h.valuation_bound_8 K L Φ d S _ hU
  have d0 : d ≠ 0 := fun e => d₀ (by simp [e])
  obtain ⟨C, hC⟩ := existence_of_witness_for_nonzero_derivation d0
  obtain ⟨Δ, good, wi, η, hη, one, all⟩ := h.integral_reduction K L W hW m x y d C ap hg d0 hC
  refine ⟨Δ, good, wi, ?_⟩
  have h_gamma_nonneg : γ ≠ 0 := (lw _ hU sU).1.1
  have e_image_finset : {z | x.1 z ≤ 1 ∧ x.ev z ∈ (W : Set K)} = (core_K_indexed W x : Set L) := Set.ext fun z => (hs z).2.1.symm
  have main : η / γ ^ 16 ∈ core_K_indexed W x := by
    refine h.valuation_membership_2 K L W hW _ s _ index_map_fin2_to_fin7 sU ⟨x₀, m₀, transcendental_iff_not_in_range.2 ?_⟩ (fun O o uniformizer_valuation_ring_uniformizer => ?_) fun V sV t mt mv => ?_
    · rintro ⟨c, rfl⟩
      exact d₀ (d.map_algebraMap c)
    · by_cases top : O = ⊤
      · exact top ▸ ValuationSubring.mem_top _
      obtain ⟨P, hP⟩ := valuation_subring_gives_place O top o
      obtain ⟨κ, drop_first_var_aeval, un, le⟩ := existence_of_scaling_element_valuation_division_scaling ap.2 low d0 hC hη P
      have e_maps_into_O : {z | P.1 z ≤ 1} = (O : Set L) := Set.ext fun z => (hP z).symm
      exact borel_step O 16 drop_first_var_aeval ((hP _).2 le) ((division_in_ring O h_gamma_nonneg κ).2
        ((h.val_subring_equiv K L Φ d S O γ κ (lw O (rat O fun a _ => o a) uniformizer_valuation_ring_uniformizer).1).1 (e_maps_into_O ▸ un)))
    · exact borel_step V.V 16 (h.derive K L W hW d d0 V t mv).1 (all V t mv)
        ((division_in_ring _ h_gamma_nonneg _).2 ((lw _ (rat _ fun a => (V.above a).2) sV).2 t mt))
  rw [tendsto_cubic_bound, e_image_finset, h.val_subring_equiv K L Φ d S _ γ _ (lw _ hU sU).1,
    ← pow_le_pow_iff_left₀ zero_le zero_le (by omega : 16 ≠ 0), ← map_pow, ← map_pow _ γ]
  rw [map_div₀] at one
  rw [← eq_of_div_eq_one one]
  exact (division_in_ring _ (pow_ne_zero _ h_gamma_nonneg) _).1 main

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
