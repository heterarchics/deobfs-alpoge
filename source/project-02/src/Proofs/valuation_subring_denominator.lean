import Proofs.adic_subring_integral

namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_subring_ideal_avoidance
open valuation_derivation_degree.V IsLocalRing Polynomial adic_subring_valuation

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {U U' : ValuationSubring L}
  {f φ x : L}

theorem exists_scalar_in_valuation_submodule {C F : Type} [CommRing C] [Field F] (ρ : C →+* F) (I : Ideal C) (h : ∀ y ∈ I, ρ y ≠ 1) :
    ∃ O : ValuationSubring F, ∀ y, ρ y ∈ O ∧ (y ∈ I → O.valuation (ρ y) < 1) := by
  obtain ⟨O, h1, h2⟩ := (I.map ρ.rangeRestrict).image_subset_nonunits_valuationSubring fun e => by
    obtain ⟨y, hy, e⟩ := (Ideal.mem_map_iff_of_surjective _ ρ.rangeRestrict_surjective).1
      ((Ideal.eq_top_iff_one _).1 e)
    exact h y hy (congrArg Subtype.val e)
  exact ⟨O, fun y => ⟨h1 ⟨y, rfl⟩, fun hy => O.mem_nonunits_iff.1 (h2 ⟨_, Ideal.mem_map_of_mem _ hy, rfl⟩)⟩⟩

theorem valuation_lt_one_characterization {F : Type} [Field F] (O : ValuationSubring F) {y : F} : O.valuation y < 1 ↔ y = 0 ∨ y⁻¹ ∉ O := by
  rw [← O.mem_nonunits_iff, O.mem_nonunits_iff_or]

theorem algebraMap_valuation_lt_one_iff (hU : weighted_homogeneous_support_condition W U) {a : K} : U.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  rw [valuation_lt_one_characterization, valuation_lt_one_characterization, ← map_inv₀, hU, _root_.map_eq_zero]

theorem division_in_subring_iff_valuation_le {F : Type} [Field F] (O : ValuationSubring F) {y z : F} (h : z ≠ 0) :
    y / z ∈ O ↔ O.valuation y ≤ O.valuation z := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (by simpa [zero_lt_iff] using h)]

theorem loc_scale {T : Set (lifted_valuation L W)} (hT : T.Finite) (ne : T.Nonempty) (x0 : x ≠ 0)
    (h : ∀ V : lifted_valuation L W, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) : ∃ a : K, a ≠ 0 ∧
      (∃ V ∈ T, V.V.valuation x = V.V.valuation (algebraMap K L a)) ∧ ∀ V ∈ T, x / algebraMap K L a ∈ V.V := by
  choose a ha using h
  obtain ⟨V, hV, interleave_sequences_transcendental_element_existence⟩ := T.exists_max_image (fun V => W.valuation (a V)) hT ne
  have a0 : a V ≠ 0 := fun e => x0 (by simpa [e] using ha V)
  have h_gamma_weighted : algebraMap K L (a V) ≠ 0 := by simpa using a0
  refine ⟨a V, a0, ⟨V, hV, ha V⟩, fun V' h' => ?_⟩
  rw [division_in_subring_iff_valuation_le _ h_gamma_weighted, ha, ← division_in_subring_iff_valuation_le _ h_gamma_weighted, ← map_div₀, V'.above, division_in_subring_iff_valuation_le _ a0]
  exact interleave_sequences_transcendental_element_existence V' h'

theorem subring_inclusion_monotonicity {R R' : Subring K} (h : R ≤ R') : integral_closure_gen_valuation_ring_axioms R φ ≤ integral_closure_gen_valuation_ring_axioms R' φ := fun _ hy =>
  mem_adjoin_iff_isIntegral_valuation_ring_axioms.2 (is_integral_of_le_subring (gen_mono_x h subset_rfl) (mem_adjoin_iff_isIntegral_valuation_ring_axioms.1 hy))

theorem valuation_closure_element (hφ : φ ∈ U) (hB : integral_closure_gen_valuation_ring_axioms W.toSubring φ ≤ U'.toSubring) (h : ¬ center_subring W φ U ≤ U'.toSubring) :
    ∃ s ∈ den W U φ, U'.valuation s < 1 := by
  by_contra! c
  refine h fun y hy => (U'.valuation_le_one_iff _).1 ?_
  obtain ⟨s, a, b⟩ := (mem_iff_exists_s hφ).1 hy
  refine le_trans ?_ ((U'.valuation_le_one_iff _).2 (hB b))
  rw [map_mul]
  exact le_mul_of_one_le_left' (c s a)

theorem clear [IsAlgClosed K] [transcendence_cone_data K L] (hφ : φ ∈ U)
    (top : ∀ x, x ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring K) φ ↔ ∀ Q : place_type_measure_minkowski_constructions K L, Q.1 φ ≤ 1 → Q.1 x ≤ 1)
    (h : ∀ Q : place_type_measure_minkowski_constructions K L, (∀ y ∈ center_subring W φ U, Q.1 y ≤ 1) → Q.1 x ≤ 1) :
    ∃ s ∈ den W U φ, s * x ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring K) φ := by
  classical
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨1, one_mem _, by simp⟩
  have hB : ∀ Q : place_type_measure_minkowski_constructions K L, Q.1 φ ≤ 1 → integral_closure_gen_valuation_ring_axioms W.toSubring φ ≤ Q.1.valuationSubring.toSubring := fun Q hQ y hy =>
    (top y).1 (subring_inclusion_monotonicity le_top hy) Q hQ
  obtain ⟨s, a, b⟩ := derivation_common_divisor (den W U φ) ((polys_coeff_ne_one_finite (k := K) x0).toFinset.filter fun Q => Q.1 φ ≤ 1)
    (fun Q => Q.1.valuationSubring.toSubring) (fun _ => x) (fun Q hQ s hs => hB Q (Finset.mem_filter.1 hQ).2 hs.1)
    fun Q hQ => by
      by_cases c : center_subring W φ U ≤ Q.1.valuationSubring.toSubring
      · exact ⟨1, one_mem _, by rw [one_mul]; exact h Q c⟩
      obtain ⟨s, a, b⟩ := valuation_closure_element hφ (hB Q (Finset.mem_filter.1 hQ).2) c
      obtain ⟨N, hN⟩ := (valuation_power_tends_to_zero Q (Q.1.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.2 b) x 0).exists
      exact ⟨s ^ N, pow_mem a N, by rw [mul_comm]; exact hN.le⟩
  refine ⟨s, a, (top _).2 fun Q hQ => ?_⟩
  by_cases c : Q.1 x = 1
  · rw [map_mul, c, mul_one]; exact hB Q hQ a.1
  · exact b Q (by simp [hQ, c])

theorem transcendental_element_replacement (hU : weighted_homogeneous_support_condition W U) (ci : relevant_valuations_set W f⁻¹ = relevant_valuations_set W f) (hf : Transcendental K f) (m : ¬ row_op_closed_property K U f) :
    ∃ φ ∈ U, Transcendental K φ ∧ ¬ row_op_closed_property K U φ ∧ relevant_valuations_set W f = relevant_valuations_set W φ ∧ ∀ T, center_subring W f T = center_subring W φ T := by
  obtain ⟨φ, hφ, rfl | rfl, e⟩ := indicator_one W U f
  · exact ⟨_, hφ, hf, m, rfl, e⟩
  · exact ⟨_, hφ, fun c => hf (by simpa using c.inv), fun c => m ((Set.ext_iff.1 ci ⟨U, hU, _, c⟩).1 c),
      ci.symm, e⟩

theorem inverse_one_minus_x_in_set (hx : x ∈ center_subring W f U) (h : U.valuation x < 1) : 1 - x ≠ 0 ∧ (1 - x)⁻¹ ∈ center_subring W f U := by
  have := U.valuation.map_one_sub_of_lt h
  exact ⟨fun e => by simp [e] at this, valuation_ring_unit_inverse (sub_mem (one_mem _) hx) this⟩

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_subring_ideal_avoidance
