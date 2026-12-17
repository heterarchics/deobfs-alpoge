import Proofs.aeval_coefficient_evaluation

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.discriminant_resultant_valuation_subring
open valuation_derivation_degree.V Polynomial Module IntermediateField IsLocalRing

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L]

theorem divisor_positive_part_eq_max {X : Type} (D : X →₀ ℤ) (x : X) : D⁺ x = max (D x) 0 := by
  rw [posPart_def, Finsupp.sup_apply]; rfl

theorem divisor_negative_part_eq_max_neg {X : Type} (D : X →₀ ℤ) (x : X) : D⁻ x = max (-D x) 0 := by
  rw [negPart_def, Finsupp.sup_apply]; rfl

theorem dual_submodule_construction (h : has_property_valuation_ring_axioms_5) {t : L} (ht : Transcendental K t) (S : Finset (place_type_measure_minkowski_constructions K L)) (a : place_type_measure_minkowski_constructions K L → K) :
    ∃ y : L, ∀ P : place_type_measure_minkowski_constructions K L, P.1 t ≤ 1 → P.1 y ≤ 1 ∧ (P ∈ S → P.1 (y - algebraMap K L (a P)) < 1) := by
  classical
  have := transcendental_finite_dimensional_valuation_derivation_degree ht
  have hj := (h.construct_jacket_instance K L).2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * genus_2 K L + S.card := ⟨_, rfl⟩
  have hd : (1 : ℤ) ≤ (monomial_weight K t)⁻.degree := by
    rw [transcendental_negative_degree ht]
    exact_mod_cast Module.finrank_pos
  have hS : ∀ P, (∑ R ∈ S, scaled_y0 R : valuation_finsupp_type K L) P = if P ∈ S then 1 else 0 := fun P => by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  obtain ⟨x, hx, hx'⟩ := hj (n • (monomial_weight K t)⁻) (n • (monomial_weight K t)⁻ - ∑ R ∈ S, scaled_y0 R)
    (sub_le_self _ (Finsupp.le_def.2 fun P => by rw [hS]; split_ifs <;> simp))
    (by
      simp only [map_sub, map_nsmul, map_sum, Finsupp.degree_single, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (n : ℤ) = 2 * genus_2 K L + S.card := by exact_mod_cast hn
      nlinarith [Int.natCast_nonneg n])
    (fun P => algebraMap K L (a P)) (fun P => (valuation_unit_bound_valuation_derivation_degree P _).trans (by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp, Finsupp.smul_apply, divisor_negative_part_eq_max_neg]
      exact nsmul_nonneg (le_max_right _ _) n))
  refine ⟨x, fun P hP => ?_⟩
  have h0 : (n • (monomial_weight K t)⁻) P = 0 := by
    rw [Finsupp.smul_apply, divisor_negative_part_eq_max_neg, valuation_of_element, max_eq_right (neg_nonpos.2 ((P.valuation_le_one_implies_int_val_nonneg t).2 hP)), smul_zero]
  refine ⟨by simpa [h0] using mem_bounded_iff_valuation_bound.1 hx P, fun h_weighted_homog_sum => ?_⟩
  have h1 : P.1 (algebraMap K L (a P) - x) ≤ WithZero.exp ((n • (monomial_weight K t)⁻ - ∑ R ∈ S, scaled_y0 R : valuation_finsupp_type K L) P) := hx' P
  rw [Finsupp.sub_apply, h0, hS, ite_eq_left h_weighted_homog_sum, Valuation.map_sub_swap] at h1
  refine h1.trans_lt ?_
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

omit [CharZero K] in
theorem positive_part_support_characterization {t : L} (ht : Transcendental K t) (h1 : ∀ P : place_type_measure_minkowski_constructions K L, |P.to_fin_conversion t| ≤ 1) :
    (monomial_weight K t)⁺.support.card = finrank K⟮t⟯ L ∧ ∀ P, P ∈ (monomial_weight K t)⁺.support ↔ P.1 t < 1 := by
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  have hm : ∀ P, P ∈ (monomial_weight K t)⁺.support ↔ 0 < P.to_fin_conversion t := fun P => by
    rw [Finsupp.mem_support_iff, divisor_positive_part_eq_max, valuation_of_element]
    omega
  refine ⟨?_, fun P => (hm P).trans (P.valuation_of_over_prime_positive t0)⟩
  have e := transcendental_positive_degree ht
  rw [Finsupp.degree_apply, Finset.sum_congr rfl (g := fun _ => 1) fun P hP => by
    have := (hm P).1 hP
    have := (abs_le.1 (h1 P)).2
    rw [divisor_positive_part_eq_max, valuation_of_element]
    omega] at e
  simpa using e

theorem residue_field_separation (h : has_property_valuation_ring_axioms_5) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {g : L} {m : ℕ}
    {Q : Fin m → place_type_measure_minkowski_constructions K L} (ν : counting_bound_axioms W g Q) (hν : ν.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation) :
    ∃ z ∈ integral_closure_gen_valuation_ring_axioms W.toSubring g, ∃ S : Finset (ResidueField W), S.card = finrank K⟮g⟯ L ∧ ∀ s ∈ S,
      ∃ (U : ValuationSubring L) (a : W), weighted_homogeneous_support_condition W U ∧ U.valuation g < 1 ∧
        U.valuation (z - algebraMap K L a) < 1 ∧ residue W a = s := by
  classical
  have hg := ν.tr
  have hc := h.closure K L W hW g hg
  have hb := h.basic K L W hW
  have hfin := hc.1
  have h_applied_11 := hc.2.2.2.2.1
  have := hb.1
  have := hb.2.1
  have le_valuation_subring := hb.2.2.1
  have h_place_height_2 := hb.2.2.2.1
  have hfr := (h.frame K L W hW g hg).1
  have hon := (h.surjective_cover K L W hW g m Q ν).1
  clear hc hb
  have hFn : ∀ V : lifted_valuation L W, transcendence_cone_data (ResidueField W) V.residue_field_of_lift := fun V => (le_valuation_subring V).1
  have pred_trace : ∀ V ∈ relevant_valuations_set W g, Transcendental (ResidueField W) (V.subgroup_map g) := fun V hV => ((le_valuation_subring V).2.2.1 g).1 hV
  have hz := fun V hV => positive_part_support_characterization (pred_trace V hV) fun P => hν.2 ⟨V, P⟩ hV
  obtain ⟨Z, morphism_evaluation_at_points, hZc⟩ : ∃ Z : Finset (tower_solution L W), (∀ b, b ∈ Z ↔ b.1 ∈ relevant_valuations_set W g ∧ b.2.1 (b.1.subgroup_map g) < 1) ∧
      Z.card = finrank K⟮g⟯ L := by
    refine ⟨hfin.toFinset.sigma fun V => (monomial_weight (ResidueField W) (V.subgroup_map g))⁺.support, fun b => ?_, ?_⟩
    · rw [Finset.mem_sigma, Set.Finite.mem_toFinset]
      exact and_congr_right fun hV => (hz _ hV).2 _
    · rw [Finset.card_sigma, ← hfr, finsum_mem_eq_finite_toFinset_sum _ hfin]
      exact Finset.sum_congr rfl fun V hV => (hz V (hfin.mem_toFinset.1 hV)).1
  have hN : ∀ b ∈ ν.N, b.2.1 (b.1.subgroup_map g) = 1 := by
    intro b h_b_le_n
    obtain ⟨a, ha, ho⟩ := hν.1 b (.inl h_b_le_n)
    have a_not_mem_w : a ∈ W := (W.valuation_le_one_iff a).1 ha.le
    have hgV : g ∈ b.1.V := (ν.on b h_b_le_n).1
    rw [b.1.red_sub hgV ((b.1.above a).2 a_not_mem_w), b.1.extend_valuation_algebra_map ⟨a, a_not_mem_w⟩] at ho
    have poly_f : residue W ⟨a, a_not_mem_w⟩ ≠ 0 := by
      rw [Ne, residue_eq_zero_iff, W.valuation_lt_one_iff]
      exact ha.not_lt
    have n0 : b.1.subgroup_map g - algebraMap _ _ (residue W ⟨a, a_not_mem_w⟩) ≠ 0 := fun e => by simp [e, place_type_measure_minkowski_constructions.to_fin_conversion] at ho
    have hlt := (b.2.valuation_of_over_prime_positive n0).1 (by omega)
    have h1 := b.2.2.2 _ poly_f
    exact (Valuation.map_eq_of_sub_lt _ (hlt.trans_eq h1.symm)).trans h1
  obtain ⟨e, he⟩ : ∃ e : tower_solution L W → ℕ, Set.InjOn e Z :=
    Set.countable_iff_exists_injOn.1 Z.finite_toSet.countable
  let c : tower_solution L W → ResidueField W := fun b => if b ∈ Z then (e b : ResidueField W) else 0
  have hy : ∀ V : lifted_valuation L W, ∃ y : V.residue_field_of_lift, V ∈ relevant_valuations_set W g → ∀ P : place_type_measure_minkowski_constructions (ResidueField W) V.residue_field_of_lift, P.1 (V.subgroup_map g) ≤ 1 →
      P.1 y ≤ 1 ∧ ((⟨V, P⟩ : tower_solution L W) ∈ Z ∪ ν.N → P.1 (y - algebraMap _ _ (c ⟨V, P⟩)) < 1) := by
    intro V
    by_cases hV : V ∈ relevant_valuations_set W g
    · obtain ⟨y, hy⟩ := dual_submodule_construction h (pred_trace V hV) ((Z ∪ ν.N).preimage (fun P => (⟨V, P⟩ : tower_solution L W))
        fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj e).2) fun P => c ⟨V, P⟩
      exact ⟨y, fun _ P hP => ⟨(hy P hP).1, fun hm => (hy P hP).2 (Finset.mem_preimage.2 hm)⟩⟩
    · exact ⟨0, fun hV' => absurd hV' hV⟩
  choose y hy using hy
  have h_19 : ∀ b ∈ ν.N, b.2.ev (y b.1) = 0 := by
    intro b h_b_le_n
    have h1 := (hy b.1 (ν.on b h_b_le_n) b.2 (hN b h_b_le_n).le).2 (Finset.mem_union_right _ h_b_le_n)
    have h2 : c b = 0 := ite_eq_right fun hm => ((morphism_evaluation_at_points b).1 hm).2.ne (hN b h_b_le_n)
    exact (b.2.valuation_residue_unique h1).trans h2
  obtain ⟨z, coeff_complex_height_bound, hzy⟩ := hon y (fun b hV hgb => (hy b.1 hV b.2 (((h_place_height_2 b).2 g).2.1.1 hgb).2).1)
    fun b h_b_le_n b' h_card_bound _ _ => by rw [h_19 b h_b_le_n, h_19 b' h_card_bound]
  refine ⟨z, coeff_complex_height_bound, Z.image c, ?_, fun s hs => ?_⟩
  · rw [← hZc]
    refine Finset.card_image_of_injOn fun b hb b' hb' hcc => he hb hb' ?_
    simp only [c, ite_eq_left (Finset.mem_coe.1 hb), ite_eq_left (Finset.mem_coe.1 hb')] at hcc
    exact_mod_cast hcc
  · obtain ⟨b, h_in_span_7, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨hV, hlt⟩ := (morphism_evaluation_at_points b).1 h_in_span_7
    obtain ⟨a, ha⟩ := residue_surjective (R := W) (c b)
    have hzV : z ∈ b.1.V := ((h_applied_11 z).1 coeff_complex_height_bound).2 _ hV
    have vars_subset_v : algebraMap K L a ∈ b.1.V := (b.1.above a).2 a.2
    refine ⟨b.ring, a, (h_place_height_2 b).1, ((h_place_height_2 b).2 g).2.2.2 ⟨hV.1, hlt⟩,
      ((h_place_height_2 b).2 _).2.2.2 ⟨sub_mem hzV vars_subset_v, ?_⟩, ha⟩
    rw [b.1.red_sub hzV vars_subset_v, b.1.extend_valuation_algebra_map, ha, hzy _ hV]
    exact (hy b.1 hV b.2 hlt.le).2 (Finset.mem_union_left _ h_in_span_7)

theorem integral_power_membership (h : has_property_valuation_ring_axioms_5) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) (hg : Transcendental K f⁻¹) {z : L} (hz : z ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f⁻¹) :
    ∃ n : ℕ, f ^ n * z ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f := by
  have hc := h.closure K L W hW f hf
  have hc' := h.closure K L W hW f⁻¹ hg
  have hc3 := hc.2.2.1
  have h_c_sq_bound := hc.2.2.2.1
  have h_applied_11 := hc.2.2.2.2.1
  obtain ⟨coordinate_satisfies_H, hz2⟩ := (hc'.2.2.2.2.1 z).1 hz
  replace coordinate_satisfies_H := (hc'.2.2.2.1 z).1 coordinate_satisfies_H
  clear hc hc'
  rcases eq_or_ne z 0 with rfl | z0
  · exact ⟨0, by simp⟩
  have pair_zero_eq_encode_decode_state : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨S, hS⟩ : ∃ S : Finset (place_type_measure_minkowski_constructions K L), ∀ P : place_type_measure_minkowski_constructions K L, P.1 f ≠ 1 → P ∈ S :=
    ⟨(polys_coeff_ne_one_finite pair_zero_eq_encode_decode_state).toFinset, fun P hP =>
      (Set.Finite.mem_toFinset _).2 (show P ∈ {P : place_type_measure_minkowski_constructions K L | P.1 f ≠ 1} from hP)⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.sup fun P => (-P.to_fin_conversion z).toNat := ⟨_, rfl⟩
  refine ⟨n, (h_applied_11 _).2 ⟨(h_c_sq_bound _).2 fun P hP => ?_, fun V hV =>
    mul_mem (pow_mem hV.1 _) (hz2 V (hc3 ▸ hV))⟩⟩
  by_cases hP1 : P.1 f = 1
  · rw [map_mul, map_pow, hP1, one_pow, one_mul]
    exact coordinate_satisfies_H P (by rw [map_inv₀, hP1, inv_one])
  · have h1 : 0 < P.to_fin_conversion f := (P.valuation_of_over_prime_positive pair_zero_eq_encode_decode_state).2 (lt_of_le_of_ne hP hP1)
    have h2 : (-P.to_fin_conversion z).toNat ≤ n := hn ▸ Finset.le_sup (f := fun P => (-P.to_fin_conversion z).toNat) (hS P hP1)
    rw [← P.valuation_le_one_implies_int_val_nonneg, P.height_one_valuation_mul (pow_ne_zero _ pair_zero_eq_encode_decode_state) z0, ← zpow_natCast, P.valuation_int_pow_scales]
    have h3 : ((-P.to_fin_conversion z).toNat : ℤ) ≤ n := by exact_mod_cast h2
    have h4 : -P.to_fin_conversion z ≤ ((-P.to_fin_conversion z).toNat : ℤ) := Int.self_le_toNat _
    nlinarith

end bounded_height_framework.filter_structure_shift_lift_convexity.discriminant_resultant_valuation_subring
