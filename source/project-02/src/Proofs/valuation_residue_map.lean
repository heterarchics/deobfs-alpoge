import Proofs.valuation_axiom_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_subring_integral_closure_2
open valuation_derivation_degree.V IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem divisor_neg_apply_eq_max {X : Type} (D : X →₀ ℤ) (P : X) : D⁻ P = max (-D P) 0 := by
  rw [negPart_def]; rfl

theorem mem_of_mem_adjoin {U : ValuationSubring L} {φ x : L} (hφ : φ ∈ ({f, f⁻¹} : Set L)) (h_has_good_limit_5 : φ ∈ U)
    (hx : x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ) : x ∈ center_subring W f U :=
  Subring.subset_closure ⟨φ, hφ, h_has_good_limit_5, 1, Subring.one_mem _, map_one _, by rwa [one_mul]⟩

theorem mem_adic_subring (φ : L) : φ ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ :=
  (integralClosure (gen W.toSubring {φ}) L).algebraMap_mem ⟨φ, mem_gen_of_mem_set rfl⟩

theorem algebra_map_mem_adjoin_phi (φ : L) {a : K} (ha : a ∈ W) : algebraMap K L a ∈ integral_closure_gen_valuation_ring_axioms W.toSubring φ :=
  (integralClosure (gen W.toSubring {φ}) L).algebraMap_mem ⟨algebraMap K L a, algebra_map_mem_gen ha⟩

theorem f_mem_of_f_in_U {U : ValuationSubring L} (hfU : f ∈ U) : f ∈ center_subring W f U :=
  mem_of_mem_adjoin (Set.mem_insert _ _) hfU (mem_adic_subring f)

theorem algebraMap_mem_2 (U : ValuationSubring L) {a : K} (ha : a ∈ W) : algebraMap K L a ∈ center_subring W f U := by
  rcases U.mem_or_inv_mem f with h | h
  · exact mem_of_mem_adjoin (Set.mem_insert _ _) h (algebra_map_mem_adjoin_phi f ha)
  · exact mem_of_mem_adjoin (Set.mem_insert_of_mem _ rfl) h (algebra_map_mem_adjoin_phi _ ha)

theorem valuation_pow_unit (V : lifted_valuation L W) {x : L} (hx : V.V.valuation x = 1) (n : ℤ) :
    V.subgroup_map (x ^ n) = V.subgroup_map x ^ n := by
  have hm : x ∈ V.V := (V.V.valuation_le_one_iff _).1 hx.le
  rcases n with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact V.red_pow_nat hm n
  · rw [zpow_negSucc, zpow_negSucc, V.red_inv_val_eq_one (by rw [map_pow, hx, one_pow]), V.red_pow_nat hm]

theorem residue_map_coe (b : tower_solution L W) {y : L} (hy : y ∈ b.1.V) {a : K} (ha : a ∈ W)
    (hlt : b.2.1 (b.1.subgroup_map (y - algebraMap K L a)) < 1) : b.2.ev (b.1.subgroup_map y) = residue W ⟨a, ha⟩ := by
  apply place_type_measure_minkowski_constructions.valuation_residue_unique
  rwa [b.1.red_sub hy ((b.1.above a).2 ha),
    show b.1.subgroup_map (algebraMap K L a) = _ from b.1.extend_valuation_algebra_map ⟨a, ha⟩] at hlt

variable [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L] (h : connected_property_structure)
  (hW : ∀ q : ℚ, (q : K) ∈ W) (hf : Transcendental K f)

include h hW hf in
theorem c_t_nonzero (c : tangent_data W f) {U : ValuationSubring L} (hU : weighted_homogeneous_support_condition W U) (hm : ¬ row_op_closed_property K U f) :
    c.t (center_subring W f U) ≠ 0 := by
  obtain ⟨b, hb, hbl⟩ := (h.efficient_chart_covering K L W hW f hf U hU hm).1
  intro e
  have := c.unit b hb
  rw [hbl, e, map_zero] at this
  exact zero_ne_one this

include h hW hf in
theorem division_in_ring (c : tangent_data W f) {x : L} (hx : x ∈ bounded_element_submodule c.D) (hV : ∀ V ∈ relevant_valuations_set W f, x ∈ V.V)
    {U : ValuationSubring L} (hU : weighted_homogeneous_support_condition W U) (hm : ¬ row_op_closed_property K U f) : x / c.t (center_subring W f U) ∈ center_subring W f U := by
  have ht := c_t_nonzero h hW hf c hU hm
  refine h.locality K L W hW f hf U hU hm _ (fun b hb hbl => ?_) (fun Q hQ => ?_)
  · have hu := c.unit b hb
    rw [hbl] at hu
    have hi : (c.t (center_subring W f U))⁻¹ ∈ b.1.V :=
      (b.1.V.valuation_le_one_iff _).1 (by rw [map_inv₀, hu, inv_one])
    rw [div_eq_mul_inv]
    exact mul_mem (hV _ hb) hi
  · have hg := c.lifted_polynomial Q
    rw [hQ] at hg
    by_cases x0 : x = 0
    · simp [x0]
    have hx' := (mem_bounded_iff_valuation_lower_bound x0).1 hx Q
    rw [← place_type_measure_minkowski_constructions.valuation_le_one_implies_int_val_nonneg, div_eq_mul_inv, place_type_measure_minkowski_constructions.height_one_valuation_mul _ x0 (inv_ne_zero ht), ← zpow_neg_one, place_type_measure_minkowski_constructions.valuation_int_pow_scales]
    linarith

include h hW hf in
theorem x_div_t_properties (c : tangent_data W f) {x : L} (hx : x ∈ bounded_element_submodule c.D) (hV : ∀ V ∈ relevant_valuations_set W f, x ∈ V.V)
    (b : tower_solution L W) (hb : b.1 ∈ relevant_valuations_set W f) :
    x / c.t (b.center_subring f) ∈ center_subring W f b.ring ∧ b.1.V.valuation (c.t (b.center_subring f)) = 1 ∧
      b.1.subgroup_map (x / c.t (b.center_subring f)) = b.1.subgroup_map x / b.1.subgroup_map (c.t (b.center_subring f)) := by
  have hB := (h.basic K L W hW).2.2.2.1 b
  exact ⟨division_in_ring h hW hf c hx hV hB.1 (hB.2 f).1, c.unit b hb, b.1.red_div (hV _ hb) (c.unit b hb)⟩

include h hW hf in
theorem c_construction (c : tangent_data W f) {x : L} (hx : x ∈ bounded_element_submodule c.D) (hV : ∀ V ∈ relevant_valuations_set W f, x ∈ V.V) :
    c.consistency fun V => V.subgroup_map x := by
  have := (h.basic K L W hW).1
  refine ⟨fun V hV' => ?_, fun b b' hb hb' hl => ?_⟩
  · have := ((h.basic K L W hW).2.2.1 V).1
    rw [mem_bounded_iff_valuation_bound]
    intro P
    obtain ⟨hy, hu, hr⟩ := x_div_t_properties h hW hf c hx hV ⟨V, P⟩ hV'
    have hB := (h.basic K L W hW).2.2.2.1 ⟨V, P⟩
    have hle := ((hB.2 _).2.1.1 ((h.valuation_subring_set K L W hW f hf _ hB.1).2.2.1 hy)).2
    rw [hr] at hle
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : c.E V P = -P.to_fin_conversion (V.subgroup_map (c.t (tower_solution.center_subring ⟨V, P⟩ f))) := c.closed ⟨V, P⟩ hV'
    have t0 : V.subgroup_map (c.t (tower_solution.center_subring ⟨V, P⟩ f)) ≠ 0 := V.valuation_eq_one_iff_unit_map_nonzero.2 hu
    rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, ← P.v_factors_through_W t0]
    calc P.1 (V.subgroup_map x)
        = P.1 (V.subgroup_map x / V.subgroup_map (c.t (tower_solution.center_subring ⟨V, P⟩ f))) * P.1 (V.subgroup_map (c.t (tower_solution.center_subring ⟨V, P⟩ f))) := by
          rw [← map_mul, div_mul_cancel₀ _ t0]
      _ ≤ _ := mul_le_of_le_one_left' hle
  · obtain ⟨hy, -, hr⟩ := x_div_t_properties h hW hf c hx hV b hb
    obtain ⟨-, -, hr'⟩ := x_div_t_properties h hW hf c hx hV b' hb'
    have hl' : center_subring W f b.ring = center_subring W f b'.ring := hl
    rw [← hr, ← hr', ← hl]
    have hB := (h.basic K L W hW).2.2.2.1 b
    have hB' := (h.basic K L W hW).2.2.2.1 b'
    have three_div_sqrt_t := h.valuation_subring_set K L W hW f hf b.ring hB.1
    obtain ⟨a, ha, hlt⟩ := three_div_sqrt_t.2.2.2.2.2.2.1 (hB.2 f).1 _ hy
    have hya : x / c.t (b.center_subring f) - algebraMap K L a ∈ center_subring W f b.ring :=
      Subring.sub_mem _ hy (algebraMap_mem_2 _ ha)
    have hlt' := ((three_div_sqrt_t.2.2.2.2.2.2.2.1 b'.ring hB'.1).1 hl' _ hya).2 hlt
    have hy' : x / c.t (b.center_subring f) ∈ b'.ring := ((three_div_sqrt_t.2.2.2.2.2.2.2.1 b'.ring hB'.1).1 hl' _ hy).1
    have e1 := (hB.2 _).2.2.1 hlt
    have e2 := (hB'.2 _).2.2.1 hlt'
    rw [residue_map_coe b ((hB.2 _).2.1.1 (three_div_sqrt_t.2.2.1 hy)).1 ha e1.2, residue_map_coe b' ((hB'.2 _).2.1.1 hy').1 ha e2.2]

include h hW hf in
theorem existence_special_c : ∃ c : tangent_data W f, (∀ O, c.t O = if f ∈ O then 1 else f) ∧ c.D = (monomial_weight K f)⁻ ∧
    ∀ V ∈ relevant_valuations_set W f, c.E V = (monomial_weight (ResidueField W) (V.subgroup_map f))⁻ := by
  have := (h.basic K L W hW).1
  have pair_zero_eq_encode_decode_state : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  refine ⟨⟨fun O => if f ∈ O then 1 else f, (monomial_weight K f)⁻, fun V => (monomial_weight (ResidueField W) (V.subgroup_map f))⁻,
    fun b hb => ?_, fun Q => ?_, fun b hb => ?_⟩, fun _ => rfl, rfl, fun _ _ => rfl⟩
  · have hb' : row_op_closed_property K b.1.V f := hb
    try dsimp only
    split_ifs
    · exact map_one _
    · exact le_antisymm ((b.1.V.valuation_le_one_iff _).2 hb'.1) (by simpa using hb'.2 0)
  · have hs := (h.basic K L W hW).2.2.2.2 Q
    try dsimp only
    rw [divisor_neg_apply_eq_max, valuation_of_element]
    split_ifs with hfl
    · have h1 := ((hs.2 f).2.1.1 ((h.valuation_subring_set K L W hW f hf _ hs.1).2.2.1 hfl)).1
      have h2 := (Q.valuation_le_one_implies_int_val_nonneg f).2 h1
      rw [show Q.to_fin_conversion (1 : L) = 0 by simp [place_type_measure_minkowski_constructions.to_fin_conversion]]
      omega
    · have : Q.to_fin_conversion f ≤ 0 := by
        by_contra hc
        replace hc := not_le.1 hc
        have hlt := (Q.valuation_of_over_prime_positive pair_zero_eq_encode_decode_state).1 hc
        exact hfl (f_mem_of_f_in_U ((hs.2 f).2.1.2 ⟨hlt.le, by rw [(Q.residue_map_eq_zero_iff hlt.le).2 hlt]; exact W.zero_mem⟩))
      omega
  · have hb' : row_op_closed_property K b.1.V f := hb
    have := ((h.basic K L W hW).2.2.1 b.1).1
    have hB := (h.basic K L W hW).2.2.2.1 b
    have three_div_sqrt_t := h.valuation_subring_set K L W hW f hf _ hB.1
    try dsimp only
    rw [divisor_neg_apply_eq_max, valuation_of_element]
    split_ifs with hfl
    · have h1 := ((hB.2 f).2.1.1 (three_div_sqrt_t.2.2.1 hfl)).2
      have h2 := (b.2.valuation_le_one_implies_int_val_nonneg _).2 h1
      rw [b.1.red_one_eq_one, show b.2.to_fin_conversion (1 : b.1.residue_field_of_lift) = 0 by simp [place_type_measure_minkowski_constructions.to_fin_conversion]]
      omega
    · have : b.2.to_fin_conversion (b.1.subgroup_map f) ≤ 0 := by
        by_contra hc
        replace hc := not_le.1 hc
        have hu : b.1.V.valuation f = 1 :=
          le_antisymm ((b.1.V.valuation_le_one_iff _).2 hb'.1) (by simpa using hb'.2 0)
        have hlt := (b.2.valuation_of_over_prime_positive (b.1.valuation_eq_one_iff_unit_map_nonzero.2 hu)).1 hc
        exact hfl (f_mem_of_f_in_U ((hB.2 f).2.1.2 ⟨hb'.1, hlt.le⟩))
      omega

include h hW hf in
theorem multiply_t_add_divisor (c c' : tangent_data W f) (n : ℤ) : ∃ c'' : tangent_data W f, (∀ O, c''.t O = c.t O * c'.t O ^ n) ∧
    c''.D = c.D + n • c'.D ∧ ∀ V, c''.E V = c.E V + n • c'.E V := by
  refine ⟨⟨fun O => c.t O * c'.t O ^ n, c.D + n • c'.D, fun V => c.E V + n • c'.E V, fun b hb => ?_,
    fun Q => ?_, fun b hb => ?_⟩, fun _ => rfl, rfl, fun _ => rfl⟩
  · simp only [map_mul, map_zpow₀, c.unit b hb, c'.unit b hb, one_zpow, one_mul]
  · have hs := (h.basic K L W hW).2.2.2.2 Q
    have t0 := c_t_nonzero h hW hf c hs.1 (hs.2 f).1
    have h_t_nonneg := c_t_nonzero h hW hf c' hs.1 (hs.2 f).1
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, c.lifted_polynomial Q, c'.lifted_polynomial Q]
    rw [place_type_measure_minkowski_constructions.height_one_valuation_mul _ t0 (zpow_ne_zero _ h_t_nonneg), place_type_measure_minkowski_constructions.valuation_int_pow_scales]
    ring
  · have hu := c.unit b hb
    have hu' := c'.unit b hb
    have m1 := (b.1.V.valuation_le_one_iff _).1 hu.le
    have double_poly_map : c'.t (b.center_subring f) ^ n ∈ b.1.V :=
      (b.1.V.valuation_le_one_iff _).1 (by rw [map_zpow₀, hu', one_zpow])
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, c.closed b hb, c'.closed b hb]
    rw [b.1.cast_zmod_mul m1 double_poly_map, valuation_pow_unit _ hu', place_type_measure_minkowski_constructions.height_one_valuation_mul _ (b.1.valuation_eq_one_iff_unit_map_nonzero.2 hu)
      (zpow_ne_zero _ (b.1.valuation_eq_one_iff_unit_map_nonzero.2 hu')), place_type_measure_minkowski_constructions.valuation_int_pow_scales]
    ring

end valuation_subring_integral_closure_2

theorem h_implies_valuation_ring_axioms (h : connected_property_structure) : divisor_class_properties := by
  unfold divisor_class_properties transcendental_element_quantifier valuation_subring_quantifier alg_closed_char_zero_extension_quantifier
  intro K L _ _ _ _ _ _ W hW f hf
  exact ⟨fun c => ⟨fun U hU hm => valuation_subring_integral_closure_2.c_t_nonzero h hW hf c hU hm, fun x hx hV =>
    ⟨fun U hU hm => valuation_subring_integral_closure_2.division_in_ring h hW hf c hx hV hU hm, valuation_subring_integral_closure_2.c_construction h hW hf c hx hV⟩⟩,
    valuation_subring_integral_closure_2.existence_special_c h hW hf, fun c c' n => valuation_subring_integral_closure_2.multiply_t_add_divisor h hW hf c c' n⟩

end bounded_height_framework.filter_structure_shift_lift_convexity
