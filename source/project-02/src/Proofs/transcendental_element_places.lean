import Proofs.valuation_axiom_hierarchy

namespace bounded_height_framework.filter_structure_shift_lift_convexity.polynomial_avoidance_place_separation
open valuation_derivation_degree.V IsLocalRing

theorem approximation_nonvanishing_valuation (h : combinatorial_structure_probabilistic_independence_bounds_2) {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [transcendence_cone_data k F]
    {A : Set (place_type_measure_minkowski_constructions k F)} (hA : A.Finite) (M : ℤ) : ∃ (P : place_type_measure_minkowski_constructions k F) (n : ℤ) (y : F), P ∉ A ∧ M ≤ n ∧ 0 < n ∧
      y ∈ bounded_element_submodule (n • scaled_y0 P) ∧ P.1 y = WithZero.exp n ∧ ∀ R ∈ A, R.1 y < 1 := by
  classical
  lift A to Finset (place_type_measure_minkowski_constructions k F) using hA
  obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset A
  obtain ⟨n, h1, h2⟩ : ∃ n : ℤ, M ≤ n ∧ 2 * (genus_2 k F : ℤ) + A.card + 1 ≤ n :=
    ⟨max _ _, le_max_left _ _, le_max_right _ _⟩
  set D : valuation_finsupp_type k F := n • scaled_y0 P - ∑ Q ∈ A, scaled_y0 Q with hD
  have d : D.degree = n - A.card := by simp [hD]
  have d' : (D - scaled_y0 P).degree = n - A.card - 1 := by simp [d]
  have e := (h k F).1 D (by omega)
  have e' := (h k F).1 (D - scaled_y0 P) (by omega)
  obtain ⟨y, hy, ny⟩ : ∃ y ∈ bounded_element_submodule D, y ∉ bounded_element_submodule (D - scaled_y0 P) := by
    by_contra! c
    have : bounded_dimension D ≤ bounded_dimension (D - scaled_y0 P) := Submodule.finrank_mono c
    omega
  refine ⟨P, n, y, hP, h1, by omega, frame_rank_monotone (sub_le_self _ (Finset.sum_nonneg fun _ _ => by simp)) hy, ?_,
    fun R hR => (mem_bounded_iff_valuation_bound.1 hy R).trans_lt ?_⟩
  · rw [valuation_equals_exp_of_membership_split hy ny]; simp [hD, Finsupp.single_apply, hP]
  · have ne : P ≠ R := fun c => hP (c ▸ hR)
    have : D R = -1 := by simp [hD, Finsupp.single_apply, ne, Finset.mem_coe.1 hR]
    rw [this, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L]
  {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L}

open Classical in
theorem exists_cokernel_element_with_prescribed_divisors (h : has_property_valuation_ring_axioms_2) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : counting_bound_axioms W f Q)
    (P : ∀ V : lifted_valuation L W, place_type_measure_minkowski_constructions (ResidueField W) V.residue_field_of_lift) (n : lifted_valuation L W → ℤ) (hn : ∀ V, 0 ≤ n V)
    (hP : ∀ V, (⟨V, P V⟩ : tower_solution L W) ∉ ν.N) (s : Finset (lifted_valuation L W)) (hs : ∀ V ∈ s, V ∈ relevant_valuations_set W f) :
    ∃ c : tangent_data W f, 0 ≤ c.D ∧ ∀ V, c.E V = if V ∈ s then n V • scaled_y0 (P V) else 0 := by
  obtain ⟨-, ⟨c₀, -⟩, add⟩ := h.sections K L W hW f ν.tr
  obtain ⟨-, -, -, hb, -⟩ := h.basic K L W hW
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨c, -, e, e'⟩ := add c₀ c₀ (-1)
    exact ⟨c, by simp [e], fun V => by simp [e']⟩
  | insert V s h_product_ne_bot ih =>
    obtain ⟨c, d, e⟩ := ih fun V' a => hs V' (Finset.mem_insert_of_mem a)
    obtain ⟨R, hR⟩ := (h.efficient_chart_covering K L W hW f ν.tr _ (hb ⟨V, P V⟩).1 ((hb ⟨V, P V⟩).2 f).1).2.1
    obtain ⟨⟨c', d', e₁, e₂⟩, -⟩ :=
      (h.surjective_cover K L W hW f m Q ν).2 ⟨V, P V⟩ (hs V (Finset.mem_insert_self _ _)) (hP V) R hR
    obtain ⟨c'', -, d'', e''⟩ := add c c' (n V)
    refine ⟨c'', ?_, fun V' => ?_⟩
    · rw [d'', d']; exact add_nonneg d (smul_nonneg (hn V) (by simp))
    · rw [e'', e]
      by_cases a : V' = V
      · subst a
        rw [ite_eq_right h_product_ne_bot, ite_eq_left (Finset.mem_insert_self _ _), zero_add]; exact congrArg _ e₁
      · simp [e₂ V' a, a]

theorem local_ring_lift (h : has_property_valuation_ring_axioms_2) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : counting_bound_axioms W f Q) {V₀ : lifted_valuation L W}
    (h₀ : V₀ ∈ relevant_valuations_set W f) (g₀ : V₀.g = 0)
    (self : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, b.1 = V₀ → b'.1 = V₀ → b.center_subring f = b'.center_subring f → b = b') :
    ∃ x, ¬ row_op_closed_property K V₀.V x ∧ (∀ V ∈ relevant_valuations_set W f, V ≠ V₀ → row_op_closed_property K V.V x) ∧
      ∀ U, weighted_homogeneous_support_condition W U → x ∈ center_subring W f U ∨ x⁻¹ ∈ center_subring W f U := by
  classical
  obtain ⟨_, _, hV, hb, -⟩ := h.basic K L W hW
  have fn : ∀ V : lifted_valuation L W, transcendence_cone_data (ResidueField W) V.residue_field_of_lift := fun V => (hV V).1
  have fin := (h.closure K L W hW f ν.tr).1.subset (Set.sdiff_subset (t := {V₀}))
  have spec_inclusion_localization : ∀ V : lifted_valuation L W, {p : place_type_measure_minkowski_constructions (ResidueField W) V.residue_field_of_lift | (⟨V, p⟩ : tower_solution L W) ∈ ν.N}.Finite := fun V =>
    Set.Finite.preimage (f := fun p : place_type_measure_minkowski_constructions (ResidueField W) V.residue_field_of_lift => (⟨V, p⟩ : tower_solution L W)) (s := ↑ν.N)
      (fun p _ q _ e => by cases e; rfl) ν.N.finite_toSet
  choose P n y hP h1 h2 hy ex z using fun V : lifted_valuation L W =>
    approximation_nonvanishing_valuation h.construct_jacket_instance (k := ResidueField W) (F := V.residue_field_of_lift) (spec_inclusion_localization V) (2 * V.g - 1 + ν.count_in_N V)
  obtain ⟨c, d, e⟩ :=
    exists_cokernel_element_with_prescribed_divisors h hW ν P n (fun V => (h2 V).le) hP fin.toFinset fun V a => (fin.mem_toFinset.1 a).1
  have e₀ : c.E V₀ = 0 := by simp [e]
  have e₁ : ∀ V ∈ relevant_valuations_set W f, V ≠ V₀ → c.E V = n V • scaled_y0 (P V) := fun V a b => by simp [e, a, b]
  have total_variation_distance : ∀ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f → b.2.1 (b.1.subgroup_map (c.t (b.center_subring f))) = WithZero.exp (c.E b.1 b.2) :=
    fun b a => by rw [c.closed b a]; exact b.2.v_factors_through_W (b.1.valuation_eq_one_iff_unit_map_nonzero.2 (c.unit b a))
  have e₂ : ∀ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f → b.1 = V₀ ∨ b.2 ≠ P b.1 → c.E b.1 b.2 = 0 := fun ⟨V, p⟩ a o => by
    by_cases a' : V = V₀
    · subst a'; simp [e₀]
    · simp [e₁ V a a', (o.resolve_left a').symm]
  have node : ∀ b ∈ ν.N, b.2.ev ((if b.1 = V₀ then 0 else y b.1) / b.1.subgroup_map (c.t (b.center_subring f))) = 0 := fun b a => by
    refine b.2.valuation_residue_unique ?_
    rw [map_zero, sub_zero, map_div₀, total_variation_distance b (ν.on b a), e₂ b (ν.on b a) (.inr fun q => hP b.1 (q ▸ a)),
      WithZero.exp_zero, div_one]
    split_ifs
    · simp
    · exact z b.1 b.2 a
  obtain ⟨x, scaled_witt_vector_evaluation, hx⟩ := h.lift K L W hW f m Q ν c {V₀} (by simp [g₀, e₀]) self
    (fun V a b => by simpa [e₁ V a b] using h1 V) (fun V => if V = V₀ then 0 else y V) ⟨fun V a => by
      beta_reduce
      split_ifs with b
      · exact zero_mem _
      · exact e₁ V a b ▸ hy V, fun b b' a a' l => by
      by_cases q : b = b'
      · subst q; rfl
      · have two := (h.exact K L W hW f m Q ν).2.1
        exact (node b (two b b' a a' l q).1).trans (node b' (two b' b a' a l.symm (Ne.symm q)).1).symm⟩
  refine ⟨x, fun a => ?_, fun V a b => ((hV V).2.2.1 x).2 ?_, fun U hU => ?_⟩
  · have := ((hV V₀).2.2.1 x).1 a
    rw [(hx V₀ h₀).2, ite_eq_left rfl] at this
    exact this isAlgebraic_zero
  · rw [(hx V a).2, ite_eq_right b]
    refine transcendental_from_valuation_condition_valuation_derivation_degree (P V) (fun q => by simpa [q] using (ex V).symm) ?_
    rw [ex, ← WithZero.exp_zero, Ne, WithZero.exp_inj]; exact (h2 V).ne'
  by_cases mv : row_op_closed_property K U f
  · rw [(h.valuation_subring_set K L W hW f ν.tr U hU).2.2.2.2.2.1 mv]; exact U.mem_or_inv_mem x
  obtain ⟨b, reduction_maps_element_into_image, l⟩ := (h.efficient_chart_covering K L W hW f ν.tr U hU mv).1
  rw [← l]
  obtain ⟨t0, sec⟩ := (h.sections K L W hW f ν.tr).1 c
  obtain ⟨-, -, le, inv, -⟩ := h.valuation_subring_set K L W hW f ν.tr _ (hb b).1
  have t0 : c.t (b.center_subring f) ≠ 0 := t0 _ (hb b).1 ((hb b).2 f).1
  have a₁ : x / c.t (b.center_subring f) ∈ b.center_subring f := (sec x scaled_witt_vector_evaluation fun V a => (hx V a).1).1 _ (hb b).1 ((hb b).2 f).1
  have a₂ : 1 / c.t (b.center_subring f) ∈ b.center_subring f := (sec 1 (frame_rank_monotone d (mem_bounded_iff_valuation_bound.2 fun _ => by simp)) fun V _ => one_mem _).1 _
    (hb b).1 ((hb b).2 f).1
  have unit : ∀ w ∈ b.1.V, w / c.t (b.center_subring f) ∈ b.center_subring f → b.2.1 (b.1.subgroup_map w) = WithZero.exp (c.E b.1 b.2) →
      (w / c.t (b.center_subring f))⁻¹ ∈ b.center_subring f := fun w a a' q => by
    refine inv _ a' (((b.ring.valuation_le_one_iff _).2 (le a')).antisymm (not_lt.1 fun s => ?_))
    have := (((hb b).2 _).2.2.1 s).2
    rw [b.1.red_div a (c.unit b reduction_maps_element_into_image), map_div₀, q, total_variation_distance b reduction_maps_element_into_image, div_self (by simp)] at this
    exact lt_irrefl _ this
  by_cases o : b.1 = V₀ ∨ b.2 ≠ P b.1
  · have := mul_mem a₁ (unit 1 (one_mem _) a₂ (by rw [e₂ b reduction_maps_element_into_image o, b.1.red_one_eq_one]; simp))
    exact .inl (by simpa [t0] using this)
  · push Not at o
    have := mul_mem a₂ (unit x (hx _ reduction_maps_element_into_image).1 a₁ (by rw [(hx _ reduction_maps_element_into_image).2, ite_eq_right o.1, e₁ _ reduction_maps_element_into_image o.1, o.2, ex]; simp))
    exact .inr (by simpa [t0, div_eq_mul_inv] using this)

theorem separating_map_with_independent_set (h : has_property_valuation_ring_axioms_2) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : counting_bound_axioms W f Q) {V₀ V₁ : lifted_valuation L W}
    (h₀ : V₀ ∈ relevant_valuations_set W f) (h₁ : V₁ ∈ relevant_valuations_set W f) (ne : V₁ ≠ V₀) (g₀ : V₀.g = 0)
    (self : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, b.1 = V₀ → b'.1 = V₀ → b.center_subring f = b'.center_subring f → b = b') :
    ∃ x, Transcendental K x ∧ relevant_valuations_set W x = relevant_valuations_set W f \ {V₀} ∧
      (∀ b b' : tower_solution L W, b.center_subring f = b'.center_subring f → b.center_subring x = b'.center_subring x) ∧
      (∀ j, (ν.log_val_sum_bound j).center_subring x = center_subring W x (core_K_indexed W (Q j))) ∧
      ∀ b b' : tower_solution L W, b.1 = V₀ → b'.1 = V₀ → b.center_subring x = b'.center_subring x := by
  obtain ⟨x, n₀, mv, reg⟩ := local_ring_lift h hW ν h₀ g₀ self
  obtain ⟨_, _, hV, hb, hQ⟩ := h.basic K L W hW
  have tr : Transcendental K x := ((hV V₁).2.2.2 x (mv V₁ h₁ ne)).1
  have keep := fun U hU => ((h.valuation_subring_set K L W hW f ν.tr U hU).2.2.2.2.2.2.2.2 x tr (reg U hU)).2
  have one : ∀ b : tower_solution L W, b.1 = V₀ → center_subring W x V₀.V = b.center_subring x := fun ⟨V, p⟩ a => by
    obtain rfl : V = V₀ := a
    obtain ⟨-, -, le, -, -, -, val, eq, -⟩ := h.valuation_subring_set K L W hW x tr V.V V.above
    refine (eq _ (hb ⟨V, p⟩).1).2 fun z hz => ⟨((hb ⟨V, p⟩).2 z).2.1.2 ⟨le hz, ?_⟩,
      fun s => ((hb ⟨V, p⟩).2 z).2.2.2 ⟨le hz, ?_⟩⟩
    · obtain ⟨a, ha, s⟩ := val n₀ z hz
      have a' := (V.above a).2 ha
      have := (V.residue_hahn_series_zero_iff (sub_mem (le hz) a')).2 s
      rw [V.red_sub (le hz) a', sub_eq_zero, V.extend_valuation_algebra_map ⟨a, ha⟩] at this
      change p.1 (V.subgroup_map z) ≤ 1
      rw [this]; exact valuation_unit_bound_valuation_derivation_degree p _
    · change p.1 (V.subgroup_map z) < 1
      rw [(V.residue_hahn_series_zero_iff (le hz)).2 s]; simp
  refine ⟨x, tr, Set.ext fun V => ⟨fun a => ⟨by_contra fun c => ?_, fun e => n₀ (e ▸ a)⟩, fun a => mv V a.1 a.2⟩,
    fun b b' => keep _ (hb b).1 _ (hb b').1, fun j => keep _ (hb _).1 _ (hQ _).1 (ν.centre j),
    fun b b' a a' => (one b a).symm.trans (one b' a')⟩
  have val := (h.valuation_subring_set K L W hW f ν.tr V.V V.above).2.2.2.2.2.2.1 c
  rcases reg V.V V.above with r | r
  · obtain ⟨_, -, s⟩ := val _ r
    exact s.not_ge (a.2 _)
  · obtain ⟨_, -, s⟩ := val _ r
    rw [← (h.closure K L W hW x tr).2.2.1] at a
    exact s.not_ge (a.2 _)

end bounded_height_framework.filter_structure_shift_lift_convexity.polynomial_avoidance_place_separation
