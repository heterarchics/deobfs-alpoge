import Proofs.flat_valuation_adjoin

namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_adjoin_degree_bounds
open valuation_derivation_degree.V IsLocalRing IntermediateField Module
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {x : L} {T : Finset K}
  {a t e e' : K}

theorem valuation_image_in_adjoin (V : lifted_valuation L W) (h : row_op_closed_property K V.V (valuation_eventually_max x a e)) (m : valuation_eventually_max x t e' ∈ V.V) :
    V.subgroup_map (valuation_eventually_max x t e') ∈ (ResidueField W)⟮V.subgroup_map (valuation_eventually_max x a e)⟯ := by
  obtain ⟨g1, g2⟩ := val_ev_dominated_by_const V.above h m
  rw [constraint_edge_eval x a t (denominator_nonzero_from_valuation h) e', V.cast_zmod_add (mul_mem h.1 ((V.above _).2 g1)) ((V.above _).2 g2),
    V.cast_zmod_mul h.1 ((V.above _).2 g1), V.extend_valuation_algebra_map ⟨_, g1⟩, V.extend_valuation_algebra_map ⟨_, g2⟩]
  exact add_mem (mul_mem (mem_adjoin_simple_self _ _) (_root_.algebraMap_mem _ _)) (_root_.algebraMap_mem _ _)

theorem linearity_identity (x : L) (a t e : K) : valuation_eventually_max x t e = valuation_eventually_max x a e - algebraMap K L ((t - a) / e) := by
  simp only [valuation_eventually_max, map_div₀, map_sub]
  rw [← sub_div, sub_sub_sub_cancel_right]

theorem adjoin_equals_adjoin_x (he : e ≠ 0) : K⟮valuation_eventually_max x a e⟯ = K⟮x⟯ := by
  refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
  · exact div_mem (sub_mem (mem_adjoin_simple_self _ _) (_root_.algebraMap_mem _ _)) (_root_.algebraMap_mem _ _)
  · have : valuation_eventually_max x a e * algebraMap K L e + algebraMap K L a ∈ K⟮valuation_eventually_max x a e⟯ :=
      add_mem (mul_mem (mem_adjoin_simple_self _ _) (_root_.algebraMap_mem _ _)) (_root_.algebraMap_mem _ _)
    have n : valuation_eventually_max x a e * algebraMap K L e + algebraMap K L a = x := by
      rw [valuation_eventually_max, div_mul_cancel₀ _ ((map_ne_zero _).2 he), sub_add_cancel]
    rwa [n] at this

theorem tensor_val_log_bound (h : e / e' ∈ W) (he : e' ≠ 0) : W.valuation e ≤ W.valuation e' := by
  rwa [← W.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 he))] at h

variable [IsAlgClosed K] [transcendence_cone_data K L]

omit [transcendence_cone_data K L] in
theorem transcendental_preserved_by (hx : Transcendental K x) (he : e ≠ 0) : Transcendental K (valuation_eventually_max x a e) := algebraically_closed_transcendental fun c hc => by
  refine hx ?_
  have : x = algebraMap K L (c * e + a) := by
    rw [map_add, map_mul, hc, valuation_eventually_max, div_mul_cancel₀ _ ((map_ne_zero _).2 he), sub_add_cancel]
  exact this ▸ isAlgebraic_algebraMap _

variable [CharZero K] (h : has_join_property) (hq : ∀ q : ℚ, (q : K) ∈ W)
include h hq

theorem degree_bound_with_finset (V : lifted_valuation L W) (ha : a ∈ T) (hm : row_op_closed_property K V.V (valuation_eventually_max x a e)) (E : Finset K) (hE : E ⊆ T)
    (h1 : ∀ t ∈ E, (t - a) / e ∈ W) (h2 : ∀ t ∈ E, ∀ t' ∈ E, t ≠ t' → W.valuation e ≤ W.valuation (t - t'))
    (S : Finset (place_type_measure_minkowski_constructions (ResidueField W) V.residue_field_of_lift)) (hS : ∀ P, ¬ Flat x T (tower_solution.ring ⟨V, P⟩).toSubring → P ∈ S) :
    (finrank (ResidueField W)⟮V.subgroup_map (valuation_eventually_max x a e)⟯ V.residue_field_of_lift : ℤ) * (E.card - 1) ≤ 2 * V.g - 2 + S.card := by
  obtain ⟨choice_I2_lower_bound, i0, choice_alpha_exponential_bound, -⟩ := h.basic K L W hq
  have choice_lower_bound := (choice_alpha_exponential_bound V).1
  have tr := ((choice_alpha_exponential_bound V).2.2.1 _).1 hm
  obtain ⟨_, H⟩ := h.valuation_conductor_inequality _ _ _ tr
  let ρ : E → ResidueField W := fun t => residue W ⟨_, h1 t t.2⟩
  have inj : Function.Injective ρ := fun t t' c => by_contra fun n => by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, W.valuation_lt_one_iff] at c
    change W.valuation ((t - a) / e - (t' - a) / e) < 1 at c
    rw [← sub_div, sub_sub_sub_cancel_right, map_div₀,
      div_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (denominator_nonzero_from_valuation hm)))] at c
    exact c.not_ge (h2 t t.2 t' t'.2 fun z => n (Subtype.ext z))
  obtain ⟨A, hA⟩ := main_approximation_refined tr (Finset.univ.image ρ)
  have k := (H _ A hA).1
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_coe] at k
  have sub : A ⊆ S := fun P hP => hS P <| by
    rcases lt_or_ge 1 (P.1 (V.subgroup_map (valuation_eventually_max x a e))) with c | c
    · exact nonflat_from_valuation_and_coefficient h hq ⟨V, P⟩ ha (relation_holds_for_one hm) c.ne'
    · obtain ⟨t, -, ht⟩ := Finset.mem_image.1 (((hA P).1 hP).resolve_left c.not_gt)
      have m := (V.above _).2 (h1 t t.2)
      refine nonflat_from_valuation_and_coefficient h hq ⟨V, P⟩ (hE t.2) (e := e) ?_ (ne_of_lt ?_)
      · rw [linearity_identity x a]
        exact le_antisymm ((V.V.valuation_le_one_iff _).2 (sub_mem hm.1 m)) (hm.2 _)
      · change P.1 (V.subgroup_map _) < 1
        rw [linearity_identity x a, V.red_sub hm.1 m, V.extend_valuation_algebra_map ⟨_, h1 t t.2⟩]
        have := P.valuation_sub_algebra_map_lt_one c
        rwa [← ht] at this
  have := Finset.card_le_card sub
  unfold lifted_valuation.g
  omega

theorem slice_pair (V : lifted_valuation L W) (a : K → K) (D : Finset K) (hD : ∀ c ∈ D, c ∈ T ∧ a c ∈ T)
    (hm : ∀ c ∈ D, row_op_closed_property K V.V (valuation_eventually_max x (a c) (c - a c))) (h1 : ∀ c ∈ D, ∀ c' ∈ D, c ≠ c' →
      W.valuation (c - a c) ≤ W.valuation (c - c') ∨ W.valuation (c' - a c') ≤ W.valuation (c' - c))
    {c₀ : K} (h0 : c₀ ∈ D) (h2 : a c₀ ∉ D) (h3 : ∀ c ∈ D, W.valuation (c - a c) ≤ W.valuation (c - a c₀))
    (S : Finset (place_type_measure_minkowski_constructions (ResidueField W) V.residue_field_of_lift)) (hS : ∀ P, ¬ Flat x T (tower_solution.ring ⟨V, P⟩).toSubring → P ∈ S) :
    ∑ c ∈ D, (finrank (ResidueField W)⟮V.subgroup_map (valuation_eventually_max x (a c) (c - a c))⟯ V.residue_field_of_lift : ℤ) ≤ 2 * V.g - 2 + S.card := by
  have r : ∀ c ∈ D, W.valuation (c₀ - a c₀) ≤ W.valuation (c - a c) := fun c hc =>
    tensor_val_log_bound (val_ev_dominated_by_const V.above (hm c₀ h0) (hm c hc).1).1 (denominator_nonzero_from_valuation (hm c hc))
  have k := degree_bound_with_finset h hq V (hD c₀ h0).2 (hm c₀ h0) (insert (a c₀) D)
    (Finset.insert_subset (hD c₀ h0).2 fun c hc => (hD c hc).1) (fun t ht => ?_) (fun t ht t' ht' n => ?_) S hS
  · rw [Finset.card_insert_of_notMem h2, Nat.cast_add_one, add_sub_cancel_right, mul_comm, ← nsmul_eq_mul,
      ← Finset.sum_const] at k
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun c hc => ?_)) k
    rw [le_antisymm (adjoin_simple_le_iff.2 (valuation_image_in_adjoin V (hm c₀ h0) (hm c hc).1))
      (adjoin_simple_le_iff.2 (valuation_image_in_adjoin V (hm c hc) (hm c₀ h0).1))]
  · rcases Finset.mem_insert.1 ht with rfl | ht
    · simp
    · obtain ⟨g1, g2⟩ := val_ev_dominated_by_const V.above (hm t ht) (hm c₀ h0).1
      simpa only [← add_div, sub_add_sub_cancel] using add_mem g1 g2
  · rcases Finset.mem_insert.1 ht with rfl | ht <;> rcases Finset.mem_insert.1 ht' with rfl | ht'
    · exact (n rfl).elim
    · rw [W.valuation.map_sub_swap _ t']; exact (r _ ht').trans (h3 _ ht')
    · exact (r _ ht).trans (h3 _ ht)
    · rcases h1 t ht t' ht' n with c | c
      · exact (r _ ht).trans c
      · rw [W.valuation.map_sub_swap _ t']; exact (r _ ht').trans c

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_adjoin_degree_bounds
