import Proofs.braid_monodromy_axioms

noncomputable section

open Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
open bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms

variable {k d : ℕ}

private lemma column_index_uniqueness {R : braid_monodromy_data d} {u : good_function_structure_probabilistic_independence_bounds k d} {L : ℕ} {a : ℕ → ℝ} {col col' : Fin d → ℕ}
    (ha : StrictMono a) (h : coordinate_interval_assignment R u L a col) (h' : coordinate_interval_assignment R u L a col') : col = col' := by
  have key : ∀ {c c' : Fin d → ℕ}, coordinate_interval_assignment R u L a c → coordinate_interval_assignment R u L a c' → ∀ i, ¬c i < c' i := by
    intro c c' hc hc' i hlt
    have h1 := (hc.2 i).2.2
    have h2 := (hc'.2 i).2.1
    have h3 := ha.monotone (Nat.succ_le_of_lt hlt)
    linarith
  funext i
  exact le_antisymm (not_lt.1 (key h' h i)) (not_lt.1 (key h h' i))

private lemma edge_cover_empty_set {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V} (hw : cocycle_action_axioms)
    (v : V) : ring_like_structure_on_relation ε ∅ v := by
  refine ⟨1, one_pos, ?_⟩
  rw [show involution_of_finset (∅ : Finset (Fin (d + 2))) = 1 by simp [involution_of_finset, product_eval], one_pow]
  exact (hw d V ε v).2.2.1

private lemma edge_cover_universal {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V}
    (hw : cocycle_action_axioms) (hε : is_transitive_swap_config ε) {v : V} (frame_derivative_formula : ring_like_structure_on_relation ε .univ v) (x : V) : ring_like_structure_on_relation ε .univ x := by
  obtain ⟨n, hn, h1⟩ := frame_derivative_formula
  obtain ⟨m, rfl⟩ := hε.2 v x
  have W := hw d V ε v
  refine ⟨n, hn, ?_⟩
  set c := involution_of_finset (Finset.univ : Finset (Fin (d + 2)))
  have h_offset_bound : transport_vertex ε v (c ^ n) = v := by
    rw [← (W.2.2.2.2 (c ^ n)).2.1, h1, W.2.1]
  have ha := ((W.2.2.2.2 (c ^ m)).1 (c ^ n)).2
  have hb := ((W.2.2.2.2 (c ^ n)).1 (c ^ m)).2
  rw [h1, h_offset_bound, one_mul] at hb
  rw [(Commute.pow_pow_self c m n).eq, hb] at ha
  exact mul_left_cancel (ha.symm.trans (mul_one _).symm)

private lemma edge_count_positive {V : Type} [DecidableEq V] [Fintype V] [Nonempty V] (ε : Fin d → Sym2 V)
    (S : Finset (Fin d)) : 0 < orbit_cardinality ε S := by
  have : Finite (Quot fun v w => transport_vertex ε v (involution_of_finset S) = w) := Finite.of_surjective _ Quot.mk_surjective
  have : Nonempty (Quot fun v w => transport_vertex ε v (involution_of_finset S) = w) := ⟨Quot.mk _ (Classical.arbitrary V)⟩
  exact Nat.card_pos

private lemma no_universal_edge_cover (valuation_subring_conditions_hold : valuation_subring_conditions) (Q : main_prop_structure k (d + 2)) (w : good_function_structure_probabilistic_independence_bounds k (d + 2)) (v : Fin k) :
    ¬ring_like_structure_on_relation (Q.ε w) .univ v := by
  intro frame_derivative_formula
  have h_edge_first := (Q.edges w).1
  have cubic_diophantine_bound_for_helper_fn := edge_cover_universal valuation_subring_conditions_hold.apply_swaps_along_list h_edge_first frame_derivative_formula
  have hf := (valuation_subring_conditions_hold.prop_chain_5 d (Fin k) (Q.ε w) .univ h_edge_first.1).2 cubic_diophantine_bound_for_helper_fn
  have : Nonempty (Fin k) := ⟨⟨0, Q.pos⟩⟩
  have hpos := edge_count_positive (Q.ε w) .univ
  have hk := Q.genus_2
  simp only [Finset.card_univ, Fintype.card_fin] at hf
  omega

theorem prop_h_implication_chain_root_continuation_monodromy_2 : prop_h_implication_chain_root_continuation_monodromy_3 := by
  intro valuation_subring_conditions_hold h_prop_e separated k d Q u L a β v hu h_k_g_snd hcusp
  let B : ℂ → ℕ → Prop := fun s t => ∃ (w : good_function_structure_probabilistic_independence_bounds k (d + 2)) (col : Fin (d + 2) → ℕ), w.1 = u s ∧
    coordinate_interval_assignment Q.R w L a col ∧ (∀ j, col j ≠ t → ∀ x, ring_like_structure_on_relation (Q.ε w) {i | col i = col j} x) ∧
    ({i | col i = t} : Finset (Fin (d + 2))).card + orbit_cardinality (Q.ε w) {i | col i = t} = d + 3 ∧
    ∀ x, ∀ g ∈ sub_2 {i | col i = t}, ∃ n : ℕ, transport_vertex (Q.ε w) x g = transport_vertex (Q.ε w) x (involution_of_finset {i | col i = t} ^ n)
  by_contra ht_result
  rw [Filter.not_eventually] at ht_result
  have h1 : ∃ᶠ s in 𝓝 (0 : ℂ), ∃ t < L, B s t := by
    refine ht_result.mono fun s hs => ?_
    push Not at hs
    obtain ⟨w, col, hw, hcol, hoff⟩ := hs
    rcases valuation_subring_conditions_hold.fix d (Fin k) (Q.ε w) col v (Q.edges w).1 hcol.1 (no_universal_edge_cover valuation_subring_conditions_hold Q w v) with
      ⟨n, t, h⟩ | ⟨i, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hcard, hsub⟩
    · exact absurd h (hoff n t)
    · exact ⟨col i, (hcol.2 i).1, w, col, hw, hcol, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hcard, hsub⟩
  have h2 : ∃ t < L, ∃ᶠ s in 𝓝 (0 : ℂ), B s t := by
    by_contra hno
    have cubic_diophantine_bound_for_helper_fn : ∀ t ∈ {t | t < L}, ∀ᶠ s in 𝓝 (0 : ℂ), ¬B s t :=
      fun t ht => Filter.not_frequently.1 fun hf => hno ⟨t, ht, hf⟩
    obtain ⟨s, ⟨t, ht, hB⟩, hs⟩ := (h1.and_eventually ((Set.finite_lt_nat L).eventually_all.2 cubic_diophantine_bound_for_helper_fn)).exists
    exact hs t ht hB
  obtain ⟨t, h_intro_45, delta_neighborhood⟩ := h2
  obtain ⟨hnorm, O, hO, norm_bound_7⟩ := h_prop_e k d Q (u 0) L a β h_k_g_snd
  obtain ⟨s, ⟨w, col, hw, hcol, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hcard, -⟩, h_remainder_11⟩ := (delta_neighborhood.and_eventually (hu hO)).exists
  obtain ⟨col', h_cone_matrix, second_deriv_bound_2⟩ := norm_bound_7 w (by rw [hw]; exact h_remainder_11)
  obtain rfl := column_index_uniqueness h_k_g_snd.1 hcol h_cone_matrix
  refine hcusp ⟨β t, orbit_cardinality (Q.ε w) {i | col i = t}, fun β' hβ' => ?_, (second_deriv_bound_2 t h_intro_45).2.1, ?_,
    fun b hb => separated k d Q u L a β t b hu h_k_g_snd h_intro_45 hb
      (delta_neighborhood.mono fun s ⟨w, col, hw, hcol, _, _, hsub⟩ => ⟨w, col, hw, hcol, hsub⟩)⟩
  · by_cases hβ : ∃ t' < L, β' = β t'
    · obtain ⟨t', ht', rfl⟩ := hβ
      have h_norm_sq_nonneg : t' ≠ t := fun h => hβ' (h ▸ rfl)
      refine ((second_deriv_bound_2 t' ht').2.2).2 fun x => ?_
      by_cases hj : ∃ j, col j = t'
      · obtain ⟨j, rfl⟩ := hj
        exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat j h_norm_sq_nonneg x
      · push Not at hj
        rw [show ({i | col i = t'} : Finset (Fin (d + 2))) = ∅ from
          Finset.filter_eq_empty_iff.2 fun j _ => hj j]
        exact edge_cover_empty_set valuation_subring_conditions_hold.apply_swaps_along_list x
    · push Not at hβ
      exact hnorm β' hβ
  · rw [← (second_deriv_bound_2 t h_intro_45).1]
    omega

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
