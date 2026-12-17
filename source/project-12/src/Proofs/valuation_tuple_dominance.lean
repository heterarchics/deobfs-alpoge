import Proofs.valuation_geometric_conditions_3

noncomputable section
namespace bounded_height_framework.valuation_geometric_conditions
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {u θ η : Fin 4 → F}
  {B : Set F} {T : (F → F) → (F → F) → Set F} {C : search_tree_structure D B T} {m : Fin 4} {w v : Valuation F Γ}
def valid_encoding_structure_conditional_midpoint_protocol (u : Fin 4 → F) (m : Fin 4) (w : Valuation F Γ) : Prop := ∀ i, i ≠ m → w (u i) = norm_sup w u
def cost_structure (u : Fin 4 → F) (m : Fin 4) (w : Valuation F Γ) : Prop := w (u m) < norm_sup w u
def all_valuations_equal (u : Fin 4 → F) (w : Valuation F Γ) : Prop := ∀ i, w (u i) = norm_sup w u
theorem max_valuation_upper_bound (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) : w (u i) ≤ norm_sup w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
theorem equal_or_strict_dom (w : Valuation F Γ) (u : Fin 4 → F) : all_valuations_equal u w ∨ ∃ m, cost_structure u m w :=
  (Classical.em _).symm.imp (fun h i => le_antisymm (max_valuation_upper_bound w u i) (le_of_not_gt fun z => h ⟨i, z⟩)) id
theorem all_valuations_equal.all_equal_implies_nondegenerate (h : all_valuations_equal u w) (m : Fin 4) : valid_encoding_structure_conditional_midpoint_protocol u m w := fun i _ => h i
theorem valuation_pos_nonzero (w : Valuation F Γ) {x : F} (h : x ≠ 0) : 0 < w x := zero_lt_iff.2 (w.ne_zero_iff.2 h)
theorem cyclic_shift_nonzero_neq_zero {i : Fin 4} (h : i ≠ 0) : permute_fin4 m id i ≠ m := fun z => perm_is_injective m i 0 h (z.trans (perm_sends_zero_to_m m).symm)
theorem valid_encoding_structure_conditional_midpoint_protocol.neg_u_ratio (h : valid_encoding_structure_conditional_midpoint_protocol u m w) (i : Fin 4) : w (neg_u_ratio (permute_fin4 m u) i) = w (u (permute_fin4 m id i)) / norm_sup w u := by
  rw [valuation_geometric_conditions.neg_u_ratio, map_div₀, Valuation.map_neg, perm_commutes_with_indexing u m i, perm_commutes_with_indexing u m 3, h _ (cyclic_shift_nonzero_neq_zero (i := 3) (by decide))]
theorem max_valuation_pos_nonvanishing (hu : ∀ i, u i ≠ 0) (w : Valuation F Γ) : 0 < norm_sup w u := (valuation_pos_nonzero w (hu 0)).trans_le (max_valuation_upper_bound w u 0)
theorem valid_encoding_structure_conditional_midpoint_protocol.quartic_mixed_bound (h : valid_encoding_structure_conditional_midpoint_protocol u m w) (hu : ∀ i, u i ≠ 0) {i : Fin 4} (hi : i ≠ 0) : w (valuation_geometric_conditions.neg_u_ratio (permute_fin4 m u) i) = 1 := by
  rw [h.neg_u_ratio, h _ (cyclic_shift_nonzero_neq_zero hi), div_self (max_valuation_pos_nonvanishing hu w).ne']
theorem valid_encoding_structure_conditional_midpoint_protocol.permuted_u_nonzero (h : valid_encoding_structure_conditional_midpoint_protocol u m w) (hu : ∀ i, u i ≠ 0) :
    w (valuation_geometric_conditions.neg_u_ratio (permute_fin4 m u) 0) ≤ 1 ∧ (w (valuation_geometric_conditions.neg_u_ratio (permute_fin4 m u) 0) < 1 ↔ cost_structure u m w) := by
  rw [h.neg_u_ratio, perm_sends_zero_to_m, div_le_one₀ (max_valuation_pos_nonvanishing hu w), div_lt_one₀ (max_valuation_pos_nonvanishing hu w)]
  exact ⟨max_valuation_upper_bound _ _ _, Iff.rfl⟩
theorem all_valuations_equal.permuted_u_nonzero (h : all_valuations_equal u w) (hu : ∀ i, u i ≠ 0) (m : Fin 4) : w (neg_u_ratio (permute_fin4 m u) 0) = 1 :=
  le_antisymm ((h.all_equal_implies_nondegenerate m).permuted_u_nonzero hu).1 (le_of_not_gt fun z => (((h.all_equal_implies_nondegenerate m).permuted_u_nonzero hu).2.1 z).ne (h m))
theorem bilinear_form_shift_invariance (m i j : Fin 4) : difference_minus_theta_gap E (permute_fin4 m u) (permute_fin4 m θ) i j = difference_minus_theta_gap E u θ (permute_fin4 m id i) (permute_fin4 m id j) := by
  rw [difference_minus_theta_gap, difference_minus_theta_gap, difference_of_coordinate_projections, difference_of_coordinate_projections, perm_commutes_with_indexing u m i, perm_commutes_with_indexing u m j, perm_commutes_with_indexing θ m i, perm_commutes_with_indexing θ m j]
theorem max_valuation_transfer_to_canonical (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {i : Fin 4} (h : S.w d (u i) = norm_sup (S.w d) u) : S.base_valuation (u i) = norm_sup S.base_valuation u :=
  valuation_min_char_fin4.2 fun j => complex_structure_derivation_valuation_complex.valuation_min_monotone S d (valuation_min_char_fin4.1 h j)
theorem valid_encoding_structure_conditional_midpoint_protocol.up {S : complex_structure_derivation_valuation_complex 2 K F D} {d : S.Dir} (h : valid_encoding_structure_conditional_midpoint_protocol u m (S.w d)) : valid_encoding_structure_conditional_midpoint_protocol u m S.base_valuation := fun i hi => max_valuation_transfer_to_canonical S d (h i hi)
theorem cost_structure.make_residue_ball_data {S : complex_structure_derivation_valuation_complex 2 K F D} (h : cost_structure u m S.base_valuation) (d : S.Dir) : cost_structure u m (S.w d) :=
  (max_valuation_upper_bound _ _ _).lt_of_ne fun z => h.ne (max_valuation_transfer_to_canonical S d z)
theorem canonical_valuation_bound (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g : F} {Y : Γ} (hY : valuation_int_part Y = 0) (h : ∀ d, S.w d g < Y) : S.base_valuation g < Y :=
  (weight_le_of_val_zero_le S d hY (h d).le).lt_of_ne fun z => by
    have n : g ≠ 0 := fun c => by simpa [c, ← z] using h d
    refine (h d).ne ((swap_sum_components S d (val_weight_zero_of_nonneg S d fun c => ?_)).trans z)
    have := (h c).le
    rw [← z, lex_order_le_iff_lex_order_valuation_injectivity (by simpa) (by simpa), S.size, S.valuation_int_zero] at this
    exact (this.resolve_left (lt_irrefl _)).2
theorem T_r_determine_point {f : F} {Y : Γ} (h : Y < w f) : w (f - f) < w f := by rw [sub_self, map_zero]; exact zero_le'.trans_lt h
theorem min_index_valuation_eq (hu : ∀ i, u i ≠ 0) (h : ∀ i j, w (u i / u j) ≤ 1 → v (u i / u j) ≤ 1) {j : Fin 4}
    (hj : w (u j) = norm_sup w u) : v (u j) = norm_sup v u := valuation_min_char_fin4.2 fun i => by
  have := h i j (by rw [map_div₀, div_le_one₀ (valuation_pos_nonzero w (hu j))]; exact valuation_min_char_fin4.1 hj i)
  rwa [map_div₀, div_le_one₀ (valuation_pos_nonzero v (hu j))] at this

variable (C u) in
structure key_hypotheses_bundle : Prop where
  ne : ∀ i, u i ≠ 0
  alg_closed_sqrt : ∀ e i j, u i / u j ∈ bounded_degree_condition_witness_weighted_valuation C e
  implies_E : ∀ e m, cost_structure u m (W C e) → valid_encoding_structure_conditional_midpoint_protocol u m (W C e)
  mv : ∃ e : residue_ball_data C, row_op_closed_property u (C.S e.1)
namespace key_hypotheses_bundle
variable (h : key_hypotheses_bundle u C)
include h
theorem star_nonempty_dirs (x : C.V) : Nonempty (C.S x).Dir :=
  have ⟨e, _⟩ := h.mv
  C.lift_to_QD (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨e.2⟩ x
theorem constant_color_count {x : C.V} (a : row_op_closed_property u (C.S x)) : all_valuations_equal u (C.S x).base_valuation := (equal_or_strict_dom _ _).resolve_right fun ⟨m, b⟩ =>
  not_special_when_uniform h.ne _ (fun d => h.implies_E ⟨x, d⟩ m (b.make_residue_ball_data d) _ (cyclic_shift_nonzero_neq_zero (i := 1) (by decide))) a
theorem top {e e' : residue_ball_data C} (he : C.Edge e e') {i : Fin 4} (a : W C e (u i) = norm_sup (W C e) u) :
    W C e' (u i) = norm_sup (W C e') u := valuation_min_char_fin4.2 fun j => (edge_valuation_ratio_equivalence C he (h.ne i) (h.alg_closed_sqrt e j i)).1 (valuation_min_char_fin4.1 a j)
theorem no_distinguished_dir_valuation {x : C.V} (nb : ¬ row_op_closed_property u (C.S x)) {d : (C.S x).Dir} (a : cost_structure u m ((C.S x).w d)) : cost_structure u m (C.S x).base_valuation :=
  (max_valuation_upper_bound _ _ _).lt_of_ne fun z => a.ne (valuation_min_preserved_across_directions h.ne _ nb z d)
theorem valuation_transfer_to_edges (m : Fin 4) : edge_property_structure C (fun x => row_op_closed_property u (C.S x)) fun e => cost_structure u m (W C e) :=
  ⟨fun _ _ he a => (max_valuation_upper_bound _ _ _).lt_of_ne fun z => a.ne (h.top (C.symm _ _ he) z),
    fun _ nb _ d' a => (h.no_distinguished_dir_valuation nb a).make_residue_ball_data d', h.mv⟩
theorem distinguished_transfer_to_edges : edge_property_structure C (fun x => row_op_closed_property u (C.S x)) fun e => all_valuations_equal u (W C e) :=
  ⟨fun _ _ he a i => h.top he (a i), fun _ nb d d' a i => valuation_min_preserved_across_directions h.ne _ nb (max_valuation_transfer_to_canonical _ d (a i)) d', h.mv⟩
theorem valuation_index_unique {e : residue_ball_data C} {m' : Fin 4} (a : cost_structure u m (W C e)) (b : cost_structure u m' (W C e)) : m' = m :=
  by_contra fun z => b.ne (h.implies_E e m a m' z)
omit h in
theorem implies_disjunction {x : C.V} (a : valid_encoding_structure_conditional_midpoint_protocol u m (C.S x).base_valuation) : all_valuations_equal u (C.S x).base_valuation ∨ cost_structure u m (C.S x).base_valuation :=
  (equal_or_strict_dom _ _).imp_right fun ⟨k, b⟩ => (by_contra fun z => b.ne (a k z) : k = m) ▸ b
theorem meet_step_sub (f : Fin 4 → F) (g : F) {Y : Γ} (covering_property_fast_growing_bounds_algebraic : Y ≠ 0) (hY : valuation_int_part Y = 0) (hT : ∀ e m, f m ∈ bounded_degree_condition_witness_weighted_valuation C e ∧ g ∈ bounded_degree_condition_witness_weighted_valuation C e)
    (hC : ∀ x m, all_valuations_equal u (C.S x).base_valuation → Y < (C.S x).base_valuation (f m) ∨ Y < (C.S x).base_valuation g → (C.S x).base_valuation (f m - g) < (C.S x).base_valuation g)
    (hS : ∀ e m, cost_structure u m (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ valuation_int_part (W C e (f m)))
    (hU : ∀ e, all_valuations_equal u (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ valuation_int_part (W C e g)) :
    ((∀ e m, cost_structure u m (W C e) → W C e (f m) ≤ Y) ∧ ∀ x m, valid_encoding_structure_conditional_midpoint_protocol u m (C.S x).base_valuation → (C.S x).base_valuation (f m) ≤ Y) ∨
      ∀ e m, cost_structure u m (W C e) → f m ≠ 0 ∧ valuation_int_part (W C e (f m)) = 0 := by
  obtain ⟨p, p1, p2⟩ : ∃ p : residue_ball_data C → F, (∀ e m, cost_structure u m (W C e) → p e = f m) ∧ ∀ e, all_valuations_equal u (W C e) → p e = g :=
    ⟨fun e => if a : ∃ m, cost_structure u m (W C e) then f a.choose else g,
      fun e m a => (dif_pos ⟨m, a⟩).trans (congrArg f (h.valuation_index_unique a (Exists.choose_spec (⟨m, a⟩ : ∃ m, cost_structure u m (W C e))))),
      fun e a => dif_neg fun ⟨m, b⟩ => b.ne (a m)⟩
  have key : ∀ e : residue_ball_data C, all_valuations_equal u (C.S e.1).base_valuation → Y < (C.S e.1).base_valuation (p e) ∨ Y < (C.S e.1).base_valuation g →
      (C.S e.1).base_valuation (p e - g) < (C.S e.1).base_valuation g := fun e a b => by
    rcases equal_or_strict_dom (W C e) u with c | ⟨m, c⟩
    · rw [p2 e c] at b ⊢; exact T_r_determine_point (b.elim id id)
    · rw [p1 e m c] at b ⊢; exact hC _ m a b
  refine (weight_dichotomy C p covering_property_fast_growing_bounds_algebraic hY (fun e => Or.inr ?_) (fun e e' he => ?_) (fun x d d' a => ?_) fun e => ?_).imp
    (fun a => ⟨fun e m b => p1 e m b ▸ a e, fun x m b => ?_⟩) fun a e m b => ?_
  · rcases equal_or_strict_dom (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e c).symm ▸ (hT e 0).2, (p1 e m c).symm ▸ (hT e m).1]
  · rcases equal_or_strict_dom (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e' (h.distinguished_transfer_to_edges.edge _ _ he c)).trans (p2 e c).symm, (p1 e' m ((h.valuation_transfer_to_edges m).edge _ _ he c)).trans (p1 e m c).symm]
  · rcases equal_or_strict_dom (C.S x).base_valuation u with c | ⟨m, c⟩
    · have product_le_c_m_sq_both_le_m := key ⟨x, d⟩ c (Or.inl a)
      have product_le_c_m_sq_one_le_cm := (C.S x).base_valuation.map_eq_of_sub_lt product_le_c_m_sq_both_le_m
      have := (C.S x).base_valuation.map_sub_lt (key ⟨x, d'⟩ c (Or.inr (a.trans_eq product_le_c_m_sq_one_le_cm))) product_le_c_m_sq_both_le_m
      rwa [sub_sub_sub_cancel_right, ← product_le_c_m_sq_one_le_cm] at this
    · rw [p1 ⟨x, d'⟩ m (c.make_residue_ball_data d'), ← p1 ⟨x, d⟩ m (c.make_residue_ball_data d)]; exact T_r_determine_point a
  · rcases equal_or_strict_dom (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e c).symm ▸ hU e c, (p1 e m c).symm ▸ hS e m c]
  · obtain ⟨d⟩ := h.star_nonempty_dirs x
    have drop_first_var_aeval := weight_le_of_val_zero_le _ d hY (a ⟨x, d⟩)
    rcases implies_disjunction b with c | c
    · refine le_of_not_gt fun z => ?_
      have product_le_c_m_sq_both_le_m := z.trans_eq ((C.S x).base_valuation.map_eq_of_sub_lt (hC x m c (Or.inl z)))
      exact drop_first_var_aeval.not_gt (product_le_c_m_sq_both_le_m.trans_eq ((C.S x).base_valuation.map_eq_of_sub_lt (key ⟨x, d⟩ c (Or.inr product_le_c_m_sq_both_le_m))).symm)
    · exact p1 ⟨x, d⟩ m (c.make_residue_ball_data d) ▸ drop_first_var_aeval
  · rw [← p1 e m b]
    exact ⟨fun z => by simpa [z] using (a e).1, (a e).2⟩
end key_hypotheses_bundle

end bounded_height_framework.valuation_geometric_conditions
