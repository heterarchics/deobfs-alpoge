module

public import Proofs.admissible_lattice_shift_measure
import Proofs.monotone_seq_convergence

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

namespace ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem pow_in_class : T.o.pow ι ∈ T.C ι := T.pointwise_bound ι (T.T_o_in_C_unit ι)
theorem le_of_forall_shift_le (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℕ, S ≤ T.shift_join φ S') : S ≤ S' :=
  flow_shift_convergence.le_of_forall_shift_le hS hS' h
theorem shift_zero_eq_id_shift_lift_convexity (hS : S ∈ T.C ι) : T.power_sum_product_bound 0 S = S :=
  flow_shift_convergence.eq_of_forall_shift_eq (T.power_in_span 0 S hS) hS fun φ => by
    rw [flow_shift_convergence.shift_composition_rule 0 φ hS, flow_shift_convergence.flow_identity (flow_shift_convergence.sub_one_mem_C _ hS), sub_zero]
theorem sum_le_exp_ge_two (s t : ℝ) (hS : S ∈ T.C ι) : T.power_sum_product_bound (s + t) S = T.power_sum_product_bound s (T.power_sum_product_bound t S) :=
  flow_shift_convergence.eq_of_forall_shift_eq (T.power_in_span _ S hS) (T.power_in_span s _ (T.power_in_span t S hS)) fun φ => by
    rw [flow_shift_convergence.shift_composition_rule _ φ hS, flow_shift_convergence.shift_composition_rule s φ (T.power_in_span t S hS), flow_shift_convergence.shift_composition_rule t _ hS,
      flow_shift_convergence.flow_semigroup_property s t (flow_shift_convergence.sub_one_mem_C _ hS), sub_sub]
private theorem shift_neg_left_inv (t : ℝ) (hS : S ∈ T.C ι) : T.power_sum_product_bound (-t) (T.power_sum_product_bound t S) = S := by
  rw [← sum_le_exp_ge_two _ _ hS, neg_add_cancel, shift_zero_eq_id_shift_lift_convexity hS]
private theorem shift_neg_right_inv (t : ℝ) (hS : S ∈ T.C ι) : T.power_sum_product_bound t (T.power_sum_product_bound (-t) S) = S := by
  rw [← sum_le_exp_ge_two _ _ hS, add_neg_cancel, shift_zero_eq_id_shift_lift_convexity hS]
private theorem shift_monotone_shift_lift_convexity (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.power_sum_product_bound t S ≤ T.power_sum_product_bound t S' :=
  le_of_forall_shift_le (T.power_in_span t S hS) (T.power_in_span t S' hS') fun n => (flow_shift_convergence.f_monotone_in_scaling n _).trans <| by
    rw [flow_shift_convergence.shift_composition_rule t _ hS, flow_shift_convergence.shift_composition_rule t _ hS']
    exact flow_shift_convergence.flow_monotone t (flow_shift_convergence.sub_one_mem_C _ hS) (flow_shift_convergence.sub_one_mem_C _ hS') (flow_shift_convergence.shift_monotone_flow_shift_convergence_2 _ h)
theorem shift_le_iff (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.power_sum_product_bound t S ≤ T.power_sum_product_bound t S' ↔ S ≤ S' := by
  refine ⟨fun h => ?_, shift_monotone_shift_lift_convexity t hS hS'⟩
  simpa only [shift_neg_left_inv t hS, shift_neg_left_inv t hS'] using shift_monotone_shift_lift_convexity (-t) (T.power_in_span t S hS) (T.power_in_span t S' hS') h
private theorem shift_le_iff_right (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.power_sum_product_bound t S ≤ S' ↔ S ≤ T.power_sum_product_bound (-t) S' := by
  rw [← shift_le_iff t hS (T.power_in_span _ S' hS'), shift_neg_right_inv t hS']
private theorem le_shift_iff (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : S ≤ T.power_sum_product_bound t S' ↔ T.power_sum_product_bound (-t) S ≤ S' := by
  rw [← shift_le_iff t (T.power_in_span _ S hS) hS', shift_neg_right_inv t hS]
theorem shift_antitone_in_t {s t : ℝ} (h : s ≤ t) (hS : S ∈ T.C ι) : T.power_sum_product_bound t S ≤ T.power_sum_product_bound s S := by
  rw [← sub_add_cancel t s, sum_le_exp_ge_two _ _ hS]
  exact T.pow_le_pow_of_le_exponent_algebraic_independence_heights_3 _ (sub_nonneg.2 h) _ (T.power_in_span s S hS)
theorem shift_bot_x (t : ℝ) : T.power_sum_product_bound t (⊥ : T.Sub ι) = ⊥ :=
  flow_shift_convergence.eq_of_forall_shift_eq (T.power_in_span t _ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => by
    rw [flow_shift_convergence.shift_composition_rule t φ (T.bot_mem' ι), shift_join, shift_join, bot_sup_eq, bot_sup_eq, flow_shift_convergence.scaled_power_additivity]
theorem shift_sup_x (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.power_sum_product_bound t (S ⊔ S') = T.power_sum_product_bound t S ⊔ T.power_sum_product_bound t S' := by
  have hs := (T.C ι).sup_mem hS hS'
  have ht := (T.C ι).sup_mem (T.power_in_span t S hS) (T.power_in_span t S' hS')
  exact le_antisymm
    ((shift_le_iff_right t hs ht).2 (sup_le ((shift_le_iff_right t hS ht).1 le_sup_left) ((shift_le_iff_right t hS' ht).1 le_sup_right)))
    (sup_le (shift_monotone_shift_lift_convexity t hS hs le_sup_left) (shift_monotone_shift_lift_convexity t hS' hs le_sup_right))
theorem shift_inf (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.power_sum_product_bound t (S ⊓ S') = T.power_sum_product_bound t S ⊓ T.power_sum_product_bound t S' := by
  have hs := (T.C ι).inf_mem hS hS'
  have ht := (T.C ι).inf_mem (T.power_in_span t S hS) (T.power_in_span t S' hS')
  exact le_antisymm (le_inf (shift_monotone_shift_lift_convexity t hs hS inf_le_left) (shift_monotone_shift_lift_convexity t hs hS' inf_le_right))
    ((le_shift_iff t ht hs).2 (le_inf ((le_shift_iff t ht hS).1 inf_le_left) ((le_shift_iff t ht hS').1 inf_le_right)))
theorem shift_map_shift_lift_convexity (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : T.power_sum_product_bound t (S.map g) = (T.power_sum_product_bound t S).map g := by
  have hg := T.map_preserves g S hS
  refine flow_shift_convergence.eq_of_forall_shift_eq (T.power_in_span t _ hg) (T.map_preserves g _ (T.power_in_span t S hS)) fun φ => ?_
  rw [flow_shift_convergence.shift_composition_rule t φ hg, flow_shift_convergence.shift_of_mapped_set, flow_shift_convergence.flow_distributes_over_map_sup t g (flow_shift_convergence.sub_one_mem_C _ hS) (flow_shift_convergence.flow_of_power_in_level_set _), flow_shift_convergence.scaled_power_additivity,
    flow_shift_convergence.shift_of_mapped_set, flow_shift_convergence.shift_composition_rule t φ hS]
theorem shift_inf_comap_shift_lift_convexity (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.power_sum_product_bound t (S ⊓ B.reindex_T g) = T.power_sum_product_bound t S ⊓ (T.power_sum_product_bound t B).reindex_T g := by
  have hs := T.inf_map_2 g S hS B hB
  have ht := T.inf_map_2 g _ (T.power_in_span t S hS) _ (T.power_in_span t B hB)
  refine le_antisymm (le_inf (shift_monotone_shift_lift_convexity t hs hS inf_le_left) (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap.1 ?_))
    ((le_shift_iff t ht hs).2 (le_inf ((le_shift_iff t ht hS).1 inf_le_left) (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap.1 ?_)))
  · rw [← shift_map_shift_lift_convexity t g hs]
    exact shift_monotone_shift_lift_convexity t (T.map_preserves g _ hs) hB (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap.2 inf_le_right)
  · rw [← shift_map_shift_lift_convexity _ g ht]
    exact (le_shift_iff t (T.map_preserves g _ ht) hB).1 (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap.2 inf_le_right)
theorem shift_transpose (t : ℝ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.power_sum_product_bound t (S.Sub_sum B) = (T.power_sum_product_bound t S).Sub_sum (T.power_sum_product_bound t B) := by
  classical
  have e : ∀ (X : T.Sub ι) (Y : T.Sub κ), X.Sub_sum Y = X.map (Matrix.fromRows 1 0) ⊔ Y.map (Matrix.fromRows 0 1) :=
    fun X Y => by
      rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_fromCols, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]
  rw [e, e, shift_sup_x t (T.map_preserves _ S hS) (T.map_preserves _ B hB), shift_map_shift_lift_convexity t _ hS, shift_map_shift_lift_convexity t _ hB]
private theorem sup_of_cone_members_in_cone {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    s.sup A ∈ T.C ι :=
  Finset.sup_induction (T.bot_mem' ι) (fun _ ha _ hb => (T.C ι).sup_mem ha hb) fun j _ => h j
private theorem eval_sup_distributes_over_finset_sup (t : ℝ) {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    T.power_sum_product_bound t (s.sup A) = s.sup fun j => T.power_sum_product_bound t (A j) := by
  induction s using Finset.cons_induction with
  | empty => exact shift_bot_x t
  | cons j s _ ih => rw [Finset.sup_cons, Finset.sup_cons, shift_sup_x t (h j) (sup_of_cone_members_in_cone s h), ih]
private theorem pow_eq_sup_of_map (n : T.Sub Unit) :
    n.pow ι = Finset.univ.sup fun j : ι => n.map (indicator_matrix_entropy_decomposition_determinant_2 ℤ fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm (le_trans (Finset.le_inf fun j _ x hx => matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_pi_mem_iff.2 (matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_pow.1 hx j))
    (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_iInf_le_of_partition _ _ (indicator_matrix_singleton_partition ℤ ι) fun j =>
      Finset.le_sup (f := fun j : ι => n.map (indicator_matrix_entropy_decomposition_determinant_2 ℤ fun _ : Unit => j).transpose) (Finset.mem_univ j)))
    (Finset.sup_le fun j _ => ?_)
  simpa only [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id] using matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_map_le (indicator_matrix_entropy_decomposition_determinant_2 ℤ fun _ : Unit => j).transpose n
theorem graded_algebra_pow {n : T.Sub Unit} (h : n ∈ T.C Unit) : n.pow ι ∈ T.C ι := by
  rw [pow_eq_sup_of_map]
  exact sup_of_cone_members_in_cone _ fun _ => T.map_preserves _ n h
theorem pow_of_le_member_in_le {n : T.Sub Unit} (h : n ∈ T.L Unit) : n.pow ι ∈ T.L ι := norm_structure_entropy_decomposition_determinant.graded_algebra_pow h
theorem power_le_exp_ge_two (t : ℝ) {n : T.Sub Unit} (h : n ∈ T.C Unit) : T.power_sum_product_bound t (n.pow ι) = (T.power_sum_product_bound t n).pow ι := by
  rw [pow_eq_sup_of_map, pow_eq_sup_of_map, eval_sup_distributes_over_finset_sup t _ fun _ => T.map_preserves _ n h]
  simp only [shift_map_shift_lift_convexity t _ h]
theorem sub_pow_unit_eq_id (n : T.Sub Unit) : n.pow Unit = n := matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id n
theorem matrix_sub_cone_member_in_cone (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v V ∈ T.C ι := sup_of_cone_members_in_cone _ fun i => T.map_preserves _ _ (h i)
theorem eval_commutes_with_matrix_sub (t : ℝ) (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    T.power_sum_product_bound t (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v V) = matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => T.power_sum_product_bound t (V i) :=
  (eval_sup_distributes_over_finset_sup t _ fun i => T.map_preserves _ _ (h i)).trans (Finset.sup_congr rfl fun i _ => shift_map_shift_lift_convexity t _ (h i))
theorem eval_of_le_member_in_le (t : ℝ) (hS : S ∈ T.L ι) : T.power_sum_product_bound t S ∈ T.L ι := flow_shift_convergence.eval_of_le_member_in_le t hS
private theorem rel_continuous_at_top (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.shift_join φ S) (T.shift_join φ S')) atTop (𝓝 (T.rel S S')) := by
  have mono := flow_shift_convergence.relation_shift_monotone S S'
  rw [flow_shift_convergence.relation_as_sup_of_shifts hS hS', ← iSup_eq_iSup_subseq_of_monotone mono tendsto_natCast_atTop_atTop]
  exact tendsto_atTop_iSup mono
theorem rel_scaled_by_t (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.rel (T.power_sum_product_bound t S) (T.power_sum_product_bound t S') = T.rel S S' := by
  refine tendsto_nhds_unique (rel_continuous_at_top (T.power_in_span t S hS) (T.power_in_span t S' hS'))
    (((rel_continuous_at_top hS hS').comp (tendsto_atTop_add_const_right _ (-t) tendsto_id)).congr fun φ => ?_)
  rw [flow_shift_convergence.shift_composition_rule t φ hS, flow_shift_convergence.shift_composition_rule t φ hS', flow_shift_convergence.flow_preserves_relation t (flow_shift_convergence.sub_one_mem_C _ hS) (flow_shift_convergence.sub_one_mem_C _ hS'), sub_eq_add_neg]
  rfl
theorem eval_shifts_degree_by_card (t : ℝ) (hS : S ∈ T.L ι) :
    T.tonorm_structure_entropy_decomposition_determinant.atom_2 (T.power_sum_product_bound t S) = T.tonorm_structure_entropy_decomposition_determinant.atom_2 S - t * Fintype.card ι := by
  rw [flow_shift_convergence.flow_shift_decomposition_flow_shift_convergence t hS, norm_structure_entropy_decomposition_determinant.shift_weight_add, neg_mul, sub_eq_add_neg]
theorem le_iff_rel_pow_ne_infinity (hS : S ∈ T.C ι) : S ∈ T.L ι ↔ T.rel (T.o.pow ι) S ≠ ∞ :=
  ⟨fun h => (T.fin S h).2, flow_shift_convergence.rel_pow_c_finite_implies_lower hS⟩
theorem rel_c_pow_finite (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ := flow_shift_convergence.rel_c_pow_finite hS
theorem degree_continuous_at_top (hS : S ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.tonorm_structure_entropy_decomposition_determinant.atom_2 (T.shift_join φ S)) atTop (𝓝 (T.tonorm_structure_entropy_decomposition_determinant.atom_2 S)) := by
  have tail : Tendsto (fun φ : ℝ => T.rel (T.power_sum_product_bound φ (T.o.pow ι)) S) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails S hS) (fun _ => zero_le)
      fun _ => le_add_self
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp tail).const_add (T.tonorm_structure_entropy_decomposition_determinant.atom_2 S)
  rw [ENNReal.toReal_zero, add_zero] at lim
  refine lim.congr fun φ => ?_
  have h := norm_structure_entropy_decomposition_determinant.rank_diff_eq_rel_toReal_diff (N := T.tonorm_structure_entropy_decomposition_determinant) ⟨_, flow_shift_convergence.sub_one_mem_C φ (T.pointwise_bound ι hS)⟩ ⟨S, hS⟩
  rw [T.rel_eq_zero_of_le_modular_lattice_metric (flow_shift_convergence.f_monotone_in_scaling φ S), ENNReal.toReal_zero, sub_zero] at h
  rw [Function.comp_apply, ← T.todistance_structure_entropy_decomposition_determinant.rel_join_left _ S]
  exact (sub_eq_iff_eq_add'.1 h).symm
theorem rel_tendsto_under_translation (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.shift_join φ S) (T.shift_join φ S')) atTop (𝓝 (T.rel S S')) := rel_continuous_at_top hS hS'
theorem as_difference_of_potential (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.top_index S S' = T.tonorm_structure_entropy_decomposition_determinant.atom_2 S - T.tonorm_structure_entropy_decomposition_determinant.atom_2 S' :=
  (norm_structure_entropy_decomposition_determinant.rank_diff_eq_rel_toReal_diff (N := T.tonorm_structure_entropy_decomposition_determinant) ⟨S, hS⟩ ⟨S', hS'⟩).symm
private theorem via_subtraction {D : T.Sub ι} (h : D ≤ S) (h' : D ≤ S') (fin : T.rel S D ≠ ∞) (iterate_set_finite : T.rel S' D ≠ ∞) :
    T.top_index S S' = (T.rel S D).toReal - (T.rel S' D).toReal := by
  have e := T.rel_add (le_inf h h') inf_le_left
  have e' := T.rel_add (le_inf h' h) inf_le_left
  rw [T.rel_inf_eq_rel] at e e'
  rw [e, ENNReal.add_ne_top] at fin
  rw [e', ENNReal.add_ne_top] at iterate_set_finite
  rw [top_index, e, e', ENNReal.toReal_add fin.1 fin.2, ENNReal.toReal_add iterate_set_finite.1 iterate_set_finite.2, inf_comm S' S]
  ring
theorem additive_chain (h₁ : T.rel S S' ≠ ∞) (h₂ : T.rel S' S ≠ ∞) (h₃ : T.rel S' U ≠ ∞) (h₄ : T.rel U S' ≠ ∞) :
    T.top_index S U = T.top_index S S' + T.top_index S' U := by
  have iterate_set_finite : T.rel S' (S ⊓ S' ⊓ U) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h₂, h₃⟩) ((T.rel_triangle_inequality_modular_lattice_metric_3 _ (S ⊓ S') _).trans (add_le_add ?_ ?_))
    · rw [inf_comm, T.rel_inf_eq_rel]
    · rw [T.rel_inf_eq_rel]
      exact T.todistance_structure_entropy_decomposition_determinant.rel_mono_left_modular_lattice_metric_2 inf_le_right U
  have fin : ∀ X, T.rel X S' ≠ ∞ → T.rel X (S ⊓ S' ⊓ U) ≠ ∞ := fun X hX =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hX, iterate_set_finite⟩) (T.rel_triangle_inequality_modular_lattice_metric_3 _ S' _)
  have l₁ : S ⊓ S' ⊓ U ≤ S := inf_le_left.trans inf_le_left
  have l₂ : S ⊓ S' ⊓ U ≤ S' := inf_le_left.trans inf_le_right
  rw [via_subtraction l₁ inf_le_right (fin S h₁) (fin U h₄), via_subtraction l₁ l₂ (fin S h₁) iterate_set_finite,
    via_subtraction l₂ inf_le_right iterate_set_finite (fin U h₄)]
  ring
theorem antitone_family_converges_to_sup {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    T.is_supremum_in_C (Set.range A) (T.sup_of_set_or_bot (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.shift_join φ (T.sup_of_set_or_bot (Set.range A)))) atTop (𝓝 0) := by
  obtain ⟨S, hS, lim⟩ := flow_shift_convergence.antitone_real_seq_has_inf hA anti
  rw [flow_shift_convergence.implies_eq_flow_shift_convergence_2 hS]
  exact ⟨hS, lim⟩
theorem monotone_bounded_family_converges_to_sup {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (le : ∀ t, A t ≤ U) : T.is_infimum_in_C (Set.range A) (T.choose_largest_satisfying_sub (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (T.choose_largest_satisfying_sub (Set.range A)) (T.shift_join φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, lim⟩ := flow_shift_convergence.monotone_nnreal_seq_has_sup hA mono hU le
  rw [flow_shift_convergence.implies_eq_flow_shift_convergence_3 hS]
  exact ⟨hS, lim⟩
end ring_like_structure_on_relation

end entropy_decomposition_determinant
