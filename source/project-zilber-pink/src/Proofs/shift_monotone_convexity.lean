module
public import Proofs.admissible_lattice_shift_measure
import Proofs.monotone_seq_limits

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
theorem pow_in_class : T.o.pow ι ∈ T.C ι := T.pointwise_bound ι (T.o_in_C_unit ι)
theorem le_of_shift_le (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℕ, S ≤ T.holds_for_small_eta φ S') : S ≤ S' :=
  flow_shift_convergence.le_of_shift_le hS hS' h
theorem shift_zero_eq_id_shift_lift_convexity (hS : S ∈ T.C ι) : T.nat_poly_bound_growth_bound_predicates 0 S = S :=
  flow_shift_convergence.eq_of_shift_eq (T.power_in_span 0 S hS) hS fun φ => by
    rw [flow_shift_convergence.dilation_shift_commutation 0 φ hS, flow_shift_convergence.shift_zero_identity_flow_shift_convergence (flow_shift_convergence.sub_one_mem_C _ hS), sub_zero]
theorem add_apply_2 (s t : ℝ) (hS : S ∈ T.C ι) : T.nat_poly_bound_growth_bound_predicates (s + t) S = T.nat_poly_bound_growth_bound_predicates s (T.nat_poly_bound_growth_bound_predicates t S) :=
  flow_shift_convergence.eq_of_shift_eq (T.power_in_span _ S hS) (T.power_in_span s _ (T.power_in_span t S hS)) fun φ => by
    rw [flow_shift_convergence.dilation_shift_commutation (s + t) φ hS, flow_shift_convergence.dilation_shift_commutation s φ (T.power_in_span t S hS), flow_shift_convergence.dilation_shift_commutation t _ hS,
      flow_shift_convergence.shift_additive_composition s t (flow_shift_convergence.sub_one_mem_C _ hS), sub_sub]
private theorem shift_neg_left_inv (t : ℝ) (hS : S ∈ T.C ι) : T.nat_poly_bound_growth_bound_predicates (-t) (T.nat_poly_bound_growth_bound_predicates t S) = S := by
  rw [← add_apply_2 _ _ hS, neg_add_cancel, shift_zero_eq_id_shift_lift_convexity hS]
private theorem monotone_shift_lift_convexity (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.nat_poly_bound_growth_bound_predicates t S ≤ T.nat_poly_bound_growth_bound_predicates t S' :=
  le_of_shift_le (T.power_in_span t S hS) (T.power_in_span t S' hS') fun n => by
    rw [flow_shift_convergence.dilation_shift_commutation t _ hS']
    exact ((flow_shift_convergence.shift_zero_le_id (n : ℝ) _).trans (flow_shift_convergence.dilation_shift_commutation t _ hS).le).trans <|
      flow_shift_convergence.shift_monotone_flow_shift_convergence_3 t (flow_shift_convergence.sub_one_mem_C _ hS) (flow_shift_convergence.sub_one_mem_C _ hS') (flow_shift_convergence.shift_monotone_sub _ h)
theorem strict_mono_iff (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.nat_poly_bound_growth_bound_predicates t S ≤ T.nat_poly_bound_growth_bound_predicates t S' ↔ S ≤ S' := by
  refine ⟨fun h => ?_, monotone_shift_lift_convexity t hS hS'⟩
  have := monotone_shift_lift_convexity (-t) (T.power_in_span t S hS) (T.power_in_span t S' hS') h
  rwa [shift_neg_left_inv t hS, shift_neg_left_inv t hS'] at this
theorem antitone_in_time {s t : ℝ} (h : s ≤ t) (hS : S ∈ T.C ι) : T.nat_poly_bound_growth_bound_predicates t S ≤ T.nat_poly_bound_growth_bound_predicates s S := by
  rw [show t = s + (t - s) by ring, add_apply_2 s _ hS]
  exact monotone_shift_lift_convexity s (T.power_in_span _ S hS) hS (T.infl_bound_via _ (sub_nonneg.2 h) S hS)
private theorem le_adjunction_shift_lift_convexity_2 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.nat_poly_bound_growth_bound_predicates t S ≤ S' ↔ S ≤ T.nat_poly_bound_growth_bound_predicates (-t) S' := by
  rw [← strict_mono_iff (-t) (T.power_in_span t S hS) hS', shift_neg_left_inv t hS]
private theorem le_adjunction_shift_lift_convexity_3 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : S ≤ T.nat_poly_bound_growth_bound_predicates t S' ↔ T.nat_poly_bound_growth_bound_predicates (-t) S ≤ S' := by
  rw [← strict_mono_iff (-t) hS (T.power_in_span t S' hS'), shift_neg_left_inv t hS']
theorem shift_preserves_bot (t : ℝ) : T.nat_poly_bound_growth_bound_predicates t (⊥ : T.Sub ι) = ⊥ :=
  le_bot_iff.1 ((le_adjunction_shift_lift_convexity_2 t (T.bot_mem' ι) (T.bot_mem' ι)).2 bot_le)
theorem sup_shift_lift_convexity (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.nat_poly_bound_growth_bound_predicates t (S ⊔ S') = T.nat_poly_bound_growth_bound_predicates t S ⊔ T.nat_poly_bound_growth_bound_predicates t S' := by
  have h := (T.C ι).sup_mem hS hS'
  have h' := (T.C ι).sup_mem (T.power_in_span t S hS) (T.power_in_span t S' hS')
  exact le_antisymm
    ((le_adjunction_shift_lift_convexity_2 t h h').2 (sup_le ((le_adjunction_shift_lift_convexity_2 t hS h').1 le_sup_left) ((le_adjunction_shift_lift_convexity_2 t hS' h').1 le_sup_right)))
    (sup_le (monotone_shift_lift_convexity t hS h le_sup_left) (monotone_shift_lift_convexity t hS' h le_sup_right))
theorem inf_shift_lift_convexity (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.nat_poly_bound_growth_bound_predicates t (S ⊓ S') = T.nat_poly_bound_growth_bound_predicates t S ⊓ T.nat_poly_bound_growth_bound_predicates t S' := by
  have h := (T.C ι).inf_mem hS hS'
  have h' := (T.C ι).inf_mem (T.power_in_span t S hS) (T.power_in_span t S' hS')
  exact le_antisymm (le_inf (monotone_shift_lift_convexity t h hS inf_le_left) (monotone_shift_lift_convexity t h hS' inf_le_right))
    ((le_adjunction_shift_lift_convexity_3 t h' h).2 (le_inf ((le_adjunction_shift_lift_convexity_3 t h' hS).1 inf_le_left) ((le_adjunction_shift_lift_convexity_3 t h' hS').1 inf_le_right)))
theorem phi_map_matrix_commutes (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : T.nat_poly_bound_growth_bound_predicates t (S.map g) = (T.nat_poly_bound_growth_bound_predicates t S).map g := by
  have hg := T.map_preserves g S hS
  refine flow_shift_convergence.eq_of_shift_eq (T.power_in_span t _ hg) (T.map_preserves g _ (T.power_in_span t S hS)) fun φ => ?_
  rw [flow_shift_convergence.dilation_shift_commutation t φ hg, flow_shift_convergence.shift_map_decompose (φ - t) g S,
    flow_shift_convergence.flow_distributes_over_map_sup t g (flow_shift_convergence.sub_one_mem_C _ hS) (flow_shift_convergence.shift_of_power_in_lattice _), flow_shift_convergence.additive_composition,
    ← flow_shift_convergence.dilation_shift_commutation t φ hS, flow_shift_convergence.shift_map_decompose φ g (T.nat_poly_bound_growth_bound_predicates t S)]
private theorem translate_le_iff_adj (t : ℝ) (g : Matrix κ ι ℤ) {X : T.Sub ι} (hX : X ∈ T.C ι) {A : T.Sub κ}
    (hA : A ∈ T.C κ) : X ≤ (T.nat_poly_bound_growth_bound_predicates t A).preimage_2 g ↔ T.nat_poly_bound_growth_bound_predicates (-t) X ≤ A.preimage_2 g := by
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, ← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, ← phi_map_matrix_commutes _ g hX, le_adjunction_shift_lift_convexity_3 t (T.map_preserves g X hX) hA]
theorem translate_inf_matrix_action (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.nat_poly_bound_growth_bound_predicates t (S ⊓ B.preimage_2 g) = T.nat_poly_bound_growth_bound_predicates t S ⊓ (T.nat_poly_bound_growth_bound_predicates t B).preimage_2 g := by
  have hL := T.inf_map_2 g S hS B hB
  have hR := T.inf_map_2 g _ (T.power_in_span t S hS) _ (T.power_in_span t B hB)
  refine le_antisymm ?_ ?_
  · rw [le_inf_iff, translate_le_iff_adj t g (T.power_in_span t _ hL) hB, shift_neg_left_inv t hL]
    exact ⟨monotone_shift_lift_convexity t hL hS inf_le_left, inf_le_right⟩
  · rw [le_adjunction_shift_lift_convexity_3 t hR hL, le_inf_iff, ← translate_le_iff_adj t g hR hB]
    exact ⟨(le_adjunction_shift_lift_convexity_3 t hR hS).1 inf_le_left, inf_le_right⟩
theorem translate_preserves_operation (t : ℝ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.nat_poly_bound_growth_bound_predicates t (S.sum_submodule B) = (T.nat_poly_bound_growth_bound_predicates t S).sum_submodule (T.nat_poly_bound_growth_bound_predicates t B) := by
  have hL := T.sum_submodule_mem_2 S hS B hB
  have hR := T.sum_submodule_mem_2 _ (T.power_in_span t S hS) _ (T.power_in_span t B hB)
  have key : ∀ {X}, X ∈ T.C (ι ⊕ κ) → ∀ {A : T.Sub ι} {B' : T.Sub κ}, A ∈ T.C ι → B' ∈ T.C κ →
      (X ≤ (T.nat_poly_bound_growth_bound_predicates t A).sum_submodule (T.nat_poly_bound_growth_bound_predicates t B') ↔ T.nat_poly_bound_growth_bound_predicates (-t) X ≤ A.sum_submodule B') := by
    intro X hX A B' hA hB'
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_eq_inf_comap_inl_inr, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_eq_inf_comap_inl_inr, le_inf_iff, le_inf_iff, translate_le_iff_adj t _ hX hA, translate_le_iff_adj t _ hX hB']
  refine le_antisymm ((key (T.power_in_span t _ hL) hS hB).2 (shift_neg_left_inv t hL).le) ?_
  exact (le_adjunction_shift_lift_convexity_3 t hR hL).2 ((key hR hS hB).1 le_rfl)
theorem sub_pow_unit_eq_id (n : T.Sub Unit) : n.pow Unit = n := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id n
private theorem sup_of_cone_members_in_cone {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    s.sup A ∈ T.C ι :=
  Finset.sup_induction (T.bot_mem' ι) (fun _ ha _ hb => (T.C ι).sup_mem ha hb) fun j _ => h j
private theorem translate_sup_finset (t : ℝ) {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    T.nat_poly_bound_growth_bound_predicates t (s.sup A) = s.sup fun j => T.nat_poly_bound_growth_bound_predicates t (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact shift_preserves_bot t
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert, sup_shift_lift_convexity t (h j) (sup_of_cone_members_in_cone s h), ih]
theorem matrix_sub_mem_closed (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v V ∈ T.C ι :=
  sup_of_cone_members_in_cone _ fun i => T.map_preserves _ _ (h i)
theorem translate_matrix_sub (t : ℝ) (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    T.nat_poly_bound_growth_bound_predicates t (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v V) = matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => T.nat_poly_bound_growth_bound_predicates t (V i) := by
  unfold matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image
  rw [translate_sup_finset t Finset.univ (A := fun i => matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun j => v j i) (V i)) fun i =>
    T.map_preserves _ _ (h i)]
  exact Finset.sup_congr rfl fun i _ => phi_map_matrix_commutes t _ (h i)
private theorem pow_eq_matrix_sub_identity [DecidableEq ι] (n : T.Sub Unit) :
    n.pow ι = matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image (1 : Matrix ι ι ℤ) fun _ => n := by
  refine le_antisymm ?_ (Finset.sup_le fun j _ => ?_)
  · rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_unit_pow_eq_inf_comap]
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.inf_preimage_le_of_partition (fun j => ite_choice ℤ fun _ : Unit => j)
      (fun j => Matrix.of fun i _ => (1 : Matrix ι ι ℤ) i j) ?_ fun j =>
        Finset.le_sup (f := fun j => matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun i => (1 : Matrix ι ι ℤ) i j) n) (Finset.mem_univ j)
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, ite_choice, Matrix.one_apply]
  · have := matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_le_pow_interval_module_maps (Matrix.of fun i (_ : Unit) => (1 : Matrix ι ι ℤ) i j) n
    rwa [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id] at this
theorem pow_mem_closed {n : T.Sub Unit} (h : n ∈ T.C Unit) : n.pow ι ∈ T.C ι := by
  classical exact pow_eq_matrix_sub_identity (ι := ι) n ▸ matrix_sub_mem_closed 1 fun _ => h
theorem pow_mem_lattice {n : T.Sub Unit} (h : n ∈ T.L Unit) : n.pow ι ∈ T.L ι := T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.pow_mem_closed h
theorem power_le_exp_ge_two (t : ℝ) {n : T.Sub Unit} (h : n ∈ T.C Unit) : T.nat_poly_bound_growth_bound_predicates t (n.pow ι) = (T.nat_poly_bound_growth_bound_predicates t n).pow ι := by
  classical
  rw [pow_eq_matrix_sub_identity, translate_matrix_sub t 1 fun _ => h, pow_eq_matrix_sub_identity]
theorem eval_of_le_member_in_le (t : ℝ) (hS : S ∈ T.L ι) : T.nat_poly_bound_growth_bound_predicates t S ∈ T.L ι := flow_shift_convergence.eval_of_le_member_in_le t hS
private theorem rel_as_sup_of_translates_shift_lift_convexity (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ φ : ℝ, T.rel (T.holds_for_small_eta φ S) (T.holds_for_small_eta φ S') := by
  rw [flow_shift_convergence.rel_as_sup_of_shifts hS hS']
  exact (flow_shift_convergence.rel_shift_monotone S S').iSup_comp_tendsto_atTop tendsto_natCast_atTop_atTop
theorem rel_scaled_by_t (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.rel (T.nat_poly_bound_growth_bound_predicates t S) (T.nat_poly_bound_growth_bound_predicates t S') = T.rel S S' := by
  rw [rel_as_sup_of_translates_shift_lift_convexity (T.power_in_span t S hS) (T.power_in_span t S' hS'), rel_as_sup_of_translates_shift_lift_convexity hS hS']
  simp_rw [flow_shift_convergence.dilation_shift_commutation t _ hS, flow_shift_convergence.dilation_shift_commutation t _ hS',
    flow_shift_convergence.shift_preserves_relation_flow_shift_convergence t (flow_shift_convergence.sub_one_mem_C _ hS) (flow_shift_convergence.sub_one_mem_C _ hS')]
  exact (Equiv.subRight t).iSup_comp (g := fun φ => T.rel (T.holds_for_small_eta φ S) (T.holds_for_small_eta φ S'))
theorem translate_degree_shift (t : ℝ) (hS : S ∈ T.L ι) :
    T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (T.nat_poly_bound_growth_bound_predicates t S) = T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 S - t * Fintype.card ι := by
  rw [flow_shift_convergence.shift_extract_first_component t hS, admissible_lattice_structure_entropy_decomposition_determinant_3.height_shift_all_s]
  ring
theorem le_iff_rel_pow_ne_infinity (hS : S ∈ T.C ι) : S ∈ T.L ι ↔ T.rel (T.o.pow ι) S ≠ ∞ :=
  ⟨fun h => (T.fin S h).2, flow_shift_convergence.mem_L_of_rel_pow_ne_infinity hS⟩
theorem rel_ne_infinity_submodule_lattice_lift (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ := flow_shift_convergence.rel_ne_infinity_submodule_lattice_lift hS
theorem as_degree_difference (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.property_R_monotone_with_params S S' = T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 S - T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 S' :=
  (admissible_lattice_structure_entropy_decomposition_determinant_3.height_diff_eq_rel_diff_unfolded ⟨S, hS⟩ ⟨S', hS'⟩).symm
theorem degree_tendsto_at_top (hS : S ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (T.holds_for_small_eta φ S)) atTop (𝓝 (T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 S)) := by
  have e : ∀ φ : ℝ, T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (T.holds_for_small_eta φ S) = T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 S + (T.rel (T.holds_for_small_eta φ S) S).toReal := fun φ => by
    have := as_degree_difference (flow_shift_convergence.sub_one_mem_C φ (T.pointwise_bound ι hS)) hS
    rw [property_R_monotone_with_params, T.rel_zero_of_le (flow_shift_convergence.shift_zero_le_id φ S), ENNReal.toReal_zero, sub_zero] at this
    linarith
  have lim : Tendsto (fun φ : ℝ => T.rel (T.holds_for_small_eta φ S) S) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails S hS) (fun _ => zero_le)
      fun φ => ?_
    have := T.rel_join_contract (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)) S S
    rw [sup_idem, sup_comm] at this
    exact this.trans le_add_self
  simpa [e] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_add (T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 S)
theorem rel_tendsto_at_top (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.holds_for_small_eta φ S) (T.holds_for_small_eta φ S')) atTop (𝓝 (T.rel S S')) := by
  rw [rel_as_sup_of_translates_shift_lift_convexity hS hS']
  exact tendsto_atTop_iSup (flow_shift_convergence.rel_shift_monotone S S')
private theorem distance_difference_from_divisor {D : T.Sub ι} (h : D ≤ S) (h' : D ≤ S') (fin : T.rel S D ≠ ∞)
    (iterate_set_finite : T.rel S' D ≠ ∞) : T.property_R_monotone_with_params S S' = (T.rel S D).toReal - (T.rel S' D).toReal := by
  have e := T.rel_add (le_inf h h') (inf_le_left : S ⊓ S' ≤ S)
  have e' := T.rel_add (le_inf h' h) (inf_le_left : S' ⊓ S ≤ S')
  rw [T.rel_inf_eq_rel] at e
  rw [T.rel_inf_eq_rel, inf_comm S' S] at e'
  rw [e, ENNReal.add_ne_top] at fin
  rw [e', ENNReal.add_ne_top] at iterate_set_finite
  rw [property_R_monotone_with_params, e, e', ENNReal.toReal_add fin.1 fin.2, ENNReal.toReal_add iterate_set_finite.1 iterate_set_finite.2]
  ring
theorem distance_additivity (h₁ : T.rel S S' ≠ ∞) (h₂ : T.rel S' S ≠ ∞) (h₃ : T.rel S' U ≠ ∞) (h₄ : T.rel U S' ≠ ∞) :
    T.property_R_monotone_with_params S U = T.property_R_monotone_with_params S S' + T.property_R_monotone_with_params S' U := by
  have three_way_shifted_sum : ∀ {X Y Z : T.Sub ι}, T.rel X Y ≠ ∞ → T.rel Y Z ≠ ∞ → T.rel X Z ≠ ∞ := fun h h' =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.rel_triangle_ineq _ _ _)
  have f' : T.rel S' (S' ⊓ (S ⊓ U)) ≠ ∞ := by
    rw [T.rel_inf_eq_rel]
    exact three_way_shifted_sum h₂ (by rw [T.rel_inf_eq_rel]; exact three_way_shifted_sum h₁ h₃)
  have product_distribution_via_fin : S' ⊓ (S ⊓ U) ≤ S := inf_le_right.trans inf_le_left
  have entrywise_differentiability_quadratic_form_factorization : S' ⊓ (S ⊓ U) ≤ U := inf_le_right.trans inf_le_right
  rw [distance_difference_from_divisor product_distribution_via_fin entrywise_differentiability_quadratic_form_factorization (three_way_shifted_sum h₁ f') (three_way_shifted_sum h₄ f'), distance_difference_from_divisor product_distribution_via_fin inf_le_left (three_way_shifted_sum h₁ f') f',
    distance_difference_from_divisor inf_le_left entrywise_differentiability_quadratic_form_factorization f' (three_way_shifted_sum h₄ f')]
  ring
theorem antitone_chain_sup_and_limit {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    T.is_supremum_in_C (Set.range A) (T.sup_of_set_or_bot (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.holds_for_small_eta φ (T.sup_of_set_or_bot (Set.range A)))) atTop (𝓝 0) := by
  obtain ⟨X, h, lim⟩ := flow_shift_convergence.antitone_range_has_limit hA anti
  exact flow_shift_convergence.implies_eq_flow_shift_convergence_4 h ▸ ⟨h, lim⟩
theorem monotone_chain_inf_and_limit {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (le : ∀ t, A t ≤ U) : T.is_infimum_in_C (Set.range A) (T.choose_largest_satisfying_sub (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (T.choose_largest_satisfying_sub (Set.range A)) (T.holds_for_small_eta φ (A t))) atTop (𝓝 0) := by
  obtain ⟨X, h, lim⟩ := flow_shift_convergence.monotone_range_has_limit hA mono hU le
  exact flow_shift_convergence.sup_of_is_sup_eq h ▸ ⟨h, lim⟩
end ring_like_structure_on_relation

end entropy_decomposition_determinant
