module
public import Proofs.empty_module_placeholder_4
public import Proofs.evaluation_pair_limit_set

@[expose] public section

open Filter Topology
open scoped ENNReal entropy_decomposition_determinant.submodule_emetric_space
noncomputable section
namespace entropy_decomposition_determinant.shift_dilation_lattice_ops
open ring_like_structure_on_relation FullRankSubmoduleExpression

variable {T : ring_like_structure_on_relation} {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ] {U V : A → T.Sub Unit}
  {S S' X X' : T.Sub ι} {B B' : T.Sub κ}

private theorem o_in_unit_class : T.o ∈ T.C Unit := by
  simpa only [ring_like_structure_on_relation.sub_pow_unit_eq_id] using (pow_in_class : T.o.pow Unit ∈ T.C Unit)

private theorem eval_mem_closure (hU : ∀ a, U a ∈ T.L Unit) (e : FullRankSubmoduleExpression ℤ A ι) : e.eval U ∈ T.C ι :=
  T.pointwise_bound ι (T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.eval2_mv_poly_in_S hU e)

theorem shift_maps_into_level_set (φ : ℝ) (hS : S ∈ T.C ι) : T.holds_for_small_eta φ S ∈ T.L ι := T.sup_power_mem φ S hS

theorem dilation_idempotent {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.holds_for_small_eta φ (T.holds_for_small_eta φ' S) = T.holds_for_small_eta φ S := by
  unfold ring_like_structure_on_relation.holds_for_small_eta; rw [sup_assoc, sup_eq_right.2 (antitone_in_time h pow_in_class)]

theorem dilation_distributes_over_sup (φ : ℝ) (S X : T.Sub ι) : T.holds_for_small_eta φ (S ⊔ X) = T.holds_for_small_eta φ S ⊔ T.holds_for_small_eta φ X := by
  unfold ring_like_structure_on_relation.holds_for_small_eta; exact sup_sup_distrib_right _ _ _

theorem shift_map_decompose (φ : ℝ) (t : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.holds_for_small_eta φ (S.map t) = (T.holds_for_small_eta φ S).map t ⊔ T.nat_poly_bound_growth_bound_predicates φ (T.o.pow κ) := by
  have hle : (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)).map t ≤ T.nat_poly_bound_growth_bound_predicates φ (T.o.pow κ) := by
    rw [power_le_exp_ge_two φ o_in_unit_class, power_le_exp_ge_two φ o_in_unit_class]; exact matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_le_pow_interval_module_maps t _
  unfold ring_like_structure_on_relation.holds_for_small_eta; rw [matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity, sup_assoc, sup_eq_right.2 hle]

theorem dilation_commutes_with_quotient (φ : ℝ) (S : T.Sub ι) (B : T.Sub κ) : T.holds_for_small_eta φ (S.sum_submodule B) =
    (T.holds_for_small_eta φ S).sum_submodule (T.holds_for_small_eta φ B) := by
  unfold ring_like_structure_on_relation.holds_for_small_eta; rw [matroid_structure_entropy_decomposition_determinant_4.Sub.tensor_sup_distrib, matroid_structure_entropy_decomposition_determinant_4.Sub.pow_sum_decomp, translate_preserves_operation φ pow_in_class pow_in_class]

theorem dilation_shift_commutation (φ t : ℝ) (hS : S ∈ T.C ι) : T.holds_for_small_eta φ (T.nat_poly_bound_growth_bound_predicates t S) = T.nat_poly_bound_growth_bound_predicates t (T.holds_for_small_eta (φ - t) S) :=
    T.join_shift t φ S hS

theorem limit_of_eval_in_lattice (hU : ∀ a, U a ∈ T.L Unit) {e : ℕ → FullRankSubmoduleExpression ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) : S ∈ T.L ι :=
        T.closed _ S (fun n => T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.eval2_mv_poly_in_S hU (e n)) (submodule_emetric_space.tendsto_iff_edist_tendsto_zero_submodule_emetric_space_3.1 h)

theorem lattice_mem_generated_set (gen : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.field_data U) (hS : S ∈ T.L ι) : S ∈ definable_x (M := T.tostrict_complete_distance) U ι := by
  have h : ∀ n : ℕ, ∃ e : FullRankSubmoduleExpression ℤ A ι, T.rel S (e.eval U) + T.rel (e.eval U) S < (n : ℝ≥0∞)⁻¹ :=
    fun n => gen.2 ι S hS _ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  choose e he using h
  refine FullRankSubmoduleExpression.single_limit_set_seq_characterization.2 ⟨e, submodule_emetric_space.tendsto_iff_edist_tendsto_zero_submodule_emetric_space_3.2 ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero
    (fun _ => zero_le) fun n => ?_
  rw [add_comm]; exact (he n).le

theorem eval_shift_commutation (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) (e : FullRankSubmoduleExpression ℤ A ι) :
    (e.eval fun a => T.nat_poly_bound_growth_bound_predicates t (U a)) = T.nat_poly_bound_growth_bound_predicates t (e.eval U) := by
  induction e with
  | gen a => rfl
  | sum_submodule e e' ih ih' =>
    simp only [FullRankSubmoduleExpression.eval]; rw [ih, ih', translate_preserves_operation t (eval_mem_closure hU e) (eval_mem_closure hU e')]
  | map g _ e ih => simp only [FullRankSubmoduleExpression.eval]; rw [ih, phi_map_matrix_commutes t g (eval_mem_closure hU e)]
  | mixed_transform g e e' ih ih' =>
    simp only [FullRankSubmoduleExpression.eval]; rw [ih, ih', translate_inf_matrix_action t g (eval_mem_closure hU e) (eval_mem_closure hU e')]

theorem tendsto_eval_shift (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) {e : ℕ → FullRankSubmoduleExpression ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) :
    Tendsto (fun n => (e n).eval fun a => T.nat_poly_bound_growth_bound_predicates t (U a)) atTop (𝓝 (T.nat_poly_bound_growth_bound_predicates t S)) := by
  have hS := T.pointwise_bound ι (limit_of_eval_in_lattice hU h)
  refine (?_ : Tendsto (fun n => T.nat_poly_bound_growth_bound_predicates t ((e n).eval U)) atTop _).congr
      fun n => (eval_shift_commutation hU t (e n)).symm
  rw [submodule_emetric_space.tendsto_iff_edist_tendsto_zero_submodule_emetric_space_3] at h ⊢
  refine h.congr fun n => ?_
  rw [rel_scaled_by_t t (eval_mem_closure hU _) hS, rel_scaled_by_t t hS (eval_mem_closure hU _)]

variable (U V) in
structure symmetry_data_matrix_quadratic_forms_2 : Prop where
  gen : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.field_data U
  mem : ∀ a, V a ∈ T.L Unit
  isom : preserves_Q_and_set (M := T.tostrict_complete_distance) U V
  base : ∃ a, U a = T.o ∧ V a = T.o
  shift : ∀ t a, ∃ a', U a' = T.nat_poly_bound_growth_bound_predicates t (U a) ∧ V a' = T.nat_poly_bound_growth_bound_predicates t (V a)

namespace symmetry_data_matrix_quadratic_forms_2
variable (c : symmetry_data_matrix_quadratic_forms_2 U V)
include c

theorem exists_related_element (hS : S ∈ T.L ι) : ∃ S' ∈ T.L ι, (S, S') ∈ section_agrees_on_neighborhood (M := T.tostrict_complete_distance) U V ι := by
  obtain ⟨S', h⟩ := c.isom.exists_related_element (lattice_mem_generated_set c.gen hS)
  obtain ⟨e, -, he⟩ := limit_set_seq_characterization.1 h
  exact ⟨S', limit_of_eval_in_lattice c.mem he, h⟩

theorem pair_of_powers_in_relation : (T.o.pow ι, T.o.pow ι) ∈ section_agrees_on_neighborhood (M := T.tostrict_complete_distance) U V ι := by
  obtain ⟨a, hU, hV⟩ := c.base
  have h := pow_pair_in_limit_set (M := T.tostrict_complete_distance) (U := U) (V := V) (ι := ι) a
  rwa [hU, hV] at h

theorem relation_closed_under_shift (t : ℝ) (h : (S, S') ∈ section_agrees_on_neighborhood (M := T.tostrict_complete_distance) U V ι) :
    (T.nat_poly_bound_growth_bound_predicates t S, T.nat_poly_bound_growth_bound_predicates t S') ∈ section_agrees_on_neighborhood (M := T.tostrict_complete_distance) U V ι := by
  obtain ⟨e, hU, hV⟩ := limit_set_seq_characterization.1 h
  choose f hfU h_f_property using fun a => c.shift t a
  have S_maps_basis_into_U : U ∘ f = fun a => T.nat_poly_bound_growth_bound_predicates t (U a) := funext hfU
  have eval_at_point_derivation_wronskian_galois_invariance : V ∘ f = fun a => T.nat_poly_bound_growth_bound_predicates t (V a) := funext h_f_property
  refine limit_set_seq_characterization.2 ⟨fun n => (e n).expr_map f, ?_, ?_⟩
  · simp only [FullRankSubmoduleExpression.eval_composition, S_maps_basis_into_U]; exact tendsto_eval_shift c.gen.1 t hU
  · simp only [FullRankSubmoduleExpression.eval_composition, eval_at_point_derivation_wronskian_galois_invariance]; exact tendsto_eval_shift c.mem t hV

theorem relation_closed_under_dilation (φ : ℝ) (h : (S, S') ∈ section_agrees_on_neighborhood (M := T.tostrict_complete_distance) U V ι) :
    (T.holds_for_small_eta φ S, T.holds_for_small_eta φ S') ∈ section_agrees_on_neighborhood (M := T.tostrict_complete_distance) U V ι :=
        limit_set_sup h (c.relation_closed_under_shift φ c.pair_of_powers_in_relation)
end symmetry_data_matrix_quadratic_forms_2

variable (U V) in
structure relation_structure (S S' : T.Sub ι) : Prop where
  left : S ∈ T.C ι
  right : S' ∈ T.C ι
  holds_for_small_eta : ∀ φ, (T.holds_for_small_eta φ S, T.holds_for_small_eta φ S') ∈ section_agrees_on_neighborhood (M := T.tostrict_complete_distance) U V ι

namespace relation_structure

theorem identity_2 (gen : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.field_data U) (hS : S ∈ T.C ι) : relation_structure U U S S :=
    ⟨hS, hS, fun φ => lattice_mem_generated_set gen (shift_maps_into_level_set φ hS)⟩

theorem height_sup_le_bounded_arithmetic_instances_3 (h : relation_structure U V S S') (h' : relation_structure U V X X') : relation_structure U V (S ⊔ X) (S' ⊔ X') :=
    ⟨(T.C ι).sup_mem h.left h'.left, (T.C ι).sup_mem h.right h'.right, fun φ => by
  rw [dilation_distributes_over_sup, dilation_distributes_over_sup]; exact limit_set_sup (h.holds_for_small_eta φ) (h'.holds_for_small_eta φ)⟩

theorem sum_submodule (h : relation_structure U V S S') (h' : relation_structure U V B B') : relation_structure U V (S.sum_submodule B) (S'.sum_submodule B') :=
    ⟨T.sum_submodule_mem_2 _ h.left _ h'.left, T.sum_submodule_mem_2 _ h.right _ h'.right, fun φ => by
  rw [dilation_commutes_with_quotient, dilation_commutes_with_quotient]; exact limit_set_sum (h.holds_for_small_eta φ) (h'.holds_for_small_eta φ)⟩
end relation_structure

namespace symmetry_data_matrix_quadratic_forms_2
variable (c : symmetry_data_matrix_quadratic_forms_2 U V)
include c

theorem refl_pair_implies_approximation (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : (S, S') ∈ section_agrees_on_neighborhood (M := T.tostrict_complete_distance) U V ι) :
    relation_structure U V S S' := ⟨hS, hS', fun φ => c.relation_closed_under_dilation φ h⟩

theorem approximation_of_maps (a : A) : relation_structure U V (U a) (V a) :=
    c.refl_pair_implies_approximation (T.pointwise_bound Unit (c.gen.1 a)) (T.pointwise_bound Unit (c.mem a))
    (eval_pair_in_limit_set (M := T.tostrict_complete_distance) (FullRankSubmoduleExpression.gen a : FullRankSubmoduleExpression ℤ A Unit))

theorem corresponds_pow : relation_structure U V (T.o.pow ι) (T.o.pow ι) :=
    c.refl_pair_implies_approximation pow_in_class pow_in_class c.pair_of_powers_in_relation

theorem exists_approximation_of_cell (hS : S ∈ T.C ι) : ∃ S', relation_structure U V S S' := by
  choose W det_bound h_first_4 using fun n : ℕ => c.exists_related_element (shift_maps_into_level_set n hS)
  have step : ∀ n : ℕ, W n = W (n + 1) ⊔ T.nat_poly_bound_growth_bound_predicates n (T.o.pow ι) := fun n => by
    have h := c.relation_closed_under_dilation (n : ℝ) (h_first_4 (n + 1))
    rw [dilation_idempotent (Nat.cast_le.2 n.le_succ)] at h
    exact c.isom.lift_ae_eq_implies_eq (h_first_4 n) h
  obtain ⟨S', hS', hlim⟩ := T.limit W det_bound step
  refine ⟨S', hS, hS', fun φ => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge φ
  have h := c.relation_closed_under_dilation φ (h_first_4 n)
  rwa [← hlim n, show S' ⊔ T.nat_poly_bound_growth_bound_predicates n (T.o.pow ι) = T.holds_for_small_eta n S' from rfl, dilation_idempotent hn, dilation_idempotent hn] at h

theorem rel_scaled_via_approx (h : relation_structure U V S S') (h' : relation_structure U V X X') : T.rel S' X' = T.rel S X := by
  rw [T.rel_pow_join_formula S h.left X h'.left, T.rel_pow_join_formula S' h.right X' h'.right]
  refine iSup_congr fun n => ?_
  have e := c.isom.rel_scaled_via_approx (limit_set_sup (h.holds_for_small_eta n) (h'.holds_for_small_eta n)) (h'.holds_for_small_eta n)
  rw [← dilation_distributes_over_sup, ← dilation_distributes_over_sup] at e
  exact e

theorem iff_not_succ (h : relation_structure U V S S') (h' : relation_structure U V X X') : S' ≤ X' ↔ S ≤ X := by
  have e := c.rel_scaled_via_approx h h'
  exact ⟨fun hle => T.strict (by rw [← e]; exact T.rel_zero_of_le hle),
    fun hle => T.strict (by rw [e]; exact T.rel_zero_of_le hle)⟩

theorem lift_ae_eq_implies_eq (h : relation_structure U V S S') (h' : relation_structure U V S X') : S' = X' :=
    le_antisymm ((c.iff_not_succ h h').2 le_rfl) ((c.iff_not_succ h' h).2 le_rfl)

theorem approximation_map_matrix (t : Matrix κ ι ℤ) (h : relation_structure U V S S') : relation_structure U V (S.map t) (S'.map t) :=
    ⟨T.map_preserves t S h.left, T.map_preserves t S' h.right, fun φ => by
  rw [shift_map_decompose, shift_map_decompose]; exact limit_set_sup_map t (h.holds_for_small_eta φ) (c.relation_closed_under_shift φ c.pair_of_powers_in_relation)⟩

theorem approximation_scalar_mult_isomorphism_relation_approximation (t : ℝ) (h : relation_structure U V S S') : relation_structure U V (T.nat_poly_bound_growth_bound_predicates t S) (T.nat_poly_bound_growth_bound_predicates t S') :=
    ⟨T.power_in_span t S h.left, T.power_in_span t S' h.right, fun φ => by
  rw [dilation_shift_commutation φ t h.left, dilation_shift_commutation φ t h.right]; exact c.relation_closed_under_shift t (h.holds_for_small_eta (φ - t))⟩

theorem relation_compose_substitution {f : A → A} {S'' : T.Sub ι} (h : relation_structure U (U ∘ f) S S') (h' : relation_structure U V S' S'') :
    relation_structure U (V ∘ f) S S'' := ⟨h.left, h'.right, fun φ => c.isom.coupling_composition (h.holds_for_small_eta φ) (h'.holds_for_small_eta φ)⟩

theorem approximation_inf_map (surj_onto_image : ∀ Y' ∈ T.C ι, ∃ Y, relation_structure U V Y Y') (t : Matrix κ ι ℤ)
    (h : relation_structure U V S S')
    (h' : relation_structure U V B B') : relation_structure U V (S ⊓ B.preimage_2 t) (S' ⊓ B'.preimage_2 t) := by
  obtain ⟨Y', hY⟩ := c.exists_approximation_of_cell (T.inf_map_2 t S h.left B h'.left)
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := surj_onto_image _ (T.inf_map_2 t S' h.right B' h'.right)
  suffices e : Y' = S' ⊓ B'.preimage_2 t by rwa [← e]
  refine le_antisymm (le_inf ((c.iff_not_succ hY h).2 inf_le_left) (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1
    ((c.iff_not_succ (c.approximation_map_matrix t hY) h').2 (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.2 inf_le_right)))) ?_
  refine (c.iff_not_succ one_point_weighted_sum_probabilistic_independence_bounds hY).2 (le_inf ((c.iff_not_succ one_point_weighted_sum_probabilistic_independence_bounds h).1 inf_le_left) (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 ?_))
  exact (c.iff_not_succ (c.approximation_map_matrix t one_point_weighted_sum_probabilistic_independence_bounds) h').1 (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.2 inf_le_right)

open Classical in
def primrec_fst_of_tuple (S : T.Sub ι) : T.Sub ι := if h : S ∈ T.C ι then (c.exists_approximation_of_cell h).choose else S

theorem approximation_via_canonical_map (hS : S ∈ T.C ι) : relation_structure U V S (c.primrec_fst_of_tuple S) := by
  unfold symmetry_data_matrix_quadratic_forms_2.primrec_fst_of_tuple; simp only [hS, ↓reduceDIte]; exact (c.exists_approximation_of_cell hS).choose_spec

theorem canonical_choice_unique (h : relation_structure U V S S') : c.primrec_fst_of_tuple S = S' := c.lift_ae_eq_implies_eq (c.approximation_via_canonical_map h.left) h
end symmetry_data_matrix_quadratic_forms_2

end entropy_decomposition_determinant.shift_dilation_lattice_ops
