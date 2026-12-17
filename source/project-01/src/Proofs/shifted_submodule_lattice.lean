module

public import Proofs.empty_module_placeholder_6
public import Proofs.joint_limit_evaluation

@[expose] public section

open Filter Topology
open scoped ENNReal entropy_decomposition_determinant.submodule_emetric_space
noncomputable section
namespace entropy_decomposition_determinant.shift_dilation_lattice_ops
open ring_like_structure_on_relation FullRankSubmoduleExpression

variable {T : ring_like_structure_on_relation} {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ] {U V : A → T.Sub Unit}
  {S S' X X' : T.Sub ι} {B B' : T.Sub κ}

theorem shift_maps_into_level_set (φ : ℝ) (hS : S ∈ T.C ι) : T.shift_join φ S ∈ T.L ι := T.sup_power_mem φ S hS

theorem shift_idempotent_monotone {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.shift_join φ (T.shift_join φ' S) = T.shift_join φ S := by
  rw [shift_join, shift_join, shift_join, sup_assoc, sup_eq_right.2 (shift_antitone_in_t h pow_in_class)]

theorem shift_distributes_over_sup (φ : ℝ) (S X : T.Sub ι) : T.shift_join φ (S ⊔ X) = T.shift_join φ S ⊔ T.shift_join φ X := sup_sup_distrib_right _ _ _

theorem shift_of_mapped_set (φ : ℝ) (t : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.shift_join φ (S.map t) = (T.shift_join φ S).map t ⊔ T.power_sum_product_bound φ (T.o.pow κ) := by
  have le : (T.power_sum_product_bound φ (T.o.pow ι)).map t ≤ T.power_sum_product_bound φ (T.o.pow κ) := by
    rw [← shift_map_shift_lift_convexity φ t pow_in_class]
    exact (shift_le_iff φ (T.map_preserves t _ pow_in_class) pow_in_class).2 (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_map_le t _)
  rw [shift_join, shift_join, matroid_structure_entropy_decomposition_determinant_2.Sub.map_sup_2, sup_assoc, sup_eq_right.2 le]

theorem shift_commutes_with_shift_dilation_lattice_ops (φ : ℝ) (S : T.Sub ι) (B : T.Sub κ) : T.shift_join φ (S.Sub_sum B) = (T.shift_join φ S).Sub_sum (T.shift_join φ B) := by
  rw [shift_join, shift_join, shift_join, matroid_structure_entropy_decomposition_determinant_2.Sub.residual_sup_sup, matroid_structure_entropy_decomposition_determinant_2.Sub.pow_add_sub, shift_transpose φ pow_in_class pow_in_class]

theorem shift_composition_rule (φ t : ℝ) (hS : S ∈ T.C ι) : T.shift_join φ (T.power_sum_product_bound t S) = T.power_sum_product_bound t (T.shift_join (φ - t) S) := T.shift_sup_decomposition_filtration_submodule_transfer_2 t φ S hS

theorem limit_preserves_lattice_membership (hU : ∀ a, U a ∈ T.L Unit) {e : ℕ → FullRankSubmoduleExpression ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) : S ∈ T.L ι :=
  T.closed _ S (fun n => T.tonorm_structure_entropy_decomposition_determinant.holds_for_eval_mem hU (e n)) (submodule_emetric_space.tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2.1 h)

theorem generator_implies_membership (gen : T.tonorm_structure_entropy_decomposition_determinant.field_data U) (hS : S ∈ T.L ι) : S ∈ epsilon_closure (M := T.tostrict_complete_distance) U ι := by
  choose e he using fun n : ℕ => gen.2 ι S hS (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  refine limit_set_via_sequences.2 ⟨e, submodule_emetric_space.tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2.2 ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
    (fun _ => zero_le) fun n => (add_comm _ _).trans_le (he n).le

theorem shift_commutes_with_eval (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) (e : FullRankSubmoduleExpression ℤ A ι) :
    (e.eval fun a => T.power_sum_product_bound t (U a)) = T.power_sum_product_bound t (e.eval U) := by
  have mem : ∀ {ι : Type} [Fintype ι] (e : FullRankSubmoduleExpression ℤ A ι), e.eval U ∈ T.C ι := fun e =>
    T.pointwise_bound _ (T.tonorm_structure_entropy_decomposition_determinant.holds_for_eval_mem hU e)
  induction e with
  | gen a => rfl
  | Sub_sum e e' ih ih' => rw [eval, eval, ih, ih', shift_transpose t (mem e) (mem e')]
  | map p _ e ih => rw [eval, eval, ih, shift_map_shift_lift_convexity t p (mem e)]
  | mixed_transform p e e' ih ih' => rw [eval, eval, ih, ih', shift_inf_comap_shift_lift_convexity t p (mem e) (mem e')]

theorem eval_tendsto_shift (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) {e : ℕ → FullRankSubmoduleExpression ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) :
    Tendsto (fun n => (e n).eval fun a => T.power_sum_product_bound t (U a)) atTop (𝓝 (T.power_sum_product_bound t S)) := by
  have hS := T.pointwise_bound _ (limit_preserves_lattice_membership hU h)
  refine submodule_emetric_space.tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2.2 ((submodule_emetric_space.tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2.1 h).congr fun n => ?_)
  have he := T.pointwise_bound _ (T.tonorm_structure_entropy_decomposition_determinant.holds_for_eval_mem hU (e n))
  rw [shift_commutes_with_eval hU, rel_scaled_by_t t he hS, rel_scaled_by_t t hS he]

variable (U V) in
structure symmetry_data_matrix_quadratic_forms_2 : Prop where
  gen : T.tonorm_structure_entropy_decomposition_determinant.field_data U
  mem : ∀ a, V a ∈ T.L Unit
  isom : pair_mapping_coupling (M := T.tostrict_complete_distance) U V
  base : ∃ a, U a = T.o ∧ V a = T.o
  shift : ∀ t a, ∃ a', U a' = T.power_sum_product_bound t (U a) ∧ V a' = T.power_sum_product_bound t (V a)

namespace symmetry_data_matrix_quadratic_forms_2
variable (c : symmetry_data_matrix_quadratic_forms_2 U V)
include c

theorem exists_related_element (hS : S ∈ T.L ι) : ∃ S' ∈ T.L ι, (S, S') ∈ unit_graph_submodule (M := T.tostrict_complete_distance) U V ι := by
  obtain ⟨S', h⟩ := c.isom.exists_related_element (generator_implies_membership c.gen hS)
  obtain ⟨e, -, he⟩ := joint_limit_via_sequences.1 h
  exact ⟨S', limit_preserves_lattice_membership c.mem he, h⟩

theorem base_point_related : (T.o.pow ι, T.o.pow ι) ∈ unit_graph_submodule (M := T.tostrict_complete_distance) U V ι := by
  obtain ⟨a, h, h'⟩ := c.base
  simpa only [h, h'] using pow_pair_in_joint_limit (M := T.tostrict_complete_distance) (ι := ι) (U := U) (V := V) a

theorem relation_shift_invariant (t : ℝ) (h : (S, S') ∈ unit_graph_submodule (M := T.tostrict_complete_distance) U V ι) :
    (T.power_sum_product_bound t S, T.power_sum_product_bound t S') ∈ unit_graph_submodule (M := T.tostrict_complete_distance) U V ι := by
  choose σ hU hV using c.shift t
  obtain ⟨e, h₁, h₂⟩ := joint_limit_via_sequences.1 h
  refine joint_limit_via_sequences.2 ⟨fun n => (e n).expr_map σ, ?_, ?_⟩
  · simpa only [expr_map_eval_commute, Function.comp_def, hU] using eval_tendsto_shift c.gen.1 t h₁
  · simpa only [expr_map_eval_commute, Function.comp_def, hV] using eval_tendsto_shift c.mem t h₂

theorem relation_rotation_invariant (φ : ℝ) (h : (S, S') ∈ unit_graph_submodule (M := T.tostrict_complete_distance) U V ι) :
    (T.shift_join φ S, T.shift_join φ S') ∈ unit_graph_submodule (M := T.tostrict_complete_distance) U V ι := joint_limit_sup h (c.relation_shift_invariant φ c.base_point_related)
end symmetry_data_matrix_quadratic_forms_2

variable (U V) in
structure relation_structure (S S' : T.Sub ι) : Prop where
  left : S ∈ T.C ι
  right : S' ∈ T.C ι
  shift_join : ∀ φ, (T.shift_join φ S, T.shift_join φ S') ∈ unit_graph_submodule (M := T.tostrict_complete_distance) U V ι

namespace relation_structure

theorem Le_refl (gen : T.tonorm_structure_entropy_decomposition_determinant.field_data U) (hS : S ∈ T.C ι) : relation_structure U U S S :=
  ⟨hS, hS, fun φ => generator_implies_membership gen (shift_maps_into_level_set φ hS)⟩

theorem sup_2 (h : relation_structure U V S S') (h' : relation_structure U V X X') : relation_structure U V (S ⊔ X) (S' ⊔ X') :=
  ⟨(T.C ι).sup_mem h.left h'.left, (T.C ι).sup_mem h.right h'.right, fun φ => by
    rw [shift_distributes_over_sup, shift_distributes_over_sup]
    exact joint_limit_sup (h.shift_join φ) (h'.shift_join φ)⟩

theorem Sub_sum (h : relation_structure U V S S') (h' : relation_structure U V B B') : relation_structure U V (S.Sub_sum B) (S'.Sub_sum B') :=
  ⟨T.sum_submodule_mem_2 _ h.left _ h'.left, T.sum_submodule_mem_2 _ h.right _ h'.right, fun φ => by
    rw [shift_commutes_with_shift_dilation_lattice_ops, shift_commutes_with_shift_dilation_lattice_ops]
    exact joint_limit_sum (h.shift_join φ) (h'.shift_join φ)⟩
end relation_structure

namespace symmetry_data_matrix_quadratic_forms_2
variable (c : symmetry_data_matrix_quadratic_forms_2 U V)
include c

theorem relation_implies_correlated (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : (S, S') ∈ unit_graph_submodule (M := T.tostrict_complete_distance) U V ι) :
    relation_structure U V S S' := ⟨hS, hS', fun φ => c.relation_rotation_invariant φ h⟩

theorem generators_correlated (a : A) : relation_structure U V (U a) (V a) :=
  c.relation_implies_correlated (T.pointwise_bound _ (c.gen.1 a)) (T.pointwise_bound _ (c.mem a)) (eval_pair_in_joint_limit (.gen a))

theorem corresponds_pow : relation_structure U V (T.o.pow ι) (T.o.pow ι) := c.relation_implies_correlated pow_in_class pow_in_class c.base_point_related

theorem exists_correlated_partner (hS : S ∈ T.C ι) : ∃ S', relation_structure U V S S' := by
  choose W mem hW using fun n : ℕ => c.exists_related_element (shift_maps_into_level_set n hS)
  obtain ⟨S', hS', e⟩ := T.limit W mem fun n => by
    have h := c.relation_rotation_invariant n (hW (n + 1))
    rw [shift_idempotent_monotone (Nat.cast_le.2 n.le_succ)] at h
    exact c.isom.unique_2 (hW n) h
  refine ⟨S', hS, hS', fun φ => ?_⟩
  have h := c.relation_rotation_invariant φ (hW ⌈φ⌉₊)
  rwa [← e, ← shift_join, shift_idempotent_monotone (Nat.le_ceil φ), shift_idempotent_monotone (Nat.le_ceil φ)] at h

theorem rel_scaled_via_approx (h : relation_structure U V S S') (h' : relation_structure U V X X') : T.rel S' X' = T.rel S X :=
  tendsto_nhds_unique (rel_tendsto_under_translation h.right h'.right)
    ((rel_tendsto_under_translation h.left h'.left).congr fun φ => (c.isom.rel_scaled_via_approx (h.shift_join φ) (h'.shift_join φ)).symm)

theorem top_le_preimage_iff_mem (h : relation_structure U V S S') (h' : relation_structure U V X X') : S' ≤ X' ↔ S ≤ X :=
  ⟨fun le => T.strict (c.rel_scaled_via_approx h h' ▸ T.rel_eq_zero_of_le_modular_lattice_metric le), fun le => T.strict (c.rel_scaled_via_approx h h' ▸ T.rel_eq_zero_of_le_modular_lattice_metric le)⟩

theorem unique_2 (h : relation_structure U V S S') (h' : relation_structure U V S X') : S' = X' :=
  le_antisymm ((c.top_le_preimage_iff_mem h h').2 le_rfl) ((c.top_le_preimage_iff_mem h' h).2 le_rfl)

theorem relation_map_matrix (t : Matrix κ ι ℤ) (h : relation_structure U V S S') : relation_structure U V (S.map t) (S'.map t) :=
  ⟨T.map_preserves t _ h.left, T.map_preserves t _ h.right, fun φ => by
    rw [shift_of_mapped_set, shift_of_mapped_set]
    exact joint_limit_sup_matrix t (h.shift_join φ) (c.relation_shift_invariant φ c.base_point_related)⟩

theorem relation_preserved_under_T_op (t : ℝ) (h : relation_structure U V S S') : relation_structure U V (T.power_sum_product_bound t S) (T.power_sum_product_bound t S') :=
  ⟨T.power_in_span t _ h.left, T.power_in_span t _ h.right, fun φ => by
    rw [shift_composition_rule φ t h.left, shift_composition_rule φ t h.right]
    exact c.relation_shift_invariant t (h.shift_join _)⟩

theorem relation_compose_substitution {f : A → A} {S'' : T.Sub ι} (h : relation_structure U (U ∘ f) S S') (h' : relation_structure U V S' S'') :
    relation_structure U (V ∘ f) S S'' := ⟨h.left, h'.right, fun φ => c.isom.composition_of_pair_mappings (h.shift_join φ) (h'.shift_join φ)⟩

theorem relation_inf_preservation (mvpoly_eq_sum_monomials_from_support : ∀ Y' ∈ T.C ι, ∃ Y, relation_structure U V Y Y') (t : Matrix κ ι ℤ) (h : relation_structure U V S S')
    (h' : relation_structure U V B B') : relation_structure U V (S ⊓ B.reindex_T t) (S' ⊓ B'.reindex_T t) := by
  have key : ∀ {Y Y' : T.Sub ι}, relation_structure U V Y Y' → (Y' ≤ S' ⊓ B'.reindex_T t ↔ Y ≤ S ⊓ B.reindex_T t) := fun hY => by
    rw [le_inf_iff, le_inf_iff, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap, c.top_le_preimage_iff_mem hY h,
      c.top_le_preimage_iff_mem (c.relation_map_matrix t hY) h']
  obtain ⟨Y, hY⟩ := mvpoly_eq_sum_monomials_from_support _ (T.inf_map_2 t _ h.right _ h'.right)
  obtain ⟨Z', morphism_evaluation_at_points⟩ := c.exists_correlated_partner (T.inf_map_2 t _ h.left _ h'.left)
  rwa [← le_antisymm ((key hY).1 le_rfl) ((c.top_le_preimage_iff_mem morphism_evaluation_at_points hY).1 ((key morphism_evaluation_at_points).2 le_rfl))]

open Classical in
def primrec_fst_of_tuple (S : T.Sub ι) : T.Sub ι := if h : S ∈ T.C ι then (c.exists_correlated_partner h).choose else S

theorem canonical_choice_related (hS : S ∈ T.C ι) : relation_structure U V S (c.primrec_fst_of_tuple S) := by
  rw [primrec_fst_of_tuple, dite_eq_left hS]
  exact (c.exists_correlated_partner hS).choose_spec

theorem canonical_choice_unique (h : relation_structure U V S S') : c.primrec_fst_of_tuple S = S' := c.unique_2 (c.canonical_choice_related h.left) h
end symmetry_data_matrix_quadratic_forms_2

end entropy_decomposition_determinant.shift_dilation_lattice_ops
