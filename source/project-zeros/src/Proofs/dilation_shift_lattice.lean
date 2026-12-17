module
public import Proofs.empty_module_placeholder_3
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
  T.pointwise_bound ι (T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.eval_membership_and_bound hU e)

theorem shift_maps_into_level_set (φ : ℝ) (hS : S ∈ T.C ι) : T.shift_join φ S ∈ T.L ι := T.sup_power_mem φ S hS

theorem dilation_idempotent {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.shift_join φ (T.shift_join φ' S) = T.shift_join φ S := by
  unfold ring_like_structure_on_relation.shift_join; rw [sup_assoc, sup_eq_right.2 (antitone_in_time h pow_in_class)]

theorem dilation_distributes_over_sup (φ : ℝ) (S X : T.Sub ι) : T.shift_join φ (S ⊔ X) = T.shift_join φ S ⊔ T.shift_join φ X := by
  unfold ring_like_structure_on_relation.shift_join; exact sup_sup_distrib_right _ _ _

theorem shift_map_decompose (φ : ℝ) (t : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.shift_join φ (S.map t) = (T.shift_join φ S).map t ⊔ T.power_2 φ (T.o.pow κ) := by
  have hle : (T.power_2 φ (T.o.pow ι)).map t ≤ T.power_2 φ (T.o.pow κ) := by
    rw [translate_pow_commutes φ o_in_unit_class, translate_pow_commutes φ o_in_unit_class]; exact matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_le_pow_interval_module_maps t _
  unfold ring_like_structure_on_relation.shift_join; rw [matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity, sup_assoc, sup_eq_right.2 hle]

theorem dilation_commutes_with_quotient (φ : ℝ) (S : T.Sub ι) (B : T.Sub κ) : T.shift_join φ (S.sum_submodule B) =
    (T.shift_join φ S).sum_submodule (T.shift_join φ B) := by
  unfold ring_like_structure_on_relation.shift_join; rw [matroid_structure_entropy_decomposition_determinant_4.Sub.tensor_sup_distrib, matroid_structure_entropy_decomposition_determinant_4.Sub.pow_sum_decomp, translate_preserves_operation φ pow_in_class pow_in_class]

theorem dilation_shift_commutation (φ t : ℝ) (hS : S ∈ T.C ι) : T.shift_join φ (T.power_2 t S) = T.power_2 t (T.shift_join (φ - t) S) :=
    T.join_shift t φ S hS

theorem limit_of_eval_in_lattice (hU : ∀ a, U a ∈ T.L Unit) {e : ℕ → FullRankSubmoduleExpression ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) : S ∈ T.L ι :=
        T.closed _ S (fun n => T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.eval_membership_and_bound hU (e n)) (submodule_emetric_space.tendsto_iff_edist_tendsto_zero_submodule_emetric_space_3.1 h)

theorem lattice_mem_generated_set (gen : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.span_relation_cone_pairing_decomposition U) (hS : S ∈ T.L ι) : S ∈ epsilon_closure (M := T.tostrict_complete_distance) U ι := by
  have h : ∀ n : ℕ, ∃ e : FullRankSubmoduleExpression ℤ A ι, T.rel S (e.eval U) + T.rel (e.eval U) S < (n : ℝ≥0∞)⁻¹ :=
    fun n => gen.2 ι S hS _ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  choose e he using h
  refine FullRankSubmoduleExpression.single_limit_set_seq_characterization.2 ⟨e, submodule_emetric_space.tendsto_iff_edist_tendsto_zero_submodule_emetric_space_3.2 ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero
    (fun _ => zero_le) fun n => ?_
  rw [add_comm]; exact (he n).le

theorem eval_shift_commutation (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) (e : FullRankSubmoduleExpression ℤ A ι) :
    (e.eval fun a => T.power_2 t (U a)) = T.power_2 t (e.eval U) := by
  induction e with
  | gen a => rfl
  | sum_submodule e e' ih ih' =>
    simp only [FullRankSubmoduleExpression.eval]; rw [ih, ih', translate_preserves_operation t (eval_mem_closure hU e) (eval_mem_closure hU e')]
  | map g _ e ih => simp only [FullRankSubmoduleExpression.eval]; rw [ih, map_commutes_shift_lift_convexity t g (eval_mem_closure hU e)]
  | mixed_transform g e e' ih ih' =>
    simp only [FullRankSubmoduleExpression.eval]; rw [ih, ih', translate_inf_matrix_action t g (eval_mem_closure hU e) (eval_mem_closure hU e')]

theorem tendsto_eval_shift (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) {e : ℕ → FullRankSubmoduleExpression ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) :
    Tendsto (fun n => (e n).eval fun a => T.power_2 t (U a)) atTop (𝓝 (T.power_2 t S)) := by
  have hS := T.pointwise_bound ι (limit_of_eval_in_lattice hU h)
  refine (?_ : Tendsto (fun n => T.power_2 t ((e n).eval U)) atTop _).congr
      fun n => (eval_shift_commutation hU t (e n)).symm
  rw [submodule_emetric_space.tendsto_iff_edist_tendsto_zero_submodule_emetric_space_3] at h ⊢
  refine h.congr fun n => ?_
  rw [rel_scaled_by_t t (eval_mem_closure hU _) hS, rel_scaled_by_t t hS (eval_mem_closure hU _)]

variable (U V) in
structure isomorphism_data_shift_dilation_lattice_ops : Prop where
  gen : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.span_relation_cone_pairing_decomposition U
  mem : ∀ a, V a ∈ T.L Unit
  isom : pair_mapping_coupling (M := T.tostrict_complete_distance) U V
  base : ∃ a, U a = T.o ∧ V a = T.o
  shift : ∀ t a, ∃ a', U a' = T.power_2 t (U a) ∧ V a' = T.power_2 t (V a)

namespace isomorphism_data_shift_dilation_lattice_ops
variable (c : isomorphism_data_shift_dilation_lattice_ops U V)
include c

theorem exists_related_element (hS : S ∈ T.L ι) : ∃ S' ∈ T.L ι, (S, S') ∈ unit_graph_submodule (M := T.tostrict_complete_distance) U V ι := by
  obtain ⟨S', h⟩ := c.isom.exists_related_element (lattice_mem_generated_set c.gen hS)
  obtain ⟨e, -, he⟩ := limit_set_seq_characterization.1 h
  exact ⟨S', limit_of_eval_in_lattice c.mem he, h⟩

theorem pair_of_powers_in_relation : (T.o.pow ι, T.o.pow ι) ∈ unit_graph_submodule (M := T.tostrict_complete_distance) U V ι := by
  obtain ⟨a, hU, hV⟩ := c.base
  have h := pow_pair_in_limit_set (M := T.tostrict_complete_distance) (U := U) (V := V) (ι := ι) a
  rwa [hU, hV] at h

theorem relation_closed_under_shift (t : ℝ) (h : (S, S') ∈ unit_graph_submodule (M := T.tostrict_complete_distance) U V ι) :
    (T.power_2 t S, T.power_2 t S') ∈ unit_graph_submodule (M := T.tostrict_complete_distance) U V ι := by
  obtain ⟨e, hU, hV⟩ := limit_set_seq_characterization.1 h
  choose f hfU h_f_property using fun a => c.shift t a
  have C_eps_plus_T_pow_plus_r2_term_plus_exp : U ∘ f = fun a => T.power_2 t (U a) := funext hfU
  have eval_at_point_derivation_wronskian_galois_invariance : V ∘ f = fun a => T.power_2 t (V a) := funext h_f_property
  refine limit_set_seq_characterization.2 ⟨fun n => (e n).expr_map f, ?_, ?_⟩
  · simp only [FullRankSubmoduleExpression.eval_composition, C_eps_plus_T_pow_plus_r2_term_plus_exp]; exact tendsto_eval_shift c.gen.1 t hU
  · simp only [FullRankSubmoduleExpression.eval_composition, eval_at_point_derivation_wronskian_galois_invariance]; exact tendsto_eval_shift c.mem t hV

theorem relation_closed_under_dilation (φ : ℝ) (h : (S, S') ∈ unit_graph_submodule (M := T.tostrict_complete_distance) U V ι) :
    (T.shift_join φ S, T.shift_join φ S') ∈ unit_graph_submodule (M := T.tostrict_complete_distance) U V ι :=
        limit_set_sup h (c.relation_closed_under_shift φ c.pair_of_powers_in_relation)
end isomorphism_data_shift_dilation_lattice_ops

variable (U V) in
structure submodule_correspondence (S S' : T.Sub ι) : Prop where
  left : S ∈ T.C ι
  right : S' ∈ T.C ι
  shift_join : ∀ φ, (T.shift_join φ S, T.shift_join φ S') ∈ unit_graph_submodule (M := T.tostrict_complete_distance) U V ι

namespace submodule_correspondence

theorem norm_self_le (gen : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.span_relation_cone_pairing_decomposition U) (hS : S ∈ T.C ι) : submodule_correspondence U U S S :=
    ⟨hS, hS, fun φ => lattice_mem_generated_set gen (shift_maps_into_level_set φ hS)⟩

theorem sup_2 (h : submodule_correspondence U V S S') (h' : submodule_correspondence U V X X') : submodule_correspondence U V (S ⊔ X) (S' ⊔ X') :=
    ⟨(T.C ι).sup_mem h.left h'.left, (T.C ι).sup_mem h.right h'.right, fun φ => by
  rw [dilation_distributes_over_sup, dilation_distributes_over_sup]; exact limit_set_sup (h.shift_join φ) (h'.shift_join φ)⟩

theorem sum_submodule (h : submodule_correspondence U V S S') (h' : submodule_correspondence U V B B') : submodule_correspondence U V (S.sum_submodule B) (S'.sum_submodule B') :=
    ⟨T.sum_submodule_mem_2 _ h.left _ h'.left, T.sum_submodule_mem_2 _ h.right _ h'.right, fun φ => by
  rw [dilation_commutes_with_quotient, dilation_commutes_with_quotient]; exact limit_set_sum (h.shift_join φ) (h'.shift_join φ)⟩
end submodule_correspondence

namespace isomorphism_data_shift_dilation_lattice_ops
variable (c : isomorphism_data_shift_dilation_lattice_ops U V)
include c

theorem refl_pair_implies_approximation (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : (S, S') ∈ unit_graph_submodule (M := T.tostrict_complete_distance) U V ι) :
    submodule_correspondence U V S S' := ⟨hS, hS', fun φ => c.relation_closed_under_dilation φ h⟩

theorem approximation_of_maps (a : A) : submodule_correspondence U V (U a) (V a) :=
    c.refl_pair_implies_approximation (T.pointwise_bound Unit (c.gen.1 a)) (T.pointwise_bound Unit (c.mem a))
    (eval_pair_in_limit_set (M := T.tostrict_complete_distance) (FullRankSubmoduleExpression.gen a : FullRankSubmoduleExpression ℤ A Unit))

theorem corresponds_pow : submodule_correspondence U V (T.o.pow ι) (T.o.pow ι) :=
    c.refl_pair_implies_approximation pow_in_class pow_in_class c.pair_of_powers_in_relation

theorem exists_approximation_of_cell (hS : S ∈ T.C ι) : ∃ S', submodule_correspondence U V S S' := by
  choose W det_bound h_first_5 using fun n : ℕ => c.exists_related_element (shift_maps_into_level_set n hS)
  have step : ∀ n : ℕ, W n = W (n + 1) ⊔ T.power_2 n (T.o.pow ι) := fun n => by
    have h := c.relation_closed_under_dilation (n : ℝ) (h_first_5 (n + 1))
    rw [dilation_idempotent (Nat.cast_le.2 n.le_succ)] at h
    exact c.isom.unique_2 (h_first_5 n) h
  obtain ⟨S', hS', hlim⟩ := T.limit W det_bound step
  refine ⟨S', hS, hS', fun φ => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge φ
  have h := c.relation_closed_under_dilation φ (h_first_5 n)
  rwa [← hlim n, show S' ⊔ T.power_2 n (T.o.pow ι) = T.shift_join n S' from rfl, dilation_idempotent hn, dilation_idempotent hn] at h

theorem rel_scaled_via_approx (h : submodule_correspondence U V S S') (h' : submodule_correspondence U V X X') : T.rel S' X' = T.rel S X := by
  rw [T.rel_pow_join_formula S h.left X h'.left, T.rel_pow_join_formula S' h.right X' h'.right]
  refine iSup_congr fun n => ?_
  have e := c.isom.rel_scaled_via_approx (limit_set_sup (h.shift_join n) (h'.shift_join n)) (h'.shift_join n)
  rw [← dilation_distributes_over_sup, ← dilation_distributes_over_sup] at e
  exact e

theorem phi_app_le_iff (h : submodule_correspondence U V S S') (h' : submodule_correspondence U V X X') : S' ≤ X' ↔ S ≤ X := by
  have e := c.rel_scaled_via_approx h h'
  exact ⟨fun hle => T.strict (by rw [← e]; exact T.rel_zero_of_le hle),
    fun hle => T.strict (by rw [e]; exact T.rel_zero_of_le hle)⟩

theorem unique_2 (h : submodule_correspondence U V S S') (h' : submodule_correspondence U V S X') : S' = X' :=
    le_antisymm ((c.phi_app_le_iff h h').2 le_rfl) ((c.phi_app_le_iff h' h).2 le_rfl)

theorem approximation_map_matrix (t : Matrix κ ι ℤ) (h : submodule_correspondence U V S S') : submodule_correspondence U V (S.map t) (S'.map t) :=
    ⟨T.map_preserves t S h.left, T.map_preserves t S' h.right, fun φ => by
  rw [shift_map_decompose, shift_map_decompose]; exact limit_set_sup_map t (h.shift_join φ) (c.relation_closed_under_shift φ c.pair_of_powers_in_relation)⟩

theorem approximation_scalar_mult_isomorphism_relation_approximation (t : ℝ) (h : submodule_correspondence U V S S') : submodule_correspondence U V (T.power_2 t S) (T.power_2 t S') :=
    ⟨T.power_in_span_2 t S h.left, T.power_in_span_2 t S' h.right, fun φ => by
  rw [dilation_shift_commutation φ t h.left, dilation_shift_commutation φ t h.right]; exact c.relation_closed_under_shift t (h.shift_join (φ - t))⟩

theorem relation_compose_substitution {f : A → A} {S'' : T.Sub ι} (h : submodule_correspondence U (U ∘ f) S S') (h' : submodule_correspondence U V S' S'') :
    submodule_correspondence U (V ∘ f) S S'' := ⟨h.left, h'.right, fun φ => c.isom.coupling_composition (h.shift_join φ) (h'.shift_join φ)⟩

theorem approximation_inf_map (curry_factorizes_through_a : ∀ Y' ∈ T.C ι, ∃ Y, submodule_correspondence U V Y Y') (t : Matrix κ ι ℤ)
    (h : submodule_correspondence U V S S')
    (h' : submodule_correspondence U V B B') : submodule_correspondence U V (S ⊓ B.preimage_2 t) (S' ⊓ B'.preimage_2 t) := by
  obtain ⟨Y', hY⟩ := c.exists_approximation_of_cell (T.inf_map_2 t S h.left B h'.left)
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := curry_factorizes_through_a _ (T.inf_map_2 t S' h.right B' h'.right)
  suffices e : Y' = S' ⊓ B'.preimage_2 t by rwa [← e]
  refine le_antisymm (le_inf ((c.phi_app_le_iff hY h).2 inf_le_left) (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1
    ((c.phi_app_le_iff (c.approximation_map_matrix t hY) h').2 (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.2 inf_le_right)))) ?_
  refine (c.phi_app_le_iff one_point_weighted_sum_probabilistic_independence_bounds hY).2 (le_inf ((c.phi_app_le_iff one_point_weighted_sum_probabilistic_independence_bounds h).1 inf_le_left) (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 ?_))
  exact (c.phi_app_le_iff (c.approximation_map_matrix t one_point_weighted_sum_probabilistic_independence_bounds) h').1 (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.2 inf_le_right)

open Classical in
def canonical_choice (S : T.Sub ι) : T.Sub ι := if h : S ∈ T.C ι then (c.exists_approximation_of_cell h).choose else S

theorem approximation_via_canonical_map (hS : S ∈ T.C ι) : submodule_correspondence U V S (c.canonical_choice S) := by
  unfold isomorphism_data_shift_dilation_lattice_ops.canonical_choice; simp only [hS, ↓reduceDIte]; exact (c.exists_approximation_of_cell hS).choose_spec

theorem canonical_choice_unique (h : submodule_correspondence U V S S') : c.canonical_choice S = S' := c.unique_2 (c.approximation_via_canonical_map h.left) h
end isomorphism_data_shift_dilation_lattice_ops

end entropy_decomposition_determinant.shift_dilation_lattice_ops
