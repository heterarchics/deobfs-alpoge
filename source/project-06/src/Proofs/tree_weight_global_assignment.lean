module

public import Proofs.entropy_partition_decomposition
public import Proofs.flat_value_linear_constraints

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : mesh_data B} (t : data_structure_indexed_norm_entropy_fiber D Z W) (T : good_tuple_structure_truncated_gauge_approximation B Z W V X) (T₀ : good_tuple_structure_truncated_gauge_approximation B Z₀ W₀ V X₀) (s : B → Finset Z₀)

variable (Z₀ W₀) in
abbrev node_data_type : Type := W₀ × (Z₀ → t.sum_type_with_bool_pair) × Option Z₀

def pt_indicator_option (D : mesh_data B) (b : B) (ι : Z₀) : Option Z₀ := if D.pt b = true then some ι else none

variable (Z₀ W₀) in
def node_finite_set (b : B) : Finset (node_data_type Z₀ W₀ t) := univ ×ˢ univ ×ˢ if D.pt b = true then univ else {none}

def tree_weight_function : (∀ p, sum_type_family (fun v => X v × X₀ v) (fun _ : D.A => node_data_type Z₀ W₀ t) p) → ℚ :=
  ((T.add_params T₀).weighted_sum_constrain D.node (node_finite_set Z₀ W₀ t)).weighted_sum_eval_weighted_sum_operations (fun b z => (t.u b (z.2.2.1 z.1.2) z.1.1, z.2.1))
    fun b z => t.θ b (z.2.2.1 z.1.2) z.1.1 * is_unit_of_is_unit_submodule (z.1.2 ∈ s b) * is_unit_of_is_unit_submodule (z.2.2.2 = pt_indicator_option D b z.1.2)

variable (X X₀ Z₀ W₀) in
abbrev global_assignment_type : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (B → Z₀ → t.sum_type_with_bool_pair)

def extract_node_data (h : global_assignment_type Z₀ W₀ X X₀ t) (b : B) : node_data_type Z₀ W₀ t := (h.1.2.2 b, h.2 b, pt_indicator_option D b (h.1.2.1 b))

def global_weight_product (h : global_assignment_type Z₀ W₀ X X₀ t) : ℚ :=
  is_unit_of_is_unit_submodule (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    tensor_eval t T (fun b => h.2 b (h.1.2.1 b)) fun v => (h.1.1 v).1)

def path_consistency_check : ∀ p, global_assignment_type Z₀ W₀ X X₀ t → sum_type_family (fun v => X v × X₀ v) (fun _ : Q D => node_data_type Z₀ W₀ t) p → ℚ
  | .inl v, h, x => is_unit_of_is_unit_submodule (x = h.1.1 v)
  | .inr q, h, x => is_unit_of_is_unit_submodule (q.isLeft → x = extract_node_data t h (Q_to_B D q))

def sum_coproduct_restriction {Y : V → Type} {M : Type} : ∀ p : V ⊕ D.A,
    sum_type_family Y (fun _ : Q D => M) (Sum.map id Sum.inl p) → sum_type_family Y (fun _ : D.A => M) p
  | .inl _, x => x
  | .inr _, x => x

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem tree_sum_decomposition_weighted_sum_evaluation {A M : Type} (node : A → B) (graded_module_and_diophantine_approximation : B → Finset M) (z : B → Z × M) (w : B → W)
    (x : ∀ p, sum_type_family X (fun _ : A => M) p) : T.weighted_sum_constrain node graded_module_and_diophantine_approximation z w x =
      is_unit_of_is_unit_submodule ((∀ b, (z b).2 ∈ graded_module_and_diophantine_approximation b) ∧ ∀ a, x (.inr a) = (z (node a)).2) * T (fun b => (z b).1) w fun v => x (.inl v) := by
  rw [good_tuple_structure_truncated_gauge_approximation.weighted_sum_constrain, is_unit_of_is_unit_submodule, ite_mul, one_mul, zero_mul]
  congr

theorem weight_equivalence (x : ∀ p, sum_type_family (fun v => X v × X₀ v) (fun _ : Q D => node_data_type Z₀ W₀ t) p) :
    has_transition (global_weight_product t T T₀ s) (path_consistency_check t) x = tree_weight_function t T T₀ s fun p => sum_coproduct_restriction p (x (Sum.map id Sum.inl p)) := by
  let e : ((B → Z₀) × (B → W₀)) × (B → Z₀ → t.sum_type_with_bool_pair) × (B → Z) → B → (Z × Z₀) × node_data_type Z₀ W₀ t :=
    fun k b => ((k.2.2 b, k.1.1 b), k.1.2 b, k.2.1 b, pt_indicator_option D b (k.1.1 b))
  have he : Function.Injective e := fun k k' h => by
    simp only [e, funext_iff, Prod.ext_iff] at h ⊢
    exact ⟨⟨fun b => (h b).1.2, fun b => (h b).2.1⟩, fun b => (h b).2.2.1, fun b => (h b).1.1⟩
  rw [tree_weight_function, good_tuple_structure_truncated_gauge_approximation.weighted_sum_eval_weighted_sum_operations, ← Fintype.sum_of_injective e he _ _ (fun z hz => ?_) fun _ => rfl]
  · rw [has_transition, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := _ × _),
      Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_]
    · refine sum_congr rfl fun indicator_pair_gaussian_flat_zeta_2 _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun l _ => ?_
      have hmem : ∀ b, (indicator_pair_gaussian_flat_zeta_2.2 b, l b, pt_indicator_option D b (indicator_pair_gaussian_flat_zeta_2.1 b)) ∈ node_finite_set Z₀ W₀ t b := fun b => by
        by_cases hb : D.pt b = true <;> simp [node_finite_set, pt_indicator_option, hb]
      simp only [global_weight_product, tensor_eval, good_tuple_structure_truncated_gauge_approximation.weighted_sum_eval_weighted_sum_operations, Fintype.prod_sum_type, path_consistency_check, prod_ite_eq_ite_all, e, tree_sum_decomposition_weighted_sum_evaluation, good_tuple_structure_truncated_gauge_approximation.add_params, add_params,
        sum_coproduct_restriction, mul_sum, sum_mul, prod_mul_distrib, Sum.map_inl, Sum.map_inr, id]
      refine sum_congr rfl fun z _ => ?_
      have key : (∀ q : Q D, q.isLeft → x (.inr q) = extract_node_data t ((fun v => x (.inl v), indicator_pair_gaussian_flat_zeta_2), l) (Q_to_B D q)) ↔ _ :=
        ⟨fun k => And.intro hmem fun a => k (.inl a) rfl,
          fun k => Sum.forall.2 ⟨fun a _ => k.2 a, fun _ h => nomatch h⟩⟩
      rw [prop_to_field_indicator_iff key]
      simp only [extract_node_data, Q_to_B, Sum.elim_inl, implies_true, prop_to_field_indicator_true]
      ring
    · obtain ⟨v, boolean_component_weight⟩ := Function.ne_iff.1 hξ
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
        mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (indicator_of_false boolean_component_weight.symm))
  · have : ∃ b, (z b).2.2.2 ≠ pt_indicator_option D b (z b).1.2 := by
      by_contra! k
      exact hz ⟨((fun b => (z b).1.2, fun b => (z b).2.1), fun b => (z b).2.2.1, fun b => (z b).1.1),
        funext fun b => by simp only [e, ← k b]⟩
    obtain ⟨b, hb⟩ := this
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ b) (by rw [indicator_of_false hb, mul_zero])) _

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem log_card_bound_weighted_sum_evaluation_2 {b : B} (hb : ¬D.pt b = true) : Real.log (node_finite_set Z₀ W₀ t b).card ≤
    Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.sum_type_with_bool_pair) := by
  have hl : 0 ≤ Fintype.card Z₀ * Real.log (Fintype.card t.sum_type_with_bool_pair) := by
    have := Real.log_natCast_nonneg (Fintype.card t.sum_type_with_bool_pair)
    positivity
  simp only [node_finite_set, hb, card_product, card_univ, Fintype.card_fun, Bool.false_eq_true, ite_false, card_singleton,
    mul_one, Nat.cast_mul, Nat.cast_pow]
  rcases Nat.eq_zero_or_pos (Fintype.card W₀) with h | h
  · simpa [h] using hl
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]

def extract_right_option {Y : V → Type} {M : Type} : ∀ p : V ⊕ Q D, sum_type_family Y (fun _ : Q D => M) p → Option M
  | .inl _, _ => none
  | .inr _, x => some x

def weighted_count_with_constraint (p : V ⊕ Q D) (h : global_assignment_type Z₀ W₀ X X₀ t)
    (x : sum_type_family (fun v => X v × X₀ v) (fun _ : Q D => node_data_type Z₀ W₀ t) p) : ℚ :=
  path_consistency_check t p h x * is_unit_of_is_unit_submodule (∀ b, p ∈ finset_from_predicate V (fun q => Q_to_B D q = b) → extract_right_option p x = some (extract_node_data t h b))

def rule_pair_list (Z₀ V : Type) [Fintype Z₀] [DecidableEq Z₀] [Fintype V] : (V ⊕ Q D → D.J → Z₀ → t.hensel_lift_main) → ℚ :=
  multivariate_eval (fun _ : D.J => Z₀ → t.hensel_lift_main) fun j => finset_from_predicate V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)

def global_assignment_equiv_product : weighted_labeling_data Z₀ W₀ X X₀ t ≃ global_assignment_type Z₀ W₀ X X₀ t × (D.J → Z₀ → t.hensel_lift_main) where
  toFun h := ((h.1, fun b ι => (h.2 ι).1 b), fun j ι => (h.2 ι).2 j)
  invFun h := (h.1.1, fun ι => (fun b => h.1.2 b ι, fun j => h.2 j ι))
  left_inv _ := rfl
  right_inv _ := rfl

theorem main_identity_composition : approximation_data_structure_inner_product_convergence (global_sum t T T₀ s ∅) (add_params (has_transition (global_weight_product t T T₀ s) (weighted_count_with_constraint t)) (rule_pair_list t Z₀ V)) := by
  rw [global_sum, rule_pair_list, multivariate_eval, partition_function_product_rule]
  refine equiv_preserves_partition_function (global_assignment_equiv_product t) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.of_composition_weighted_sum_evaluation_2 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [pointwise_weight, weighted_count_with_constraint, path_consistency_check, is_isometric_embedding, global_assignment_equiv_product]
  refine Loc.loc_via_equivalence_relation (product_equivalence_relation eq_equivalence (indexed_agreement_is_equivalence
      (fun j => finset_from_predicate V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)) (.inr q)))
    (fun h => (extract_node_data t (global_assignment_equiv_product t h).1 (Q_to_B D q), (global_assignment_equiv_product t h).2))
    (fun (y : node_data_type Z₀ W₀ t × (D.J → Z₀ → t.hensel_lift_main)) (x : product_finite_type Z₀ W₀ t) => is_unit_of_is_unit_submodule (q.isLeft → x.1.2 = y.1.1) *
      is_unit_of_is_unit_submodule (representable ∅ q → some x.1.1 = y.1.2.2) *
        is_unit_of_is_unit_submodule (x.2.1 = fun ι => extract_state t q (fun _ => y.1.2.1 ι, fun j => y.2 j ι))) ?_ (fun h _ y => ?_)
    fun h _ x => ?_
  · rintro ⟨μ, m⟩ ⟨μ', m'⟩ ⟨rfl, hm⟩
    rcases q with a | j | j
    · rfl
    · simp only [extract_state, show m j = m' j from hm j (by simp)]
    · simp only [extract_state, show m j = m' j from hm j (by simp)]
  · rw [card_conj, weighted_count_with_constraint, path_consistency_check, ← card_conj]
    congr 1
    refine prop_to_field_indicator_iff ⟨fun k => Option.some.inj (k.2 _ (mem_right_inr_of_predicate.2 rfl)), fun k => ⟨fun _ => k, fun b hb => ?_⟩⟩
    exact mem_right_inr_of_predicate.1 hb ▸ congrArg some k
  · simp only [pointwise_weight, gen, indexed_eval_false t (not_in_empty_hit_set q)]
    congr 2
    · refine prop_to_field_indicator_iff (forall_congr' fun hq => ?_)
      have existence_special_eigenvector : D.pt (Q_to_B D q) = true := (hq.resolve_left (not_in_empty_hit_set q)).2
      simp [extract_node_data, pt_indicator_option, global_assignment_equiv_product, existence_special_eigenvector]
    · rcases q with a | j | j <;> rfl

variable {ε γ₀ Φ : ℝ} (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) (F : Flat) (y : V → euclidean_plane)
include hD

omit [Fintype B] [DecidableEq V] in
theorem left_fiber_nonempty (b : B) : (finset_from_predicate V fun q : Q D => q.isLeft ∧ Q_to_B D q = b).Nonempty :=
  let ⟨a, ha⟩ := hD.surjective_cover b
  ⟨.inr (.inl a), mem_right_inr_of_predicate.2 ⟨rfl, ha⟩⟩

theorem valuation_upper_bound_weighted_sum_evaluation [Fintype W] (hΦ : bounded_entropy_condition F.tovaluation_class_entropy_decomposition_determinant_2 (T.add_params T₀) y D.node D.pos Φ fun b => mean_width (D.node_image b))
    (h0 : global_sum t T T₀ s ∅ ≠ 0) : F.val (mk_valuation_data_entropy_decomposition_determinant (global_sum t T T₀ s ∅) (D.mesh_data_sum_elimination y)) ≤
      Φ + (∑ b, mean_width (D.node_image b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.entropy_weight b := by
  have hsub : ∀ b, (finset_from_predicate V fun q : Q D => q.isLeft ∧ Q_to_B D q = b) ⊆ finset_from_predicate V fun q => Q_to_B D q = b :=
    fun b => subset_of_predicate_implication fun _ h => h.2
  have chi_exists : ∀ b, ∀ u ∈ finset_from_predicate V fun q : Q D => q.isLeft ∧ Q_to_B D q = b, ∀ (h : global_assignment_type Z₀ W₀ X X₀ t) x,
      path_consistency_check t u h x ≠ 0 → extract_right_option u x = some (extract_node_data t h b) := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inl_not_mem_finset v)
    · obtain ⟨hq, rfl⟩ := mem_right_inr_of_predicate.1 hu
      exact congrArg some (indicator_ne_zero_implies_weighted_sum_evaluation_2 hx hq)
  have hres := main_identity_composition t T T₀ s
  have h1 : has_transition (global_weight_product t T T₀ s) (weighted_count_with_constraint t) ≠ 0 := fun h =>
    hres.ne_zero_of_equiv h0 (by rw [h]; exact funext fun _ => zero_mul _)
  have h2 : tree_weight_function t T T₀ s ≠ 0 := fun h => nonzero_constrained_implies_nonzero (left_fiber_nonempty hD) hsub chi_exists h1
    (funext fun x => by rw [weight_equivalence, h]; rfl)
  have v1 : F.val (mk_valuation_data_entropy_decomposition_determinant (tree_weight_function t T T₀ s) (Sum.elim y D.pos)) ≤ _ := hΦ _ _ _ _ h2
  have v2 := F.entropy_factor_bound (Sum.map id Sum.inl) (has_transition (global_weight_product t T T₀ s) (path_consistency_check t)) (tree_weight_function t T T₀ s) (fun _ _ => 1)
    sum_coproduct_restriction (fun x => by rw [weight_equivalence, prod_const_one, one_mul]) (D.mesh_data_sum_elimination y)
  rw [show D.mesh_data_sum_elimination y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from funext fun p => by cases p <;> rfl] at v2
  have v3 : ∑ b, mean_width (D.node_image b) * Real.log (node_finite_set Z₀ W₀ t b).card ≤ ∑ b, mean_width (D.node_image b) *
      (Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.sum_type_with_bool_pair)) := sum_le_sum fun b _ => by
    by_cases hb : D.pt b = true
    · rw [hD.c0_maps_to_zero b hb, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (log_card_bound_weighted_sum_evaluation_2 t hb) (diameter_nonneg_indexed_norm_entropy_fiber (fiber_bounded b))
  have bound_g_by_beta_J := flat_val_bound_with_linear_constraints F (D.mesh_data_sum_elimination y) (global_weight_product t T T₀ s) (fun _ => extract_right_option) (fun b h => some (extract_node_data t h b))
    (left_fiber_nonempty hD) hsub chi_exists
  simp only [image_of_predicate_set_eq, fiber_eq_image_left] at bound_g_by_beta_J
  have height_one_spectrum_at_five := mul_nonpos_of_nonpos_of_nonneg
    (sum_nonpos (s := univ) fun b _ => sub_nonpos.2 (weight_predicate_set_bound_by_fiber (r := fun q => Q_to_B D q = b) hD fun _ h => h))
    (Real.log_natCast_nonneg (Fintype.card (Option (node_data_type Z₀ W₀ t))))
  have v6 : F.val (mk_valuation_data_entropy_decomposition_determinant (rule_pair_list t Z₀ V) (D.mesh_data_sum_elimination y)) =
      Fintype.card Z₀ * ∑ j, D.edge_length j * Real.log (Fintype.card t.hensel_lift_main) := by
    simp only [rule_pair_list, flat_val_entropy_decomposition, image_of_predicate_set_eq, weight_of_inl_inr_pair, Fintype.card_fun, Nat.cast_pow, Real.log_pow, mul_sum,
      mul_left_comm]
  have colon_bound : F.val (mk_valuation_data_entropy_decomposition_determinant (global_sum t T T₀ s ∅) (D.mesh_data_sum_elimination y)) ≤ _ := (F.project_x hres _).trans (F.entropy_subadditive ..)
  change F.val (mk_valuation_data_entropy_decomposition_determinant (has_transition (global_weight_product t T T₀ s) (weighted_count_with_constraint t)) _) ≤ _ at bound_g_by_beta_J
  simp only [← sum_mul] at v3
  simp only [entropy_decomposition_formula_weighted_sum_evaluation, ← sum_mul] at v6 ⊢
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation
