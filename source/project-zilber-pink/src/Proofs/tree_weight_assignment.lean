module

public import Proofs.entropy_partition_identity
public import Proofs.flat_val_bound_factorization

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation_2
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀]
  {D : mesh_data B} (t : data_structure_indexed_norm_entropy_fiber D Z W) (T : compatible_family_truncated_gauge_approximation B Z W V X) (T₀ : compatible_family_truncated_gauge_approximation B Z₀ W₀ V X₀) (s : B → Finset Z₀)

variable (Z₀ W₀) in
abbrev is_good_map : Type := W₀ × (Z₀ → t.good_structure_bundle) × Option Z₀

def pt_indicator_option (D : mesh_data B) (b : B) (ι : Z₀) : Option Z₀ := if D.pt b = true then some ι else none

variable (Z₀ W₀) in
def node_finite_set (b : B) : Finset (is_good_map Z₀ W₀ t) := univ ×ˢ univ ×ˢ if D.pt b = true then univ else {none}

def tree_weight_function : (∀ p, sum_type_family (fun v => X v × X₀ v) (fun _ : D.A => is_good_map Z₀ W₀ t) p) → ℚ :=
  ((T.proj_second_component T₀).weighted_sum_constrain D.node (node_finite_set Z₀ W₀ t)).loc_product_form_transfer (fun b z => (t.u b (z.2.2.1 z.1.2) z.1.1, z.2.1))
    fun b z => t.θ b (z.2.2.1 z.1.2) z.1.1 * lift_equiv (z.1.2 ∈ s b) * lift_equiv (z.2.2.2 = pt_indicator_option D b z.1.2)

variable (X X₀ Z₀ W₀) in
abbrev global_assignment_type : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (B → Z₀ → t.good_structure_bundle)

def extended_ideal_generator (h : global_assignment_type Z₀ W₀ X X₀ t) (b : B) : is_good_map Z₀ W₀ t :=
  (h.1.2.2 b, h.2 b, pt_indicator_option D b (h.1.2.1 b))

def global_weight_product (h : global_assignment_type Z₀ W₀ X X₀ t) : ℚ :=
  lift_equiv (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    tensor_eval t T (fun b => h.2 b (h.1.2.1 b)) fun v => (h.1.1 v).1)

def path_consistency_check : ∀ p, global_assignment_type Z₀ W₀ X X₀ t → sum_type_family (fun v => X v × X₀ v) (fun _ : Q D => is_good_map Z₀ W₀ t) p → ℚ
  | .inl v, h, x => lift_equiv (x = h.1.1 v)
  | .inr q, h, x => lift_equiv (q.isLeft → x = extended_ideal_generator t h (Q_to_B D q))

def sum_coproduct_restriction {Y : V → Type} {M : Type} : ∀ p : V ⊕ D.A,
    sum_type_family Y (fun _ : Q D => M) (Sum.map id Sum.inl p) → sum_type_family Y (fun _ : D.A => M) p
  | .inl _, x => x
  | .inr _, x => x

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem tree_map_decomposition {A M : Type} (node : A → B) (theta_transformation_determinant_condition : B → Finset M) (z : B → Z × M) (w : B → W)
    (x : ∀ p, sum_type_family X (fun _ : A => M) p) : T.weighted_sum_constrain node theta_transformation_determinant_condition z w x =
      lift_equiv ((∀ b, (z b).2 ∈ theta_transformation_determinant_condition b) ∧ ∀ a, x (.inr a) = (z (node a)).2) *
        T (fun b => (z b).1) w fun v => x (.inl v) := by
  simp only [compatible_family_truncated_gauge_approximation.weighted_sum_constrain, lift_equiv]
  split_ifs <;> simp

private theorem triple_in_set_membership (b : B) (w : W₀) (l : Z₀ → t.good_structure_bundle) (ι : Z₀) :
    (w, l, pt_indicator_option D b ι) ∈ node_finite_set Z₀ W₀ t b := by
  unfold node_finite_set pt_indicator_option; split_ifs <;> simp

theorem integral_factorization (x : ∀ p, sum_type_family (fun v => X v × X₀ v) (fun _ : Q D => is_good_map Z₀ W₀ t) p) :
    has_transition (global_weight_product t T T₀ s) (path_consistency_check t) x =
      tree_weight_function t T T₀ s fun p => sum_coproduct_restriction p (x (Sum.map id Sum.inl p)) := by
  rw [tree_weight_function, compatible_family_truncated_gauge_approximation.loc_product_form_transfer]
  refine Eq.trans ?_ (Fintype.sum_of_injective
    (fun (i : (((B → Z₀) × (B → W₀)) × (B → Z₀ → t.good_structure_bundle)) × (B → Z)) b =>
      ((i.2 b, i.1.1.1 b), i.1.1.2 b, i.1.2 b, pt_indicator_option D b (i.1.1.1 b))) (fun i j h => ?_) _ _
      (fun z hz => ?_) fun _ => rfl)
  · simp only [has_transition, Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single (fun v => x (.inl v)) fun a2_2 hxv =>
      sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
        obtain ⟨v, boolean_component_weight⟩ := Function.ne_iff.1 hxv
        rw [Fintype.prod_sum_type, prod_eq_zero (mem_univ v) (negative_eq_zero fun e => boolean_component_weight e.symm), zero_mul,
          mul_zero]]
    refine sum_congr rfl fun z0 _ => sum_congr rfl fun w_is_grade_zero _ => sum_congr rfl fun l _ => ?_
    simp only [global_weight_product, tensor_eval, compatible_family_truncated_gauge_approximation.loc_product_form_transfer, mul_sum, sum_mul]
    refine sum_congr rfl fun twist_unit _ => ?_
    simp [tree_map_decomposition, compatible_family_truncated_gauge_approximation.proj_second_component, entropy_decomposition_determinant.proj_second_component, sum_coproduct_restriction, triple_in_set_membership, Fintype.prod_sum_type, path_consistency_check, extended_ideal_generator, Q_to_B,
      prod_mul_distrib, indicator_prod_eq_forall, Sum.forall]
    ring
  · obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := i
    obtain ⟨⟨⟨a', b'⟩, c'⟩, d'⟩ := j
    simp only [funext_iff, Prod.mk.injEq, forall_and] at h ⊢
    exact ⟨⟨⟨h.1.2, h.2.1⟩, h.2.2.1⟩, h.1.1⟩
  · obtain ⟨b, hb⟩ : ∃ b, (z b).2.2.2 ≠ pt_indicator_option D b (z b).1.2 := by
      by_contra! H
      exact hz ⟨(((fun b => (z b).1.2, fun b => (z b).2.1), fun b => (z b).2.2.1),
        fun b => (z b).1.1),
        funext fun b => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (H b).symm))⟩
    rw [prod_eq_zero (mem_univ b) (by rw [negative_eq_zero hb, mul_zero]), zero_mul]

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem log_card_bound_weighted_sum_evaluation_3 {b : B} (hb : ¬D.pt b = true) : Real.log (node_finite_set Z₀ W₀ t b).card ≤
    Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.good_structure_bundle) := by
  rw [node_finite_set, if_neg hb]
  simp only [card_product, card_univ, card_singleton, mul_one, Fintype.card_fun, Nat.cast_mul,
    Nat.cast_pow]
  rcases (Fintype.card W₀).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, zero_mul, Real.log_zero, zero_add]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · rw [Real.log_mul (Nat.cast_pos.2 h).ne' (pow_ne_zero _ (Nat.cast_pos.2 Fintype.card_pos).ne'),
      Real.log_pow]

def extract_right_option {Y : V → Type} {M : Type} : ∀ p : V ⊕ Q D, sum_type_family Y (fun _ : Q D => M) p → Option M
  | .inl _, _ => none
  | .inr _, x => some x

def weighted_count_with_constraint (p : V ⊕ Q D) (h : global_assignment_type Z₀ W₀ X X₀ t)
    (x : sum_type_family (fun v => X v × X₀ v) (fun _ : Q D => is_good_map Z₀ W₀ t) p) : ℚ :=
  path_consistency_check t p h x * lift_equiv (∀ b, p ∈ finset_of_predicate_weighted_sum_evaluation V (fun q => Q_to_B D q = b) → extract_right_option p x = some (extended_ideal_generator t h b))

def rule_pair_list (Z₀ V : Type) [Fintype Z₀] [DecidableEq Z₀] [Fintype V] :
    (V ⊕ Q D → D.J → Z₀ → t.data_structure_height_bounds_and_theta_series_approximation) → ℚ :=
  multivariate_eval (fun _ : D.J => Z₀ → t.data_structure_height_bounds_and_theta_series_approximation) fun j => finset_of_predicate_weighted_sum_evaluation V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)

def global_assignment_equiv_product : weighted_labeling_data Z₀ W₀ X X₀ t ≃ global_assignment_type Z₀ W₀ X X₀ t × (D.J → Z₀ → t.data_structure_height_bounds_and_theta_series_approximation) where
  toFun h := ((h.1, fun b ι => (h.2 ι).1 b), fun j ι => (h.2 ι).2 j)
  invFun h := (h.1.1, fun ι => (fun b => h.1.2 b ι, fun j => h.2 j ι))
  left_inv _ := rfl
  right_inv _ := rfl

theorem satisfaction_of_constraint :
    approximation_data_structure_inner_product_convergence (global_sum t T T₀ s ∅) (proj_second_component (has_transition (global_weight_product t T T₀ s) (weighted_count_with_constraint t)) (rule_pair_list t Z₀ V)) := by
  rw [rule_pair_list, multivariate_eval, mul_product_weighted_sum_evaluation]
  refine loc_invariant_under_equiv (global_assignment_equiv_product t) (fun h => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.of_composition_weighted_sum_evaluation_3 (fun y => (y, fun _ _ => Classical.arbitrary _)) fun h _ y => by
      simp [gen_sum_coproduct, weighted_count_with_constraint, path_consistency_check, is_isometric_embedding, global_assignment_equiv_product]
  refine Loc.of_equivalence_relation (product_equivalence eq_equivalence (agree_on_indexed_sets_is_equivalence
    (fun j => finset_of_predicate_weighted_sum_evaluation V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)) (.inr q)))
    (fun h => (extended_ideal_generator t (global_assignment_equiv_product t h).1 (Q_to_B D q), (global_assignment_equiv_product t h).2))
    (fun y o => lift_equiv (q.isLeft → o.1.2 = y.1.1) * lift_equiv (admissible_tree_pullback_submodule ∅ q → some o.1.1 = y.1.2.2) *
      lift_equiv (o.2.1 = fun ι => extract_state t q (fun _ => y.1.2.1 ι, fun j => y.2 j ι))) ?_
    (fun h _ y => ?_) fun h _ o => ?_
  · rintro ⟨y, l⟩ ⟨y', l'⟩ ⟨h1, hl⟩
    simp only [is_isometric_embedding] at h1 hl
    subst h1
    rcases q with a | j | j <;> simp [extract_state, hl]
  · simp only [weighted_count_with_constraint, path_consistency_check, extract_right_option, inr_mem_finset_iff, Option.some_inj, ← truth_value_conjunction_multiplicative]
    exact prop_to_field_indicator_iff ⟨fun k => ⟨k.1.2 _ rfl, k.2⟩,
      fun k => ⟨⟨fun _ => k.1, fun b hb => hb ▸ k.1⟩, k.2⟩⟩
  · have hg : admissible_tree_pullback_submodule ∅ q → (extended_ideal_generator t (global_assignment_equiv_product t h).1 (Q_to_B D q)).2.2 = some (h.1.2.1 (Q_to_B D q)) :=
      fun hH => if_pos (hH.resolve_left (empty_set_hits_no_query q)).2
    simp only [gen_sum_coproduct, gen, dependent_conditional_false_case t (empty_set_hits_no_query q)]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (prop_to_field_indicator_iff (imp_congr_right fun hH => by
      rw [hg hH, Option.some_inj]))) (congrArg (fun k => lift_equiv (o.2.1 = k)) (funext fun ι => by
        rcases q with a | j | j <;> rfl))

variable {ε γ₀ Φ : ℝ} (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) (F : Flat) (y : V → grid_pair)
include hD

omit [Fintype B] [DecidableEq V] in
theorem left_predicate_nonempty (b : B) : (finset_of_predicate_weighted_sum_evaluation V fun q : Q D => q.isLeft ∧ Q_to_B D q = b).Nonempty := by
  obtain ⟨a, rfl⟩ := hD.surj_onto_image b
  exact ⟨.inr (.inl a), inr_mem_finset_iff.2 ⟨rfl, rfl⟩⟩

theorem val_bound_with_log_card [Fintype W]
    (hΦ : bounded_entropy_condition F.tovaluation_class_entropy_decomposition_determinant_3 (T.proj_second_component T₀) y D.node D.pos Φ fun b => mean_width (D.node_image b))
    (h0 : global_sum t T T₀ s ∅ ≠ 0) : F.val (approx_of_leq_R (global_sum t T T₀ s ∅) (D.mesh_data_sum_elimination y)) ≤
      Φ + (∑ b, mean_width (D.node_image b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.entropy_weight b := by
  have hres := satisfaction_of_constraint t T T₀ s
  have hK : has_transition (global_weight_product t T T₀ s) (weighted_count_with_constraint t) ≠ 0 := fun h =>
    hres.equiv_nonzero_T h0 (by rw [h]; funext; simp [proj_second_component])
  have hf : ∀ b, ∀ u ∈ finset_of_predicate_weighted_sum_evaluation V (fun q : Q D => q.isLeft ∧ Q_to_B D q = b), ∀ (h : global_assignment_type Z₀ W₀ X X₀ t) x,
      path_consistency_check t u h x ≠ 0 → extract_right_option u x = some (extended_ideal_generator t h b) := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inl_not_mem_finset_of_predicate v)
    · obtain ⟨hl, rfl⟩ := inr_mem_finset_iff.1 hu
      exact congrArg some (indicator_ne_zero_implies_weighted_sum_evaluation_3 hx hl)
  have hL : tree_weight_function t T T₀ s ≠ 0 := fun h => nonvanishing_implies_nonvanishing (left_predicate_nonempty hD)
    (fun b => finset_of_predicate_monotone fun q h => h.2) hf hK (funext fun z => by rw [integral_factorization, h]; rfl)
  obtain ⟨N, hN, v1⟩ : ∃ N ≤ (0 : ℝ), F.val (approx_of_leq_R (has_transition (global_weight_product t T T₀ s) (weighted_count_with_constraint t)) (D.mesh_data_sum_elimination y)) ≤
      F.val (approx_of_leq_R (has_transition (global_weight_product t T T₀ s) (path_consistency_check t)) (D.mesh_data_sum_elimination y)) + N := by
    refine ⟨_, mul_nonpos_iff.2 (.inr ⟨sum_nonpos fun b _ => ?_, Real.log_natCast_nonneg _⟩),
      flat_val_bound_factorized F _ _ (fun _ => extract_right_option) (fun b h => some (extended_ideal_generator t h b)) (left_predicate_nonempty hD)
        (fun b => finset_of_predicate_monotone fun q h => h.2) hf⟩
    rw [image_composition_eq, image_composition_eq, left_fiber_eq]
    linarith [constant_fiber_measure_bound hD (r := fun q => Q_to_B D q = b) fun _ h => h]
  have v3 := F.factor_bound_entropy (Sum.map id Sum.inl) (has_transition (global_weight_product t T T₀ s) (path_consistency_check t)) (tree_weight_function t T T₀ s)
    (fun _ _ => 1) sum_coproduct_restriction (fun z => by rw [integral_factorization]; simp) (D.mesh_data_sum_elimination y)
  rw [show D.mesh_data_sum_elimination y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from
    funext fun p => by cases p <;> rfl] at v3
  have bound_g_by_beta_J : F.val (approx_of_leq_R (tree_weight_function t T T₀ s) (Sum.elim y D.pos)) ≤
      Φ + ∑ b, mean_width (D.node_image b) * Real.log (node_finite_set Z₀ W₀ t b).card := hΦ _ _ _ _ hL
  have height_one_spectrum_at_five : ∑ b, mean_width (D.node_image b) * Real.log (node_finite_set Z₀ W₀ t b).card ≤
      ∑ b, (mean_width (D.node_image b) * Real.log (Fintype.card W₀) +
        Fintype.card Z₀ * (mean_width (D.node_image b) * Real.log (Fintype.card t.good_structure_bundle))) :=
    sum_le_sum fun b _ => by
      by_cases hb : D.pt b = true
      · simp [hD.c0_maps_to_zero b hb]
      · nlinarith [log_card_bound_weighted_sum_evaluation_3 (Z₀ := Z₀) (W₀ := W₀) t hb, nonneg_indexed_norm_entropy_fiber_3 (fiber_is_bounded (D := D) b)]
  rw [sum_add_distrib] at height_one_spectrum_at_five
  have v6 : F.val (approx_of_leq_R (rule_pair_list t Z₀ V) (D.mesh_data_sum_elimination y)) =
      ∑ j, (Fintype.card Z₀ : ℝ) * (D.level_bound j * Real.log (Fintype.card t.data_structure_height_bounds_and_theta_series_approximation)) := by
    rw [rule_pair_list, flat_val_formula]
    exact sum_congr rfl fun j _ => by
      rw [image_composition_eq, right_fiber_measure_eq, Fintype.card_fun, Nat.cast_pow, Real.log_pow]; ring
  rw [entropy_decomposition_formula_weighted_sum_evaluation, sum_mul, mul_add, mul_sum, mul_sum]
  linarith [F.lift_zmod_equidistribution_approximation hres (D.mesh_data_sum_elimination y),
    F.matrix_mul_span_mem (has_transition (global_weight_product t T T₀ s) (weighted_count_with_constraint t)) (rule_pair_list t Z₀ V) (D.mesh_data_sum_elimination y)]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation_2
