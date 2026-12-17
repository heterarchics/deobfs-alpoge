module

public import Proofs.entropy_partition_identity

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation_2
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀]
  {D : mesh_data B}

def rational_weight_def (hz : Q D → Prop) :
    ∀ p, (∀ v, X₀ v) × (B → Z₀) × (B → W₀) → sum_type_family X₀ (fun _ : Q D => Z₀ × W₀) p → ℚ
  | .inl v, h, x => lift_equiv (x = h.1 v)
  | .inr q, h, x => lift_equiv (q.isLeft → x.2 = h.2.2 (Q_to_B D q)) * lift_equiv (hz q → x.1 = h.2.1 (Q_to_B D q))

def support_image (T₀ : compatible_family_truncated_gauge_approximation B Z₀ W₀ V X₀) (hz : Q D → Prop) :
    (∀ p, sum_type_family X₀ (fun _ : Q D => Z₀ × W₀) p) → ℚ :=
  has_transition (fun h => T₀ h.2.1 h.2.2 h.1) (rational_weight_def hz)

variable (T₀ : compatible_family_truncated_gauge_approximation B Z₀ W₀ V X₀)

theorem expansion_formula (x : ∀ p, sum_type_family X₀ (fun _ : Q D => Z₀ × W₀) p) : support_image T₀ (fun q => q.isLeft) x =
    ∑ z : B → Z₀, ∑ w : B → W₀, lift_equiv (∀ a, x (.inr (.inl a)) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  simp only [support_image, has_transition, Fintype.sum_prod_type, Fintype.prod_sum_type, rational_weight_def, Q_to_B, Sum.elim_inl,
    Sum.isLeft_inl, Sum.isLeft_inr, eq_self_iff_true, Bool.false_eq_true, false_implies,
    true_implies, prop_to_field_indicator_true, mul_one, prod_const_one, Prod.ext_iff, forall_and, truth_value_conjunction_multiplicative]
  simp only [prod_mul_distrib, indicator_prod_eq_forall]
  rw [Fintype.sum_eq_single fun v => x (.inl v)]
  · simp only [eq_self_iff_true, implies_true, prop_to_field_indicator_true, one_mul]
    exact Fintype.sum_congr _ _ fun z => Fintype.sum_congr _ _ fun w => by ring
  · exact fun ξ hξ => by simp [negative_eq_zero (mt funext hξ.symm)]

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem section_conditional (x : ∀ p, sum_type_family X₀ (fun _ : D.A => Z₀ × W₀) p) : T₀.weighted_sum_marginalize D.node x =
    ∑ z : B → Z₀, ∑ w : B → W₀, lift_equiv (∀ a, x (.inr a) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  refine Fintype.sum_congr _ _ fun z => Fintype.sum_congr _ _ fun w => ?_
  split_ifs with h
  · rw [positive_eq_one h, one_mul]
  · rw [negative_eq_zero h, zero_mul]

def lift_to_QD {Y : V → Type} {M : Type} :
    ∀ p : V ⊕ Q D, (∀ p' : V ⊕ D.A, sum_type_family Y (fun _ => M) p') → sum_type_family Y (fun _ : Q D => M) p
  | .inl v, z => z (.inl v)
  | .inr q, z => z (.inr (Sum.elim id (Sum.elim D.a1_2 D.a1_2) q))

theorem push_nonzero :
    approximation_data_structure_inner_product_convergence (push (Sum.map id Sum.inl) (T₀.weighted_sum_marginalize D.node)) (support_image (D := D) T₀ fun _ => True) := by
  have key (z : Z₀) : ∑ ι : Z₀, lift_equiv (ι = z) = 1 := by simpa using sum_indicator_eq_single_weighted_sum_evaluation z fun _ => (1 : ℚ)
  refine (approximation_data_structure_inner_product_convergence.sub' (T := support_image T₀ fun q => q.isLeft) lift_to_QD fun z => ?_).trans ?_
  · rw [expansion_formula, entropy_decomposition_determinant.push, section_conditional] <;> rfl
  unfold support_image
  refine loc_invariant_under_equiv (Equiv.refl _) (fun _ => rfl) fun p => ?_
  rcases p with v | a | j | j
  iterate 2 exact Loc.of_composition_weighted_sum_evaluation_3 id fun _ _ _ => by simp [rational_weight_def]
  all_goals
    refine Loc.height_sum_le_bounded_arithmetic_instances_3 (τ := Z₀) (fun _ _ => 1) (fun y ι => (ι, (y : Z₀ × W₀).2)) fun _ _ _ => ?_
  all_goals simp [rational_weight_def, key]

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem node_nonzero (hD : Function.Surjective D.node) (h0 : T₀ ≠ 0) : T₀.weighted_sum_marginalize D.node ≠ 0 := by
  obtain ⟨z, w, ξ, h⟩ : ∃ z w ξ, T₀ z w ξ ≠ 0 := by simpa [funext_iff] using h0
  have key (z' : B → Z₀) (w' : B → W₀) : lift_equiv (∀ a, (z (D.node a), w (D.node a)) =
      (z' (D.node a), w' (D.node a))) = lift_equiv (w = w' ∧ z = z') :=
    prop_to_field_indicator_iff ⟨fun hh => ⟨funext (hD.forall.2 fun a => (Prod.mk.inj (hh a)).2),
      funext (hD.forall.2 fun a => (Prod.mk.inj (hh a)).1)⟩, fun ⟨h1, h2⟩ _ => by rw [h1, h2]⟩
  intro hc
  have e := congrFun hc fun | .inl v => ξ v | .inr a => (z (D.node a), w (D.node a))
  simp only [section_conditional, key, truth_value_conjunction_multiplicative, mul_assoc, sum_indicator_eq_single_symm, Pi.zero_apply] at e
  exact h e

variable (t : data_structure_indexed_norm_entropy_fiber D Z W) (T : compatible_family_truncated_gauge_approximation B Z W V X)

def fiber_action_on_point : ∀ p, (∀ v, X v) × holomorphic_function t → sum_type_family X (fun _ : Q D => auto_prop t × main_conjunction_structure t) p → ℚ
  | .inl v, h, x => lift_equiv (x = h.1 v)
  | .inr q, h, x => build_triple t (in_hit_set univ q) q (extract_state t q h.2) x.1 x.2

def multiplicative_action_instance : (∀ p, sum_type_family X (fun _ : Q D => auto_prop t × main_conjunction_structure t) p) → ℚ :=
  has_transition (fun h => tensor_eval t T h.2.1 h.1) (fiber_action_on_point t)

def config_lift : ∀ p, sum_type_family X t.combined_index_type_entropy_partition_weight p → sum_type_family X (fun _ : Q D => auto_prop t × main_conjunction_structure t) p
  | .inl _, x => x
  | .inr (.inl _), x => ((x, Classical.arbitrary _), Classical.arbitrary _)
  | .inr (.inr (.inl j)), x =>
    (Classical.arbitrary _, Function.update (Classical.arbitrary (main_conjunction_structure t)) j x)
  | .inr (.inr (.inr _)), x => ((Classical.arbitrary _, x), Classical.arbitrary _)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem kernel_eval (a : D.A) (l l' : t.good_structure_bundle) (m : t.data_structure_height_bounds_and_theta_series_approximation) (o : main_conjunction_structure t) :
    build_triple t (in_hit_set univ (.inl a)) (.inl a) (l, m) (l', m) o = lift_equiv (D.mesh_data_map a = none → l' = l) := by
  cases h : D.mesh_data_map a <;> simp [build_triple, in_hit_set, classify_query_to_cell, h, post]

theorem t_expansion (x : ∀ p, sum_type_family X t.combined_index_type_entropy_partition_weight p) :
    t.marginalize_to_index T x = multiplicative_action_instance t T fun p => config_lift t p (x p) := by
  unfold data_structure_indexed_norm_entropy_fiber.marginalize_to_index
  simp only [multiplicative_action_instance, has_transition, Fintype.sum_prod_type, Fintype.prod_sum_type, fiber_action_on_point, config_lift, extract_state,
    kernel_eval, inr_inl_membership_iff, inr_inr_not_in_H, mem_univ, conditional_true_case, conditional_false_case, not_false_eq_true, post,
    Function.update_self, Prod.mk.injEq, eq_self_iff_true, true_and]
  simp only [indicator_prod_eq_forall]
  rw [Fintype.sum_eq_single fun v => x (.inl v)]
  · refine Fintype.sum_congr _ _ fun l => ?_
    rw [Fintype.sum_eq_single fun j => x (.inr (.inr (.inr j)))]
    · simp only [eq_self_iff_true, implies_true, prop_to_field_indicator_true, one_mul, mul_one, tensor_eval]
      split_ifs with hc
      · rw [positive_eq_one hc]; ring
      · rw [negative_eq_zero hc]; ring
    · exact fun m hm => by simp [negative_eq_zero (mt funext hm.symm)]
  · exact fun ξ hξ => by simp [negative_eq_zero (mt funext hξ.symm)]

theorem eval_is_weighted_sum_linear_map : approximation_data_structure_inner_product_convergence (t.marginalize_to_index T) (multiplicative_action_instance t T) := approximation_data_structure_inner_product_convergence.sub' (config_lift t) (t_expansion t T)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_sum_evaluation_2
