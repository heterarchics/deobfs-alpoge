module

public import Proofs.weighted_triple_shift

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure (array_satisfies_property_with_shift Z_satisfies_property_with_shift joint_valid_implies_component_valid pairwise_indep_proj_right)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation (action_inverse_cancel_weighted_triple_approximation)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (product_dimension_structure good_filter lam_pow_a_le_j_eventually eventually_c_le_J eventually_entropy_bound aeval_bind1_substitution_eq)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (eventually_c_le_lam eventually_c_le_t eventually_X_satisfies_property exceptional_set_degree_bound real_span_lie)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc (t)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
open normed_smul_metric_space sieve_projection_bounds

structure lifting_structure_weighted_triple_approximation (s : Sc) (m q q' : ℕ) [NeZero m] [NeZero q] [NeZero q'] : Prop where
  two : 2 ≤ q
  exists_equiv_pair_condition : 2 ≤ q'
  nilpotent_vector_in_span : ∀ X : saturation_set → ZMod q, proper_analytic_action_data X → ∃ E : saturation_set → ZMod m, proper_analytic_action_data E ∧
    probability_x (fun ω => E ω ≠ real_span_lie m (inv_apply_2 X) ω) ≤ 2 * s.J⁻¹ ^ 5
  invariant_submodule_complement : ∀ Y : saturation_set → ZMod q', proper_analytic_action_data Y → ∃ E : saturation_set → ZMod m, proper_analytic_action_data E ∧
    probability_x (fun ω => E ω ≠ real_span_lie m (inv_apply_2 Y) ω) ≤ 2 * s.J⁻¹ ^ 5
  wrap : (6 * q' : ℝ) / q ≤ s.J⁻¹ ^ 5
  share : 8 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4

theorem projection_preserves_relation_weighted_triple_approximation {q : ℕ} (X : saturation_set → ZMod q) : measurable_wrt (inv_apply_2 X) X :=
  fun _ _ e => congrArg (fun x : ZMod q => (x.val : ℤ)) e

theorem group_action_preserves_lift {s : Sc} {m : ℕ} [NeZero m] {E : saturation_set → ZMod m} {V : saturation_set → ℤ} (h : zmod_equidistribution_main s E V)
    {Δ : Type} {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hV : measurable_wrt V Z) {g : equiv_relabeling_as_monodromy_matrix} (hg : loc_action g Z = Z) :
    zmod_equidistribution_main s (loc_action g E) V :=
  stabilizer_preserves_compatible hg hV ▸ h.loc_action (one_point_weighted_sum_probabilistic_independence_bounds.pair_relation_base hV) g

section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
abbrev def_height_bounds_and_constructions_4 (v : ℕ) : saturation_set → ZMod q := loc_action (B.g v) B.X
omit [NeZero q] [NeZero q'] in
theorem indexed_family_preserves_relation {Δ : Type} {Z : saturation_set → Δ} (hX : measurable_wrt B.X Z) (hY : measurable_wrt B.Y Z) (v : ℕ) :
    measurable_wrt (def_height_bounds_and_constructions_4 B v) Z := by
  rw [def_height_bounds_and_constructions_4, B.variable_inl v]
  exact fun ω ω' e => congrArg₂ (fun x (y : ZMod q') => x + ((v * y.val : ℤ) : ZMod q))
    (hX ω ω' e) (hY ω ω' e)

omit [NeZero q] [NeZero q'] in
theorem combined_family_relation (v : ℕ) : measurable_wrt (pair_height_add B.X B.Y) (pair_height_add B.Y (def_height_bounds_and_constructions_4 B v)) := by
  intro ω ω' e
  have e₁ : submodule_finite_support_basis q' B.box_nat ω = submodule_finite_support_basis q' B.box_nat ω' := congrArg Prod.fst e
  have e₂ : def_height_bounds_and_constructions_4 B v ω = def_height_bounds_and_constructions_4 B v ω' := congrArg Prod.snd e
  rw [def_height_bounds_and_constructions_4, B.variable_inl v] at e₂
  simp only [coprimality_of_Z_up, inv_apply_2, e₁] at e₂
  exact Prod.ext (add_right_cancel e₂) e₁

omit [NeZero q] [NeZero q'] in
theorem group_action_stabilizer_invariance {X : Type} [MulAction equiv_relabeling_as_monodromy_matrix X] {z : X} (hz : stabilizer_of_coloring (pair_height_add B.X B.Y) z) (v : ℕ) :
    stabilizer_of_coloring (pair_height_add B.X B.Y) (B.g v • z) := by
  refine (hz.smul (B.g v)).mono fun ω ω' e => Prod.ext
    (indexed_family_preserves_relation B (independent_family_measure.array_satisfies_property_with_shift _ _) (independent_family_measure.Z_satisfies_property_with_shift _ _) v ω ω' e) ?_
  have hY := congrFun (B.shifted_power_bound v)
  exact (hY ω).trans ((congrArg Prod.snd e).trans (hY ω').symm)

omit [NeZero q] [NeZero q'] in
theorem shifted_poly_additive_correction {g : equiv_relabeling_as_monodromy_matrix} {X₀ : saturation_set → ZMod q} (hX : loc_action g B.X = fun ω => B.X ω + X₀ ω)
    (hY : loc_action g B.Y = B.Y) (v : ℕ) : loc_action g (def_height_bounds_and_constructions_4 B v) = fun ω => def_height_bounds_and_constructions_4 B v ω + X₀ ω := by
  funext ω
  have e := congrFun (B.variable_inl v)
  have hY' : submodule_finite_support_basis q' B.box_nat (g.1.symm ω) = submodule_finite_support_basis q' B.box_nat ω := congrFun hY ω
  have hX' : submodule_finite_support_basis q B.box_dim (g.1.symm ω) = submodule_finite_support_basis q B.box_dim ω + X₀ ω := congrFun hX ω
  change loc_action (B.g v) (submodule_finite_support_basis q B.box_dim) (g.1.symm ω) = loc_action (B.g v) (submodule_finite_support_basis q B.box_dim) ω + X₀ ω
  rw [e, e]
  simp only [coprimality_of_Z_up, inv_apply_2, hY', hX']
  ring

variable (h : lifting_structure_weighted_triple_approximation s m q q')
include h
theorem lifting_structure_weighted_triple_approximation.polynomial_y_is_valid (v : ℕ) : proper_analytic_action_data (pair_height_add (def_height_bounds_and_constructions_4 B v) B.Y) := by
  have e : pair_height_add (def_height_bounds_and_constructions_4 B v) B.Y = loc_action (B.g v) (pair_height_add B.X B.Y) :=
    funext fun ω => Prod.ext rfl (congrFun (B.shifted_power_bound v) ω).symm
  exact e ▸ (B.equiv_extension_preserves_injectivity h.two h.exists_equiv_pair_condition).loc_action (B.g v)

theorem lifting_structure_weighted_triple_approximation.inverse_j_fifth_nonneg : 0 ≤ s.J⁻¹ ^ 5 := le_trans (by positivity) h.wrap

theorem lifting_structure_weighted_triple_approximation.exceptional_set_degree_bound {v : ℕ} (boolean_component_weight : v ≤ 6) :
    probability_x (fun ω => inv_apply_2 (def_height_bounds_and_constructions_4 B v) ω ≠ inv_apply_2 B.X ω + v * inv_apply_2 B.Y ω) ≤ s.J⁻¹ ^ 5 := by
  obtain ⟨hX, -, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (B.equiv_extension_preserves_injectivity h.two h.exists_equiv_pair_condition)
  have hb : ∀ ω, |((v * inv_apply_2 B.Y ω : ℤ) : ℝ)| ≤ 6 * q' := fun ω => by
    push_cast; rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (by exact_mod_cast boolean_component_weight) (zmod_lift_abs_le_q _ _) (abs_nonneg _) (by norm_num)
  rw [def_height_bounds_and_constructions_4, B.variable_inl v]
  exact (probabilistic_independence_bounds.exceptional_set_degree_bound hX (indep_of_measurable_left hi fun _ _ e => by simp only [inv_apply_2, e]) hb).trans h.wrap

theorem lifting_structure_weighted_triple_approximation.combined_exceptional_bound {E₁ E₂ : saturation_set → ZMod m} {a b : ℝ} (h₁ : probability_x (fun ω => E₁ ω ≠ real_span_lie m (inv_apply_2 B.X) ω) ≤ a)
    (h₂ : probability_x (fun ω => E₂ ω ≠ real_span_lie m (inv_apply_2 B.Y) ω) ≤ b) {v : ℕ} (boolean_component_weight : v ≤ 6) :
    probability_x (fun ω => height_inv_real_le_two E₁ E₂ v ω ≠ real_span_lie m (inv_apply_2 (def_height_bounds_and_constructions_4 B v)) ω) ≤ a + b + s.J⁻¹ ^ 5 := by
  refine measure_subadditivity_union (outer_measure_subadditive_zmod_encode_decode h₁ h₂) (h.exceptional_set_degree_bound B boolean_component_weight) fun ω n₁ n₂ => ?_
  push Not at n₁ n₂ ⊢
  simp only [height_inv_real_le_two, n₁.1, n₁.2, real_span_lie, n₂]; push_cast; ring

theorem lifting_structure_weighted_triple_approximation.degree_six_exceptional_bound {E E₂ : saturation_set → ZMod m} {a b : ℝ}
    (h₁ : probability_x (fun ω => E ω ≠ real_span_lie m (inv_apply_2 (def_height_bounds_and_constructions_4 B 6)) ω) ≤ a)
    (h₂ : probability_x (fun ω => E₂ ω ≠ real_span_lie m (inv_apply_2 B.Y) ω) ≤ b) :
    probability_x (fun ω => height_inv_real_le_two E E₂ (-6) ω ≠ real_span_lie m (inv_apply_2 B.X) ω) ≤ a + b + s.J⁻¹ ^ 5 := by
  refine measure_subadditivity_union (outer_measure_subadditive_zmod_encode_decode h₁ h₂) (h.exceptional_set_degree_bound B le_rfl) fun ω n₁ n₂ => ?_
  push Not at n₁ n₂ ⊢
  simp only [height_inv_real_le_two, n₁.1, n₁.2, real_span_lie, n₂]; push_cast; ring

theorem lifting_structure_weighted_triple_approximation.group_action_preserves_approximation_x {E : saturation_set → ZMod m} {v : ℕ} (hE : zmod_equidistribution_main s E (inv_apply_2 (def_height_bounds_and_constructions_4 B v))) :
    zmod_equidistribution_main s (loc_action (B.g v)⁻¹ E) (inv_apply_2 B.X) := by
  have := hE.loc_action ((independent_family_measure.joint_valid_implies_component_valid (h.polynomial_y_is_valid B v)).1.comp fun x => (x.val : ℤ)) (B.g v)⁻¹
  rwa [show loc_action (B.g v)⁻¹ (inv_apply_2 (def_height_bounds_and_constructions_4 B v)) = inv_apply_2 (loc_action (B.g v)⁻¹ (def_height_bounds_and_constructions_4 B v)) from rfl, action_inverse_cancel_weighted_triple_approximation] at this

theorem lifting_structure_weighted_triple_approximation.y_is_locally_constant : Loc (inv_apply_2 B.Y) :=
  (independent_family_measure.pairwise_indep_proj_right (B.equiv_extension_preserves_injectivity h.two h.exists_equiv_pair_condition)).1.comp fun x => (x.val : ℤ)

theorem lifting_structure_weighted_triple_approximation.group_action_preserves_approximation_y {E : saturation_set → ZMod m} (hE : zmod_equidistribution_main s E (inv_apply_2 B.Y)) (v : ℕ) :
    zmod_equidistribution_main s (loc_action (B.g v)⁻¹ E) (inv_apply_2 B.Y) :=
  group_action_preserves_lift hE (independent_family_measure.pairwise_indep_proj_right (B.equiv_extension_preserves_injectivity h.two h.exists_equiv_pair_condition)).1 (projection_preserves_relation_weighted_triple_approximation _)
    ((congrArg (loc_action (B.g v)⁻¹) (B.shifted_power_bound v).symm).trans (action_inverse_cancel_weighted_triple_approximation _ _))

end Box

theorem fin_three_bounded_by_six (v : Fin 3) : degree_triple v ≤ 6 := by
  fin_cases v <;> simp [degree_triple]

theorem two_approximations_agree_mostly {s : Sc} {m : ℕ} [NeZero m] {E E' : saturation_set → ZMod m} {V : saturation_set → ℤ} (h : zmod_equidistribution_main s E V)
    (h' : zmod_equidistribution_main s E' V) : probability_x (fun ω => E ω ≠ E' ω) ≤ 2 * s.J⁻¹ ^ 4 := by
  refine (measure_subadditivity_union h.2 h'.2 fun ω n₁ n₂ (n : E ω ≠ E' ω) => ?_).trans_eq (by ring)
  exact n ((not_not.1 n₁).trans (not_not.1 n₂).symm)

theorem prime_lower_bound_eventually {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ p : product_dimension_structure C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [eventually_c_le_J 7] with s left_kernel_of_one_minus_eps p
  exact_mod_cast left_kernel_of_one_minus_eps.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1)

private theorem algebraic_inequality_l_S {l S : ℝ} (hl : 5 ≤ l) (hS0 : 0 ≤ S) (h : l ^ 2 * S ≤ l⁻¹ ^ 2) :
    4 * S ≤ (20 * l)⁻¹ := by
  have h4 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ l ^ 2)
  rw [← mul_assoc, ← pow_add, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow] at h4
  rw [← one_div, le_div_iff₀ (by positivity)]
  have h_last_bound_4 := mul_nonneg hS0 (by linarith : 0 ≤ l)
  have h_witness_50 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 3) h_last_bound_4
  norm_num at h_witness_50 h4
  nlinarith

theorem power_approximation_eventually (n C₀ : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ p : product_dimension_structure C₀ s.J,
    base_change_data ((p.1 : ℕ) ^ n) s.lam s.inv_sq (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ s.t := by
  filter_upwards [eventually_entropy_bound 2, eventually_c_le_J 2, eventually_c_le_lam 5, eventually_c_le_t (n * (C₀ + 1) + 1), aeval_bind1_substitution_eq 1 2,
    lam_pow_a_le_j_eventually 1 1] with s hF left_kernel_of_one_minus_eps hl ht hlt param_ineq_result p
  have hi : 2 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by linarith)]; exact left_kernel_of_one_minus_eps
  have kernel_preservation_bounded_height_polynomials_and_eigenform_existence : 0 ≤ s.J⁻¹ := by positivity
  have hτ : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by nlinarith [pow_nonneg kernel_preservation_bounded_height_polynomials_and_eigenform_existence 3]
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ n * (C₀ + 1) := by positivity
  have h1 : 1 ≤ Real.log s.J := by unfold Sc.t at ht; linarith
  have hN : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.t ^ 2 := by
    have := Real.log_le_log (by exact_mod_cast p.1.2.pos)
      (p.2.2.trans (by rw [pow_succ']; gcongr) : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1))
    rw [Real.log_pow] at this
    rw [ZMod.card, Nat.cast_pow, Real.log_pow, sq]; unfold Sc.t at *
    push_cast at this ⊢
    nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine ⟨by linarith, sq_nonneg _,
    pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ h1),
    ⟨by nlinarith [pow_le_of_le_one kernel_preservation_bounded_height_polynomials_and_eigenform_existence (by linarith) (show 3 ≠ 0 by norm_num)], algebraic_inequality_l_S hl
    (Real.sqrt_nonneg _) (hF _ _ (by positivity) hτ (hN.trans (by linarith)))⟩,
    Real.sqrt_le_iff.2 ⟨by linarith, hN⟩⟩

theorem power_ordering_eventually (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in good_filter, ∀ (p : product_dimension_structure C₀ s.J) (k k' : ℕ),
    1 ≤ k → k < k' → lifting_structure_weighted_triple_approximation s ((p.1 : ℕ) ^ n) (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k') (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k) := by
  filter_upwards [eventually_X_satisfies_property n (by omega : 1 ≤ C₀), eventually_c_le_J 8] with s hs left_kernel_of_one_minus_eps p k k' hk hk'
  have j_squared_eq_neg_one : 0 < s.J := by linarith
  have hb : ∀ j, j ≠ 0 → s.lift_to_extended_index n C₀ ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ j := fun j hj =>
    (Nat.le_self_pow hj _).trans (Nat.le_add_right _ 2)
  have hB : s.J ^ 20 ≤ (s.lift_to_extended_index n C₀ : ℝ) :=
    (pow_le_pow_right₀ (by linarith) (by nlinarith)).trans (Nat.le_ceil _)
  have hB1 : (1 : ℝ) ≤ s.lift_to_extended_index n C₀ := (one_le_pow₀ (by linarith)).trans hB
  have hq : (s.lift_to_extended_index n C₀ : ℝ) * (s.lift_to_extended_index n C₀ : ℝ) ^ k ≤ (s.lift_to_extended_index n C₀ : ℝ) ^ k' := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hB1 hk'
  have hc : 18 ≤ s.J⁻¹ ^ 5 * s.lift_to_extended_index n C₀ := by
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) left_kernel_of_one_minus_eps 15, pow_pos j_squared_eq_neg_one 5]
  refine ⟨s.sc_field_size_at_least_two _ _ _, s.sc_field_size_at_least_two _ _ _, fun X hX => (hs _ X (hb k' (by omega)) hX).2 p,
    fun Y hY => (hs _ Y (hb k (by omega)) hY).2 p, ?_, ?_⟩
  · simp only [Sc.weight_function_sieve_bilinear_intersection_axioms]; push_cast
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ s.J⁻¹ ^ 5),
      mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (s.lift_to_extended_index n C₀ : ℝ) ^ k),
      one_le_pow₀ (n := k) hB1, (by positivity : 0 ≤ s.J⁻¹ ^ 5)]
  · have z_sub_x_ne_zero : 8 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one j_squared_eq_neg_one]; exact left_kernel_of_one_minus_eps
    rw [pow_succ]; nlinarith [pow_nonneg (inv_nonneg.2 j_squared_eq_neg_one.le) 4]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
