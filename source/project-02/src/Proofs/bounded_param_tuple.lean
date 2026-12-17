import Proofs.bivariate_interp_poly
import Proofs.scheme_valuation_conclusion

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open Module reduced_basis_valuation IntermediateField special_subvariety_dynamical_conjectures scheme_height_bounds scheme_height_bounds.matrix_step_function_data_structure scheme_height_bounds.ultraproduct_transfer_framework interp_poly_box_grid
open scheme_height_bounds.binary_tree (height_bound_valuation_norm_height_bounds)
open scoped Classical

namespace existence_of_frame_data

structure sieve_parameter_conditions where
  (g n n₀ n₁ N s M : ℕ)

instance : has_nat_size sieve_parameter_conditions := ⟨fun π => π.g + π.n + π.n₀ + π.n₁ + π.N + π.s + π.M⟩

theorem chain_from_atTop_convergence {P : Type} [has_nat_size P] {ρ : P → sieve_parameter_conditions} (h : admissible_growth ρ) : (admissible_growth fun π => (ρ π).g) ∧ (admissible_growth fun π => (ρ π).n) ∧
    (admissible_growth fun π => (ρ π).n₀) ∧ (admissible_growth fun π => (ρ π).n₁) ∧ (admissible_growth fun π => (ρ π).N) ∧ (admissible_growth fun π => (ρ π).s) ∧
    admissible_growth fun π => (ρ π).M := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h.of_size_dominated fun π => by simp only [sz, id]; omega

theorem upper_bound_parameter_tuples_and_solutions {n₀ n₁ : ℕ} (w : weight_set n₀ n₁) : w.1 ≤ 2 * n₀ + n₁ + 2 := by
  have := w.2
  simp only [weight_set, Finset.mem_insert, Finset.mem_singleton] at this
  omega

theorem pointwise_bounded {P : Type} [has_nat_size P] (n₀ n₁ : P → ℕ) : uniform_measure_bound fun π => weight_set (n₀ π) (n₁ π) :=
  ⟨fun _ => inferInstance, (admissible_growth.const 5).weight_dominate fun π => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact Finset.card_le_five⟩

theorem bounded_element_of_bounded_set {P : Type} [has_nat_size P] {n₀ n₁ : P → ℕ} (h₀ : admissible_growth n₀) (h₁ : admissible_growth n₁)
    (w : ∀ π, weight_set (n₀ π) (n₁ π)) : admissible_growth fun π => (w π).1 :=
  admissible_growth.weight_dominate (g := fun π => 2 * n₀ π + n₁ π + 2) (by fun_prop) fun π => upper_bound_parameter_tuples_and_solutions (w π)

theorem product_of_multiplicative_functions_is_multiplicative {P : Type} [has_nat_size P] {g n₀ n₁ : P → ℕ} (hg : admissible_growth g) (h₀ : admissible_growth n₀) (h₁ : admissible_growth n₁) :
    uniform_measure_bound fun π => graded_index_type (g π) (n₀ π) (n₁ π) := by
  refine (pointwise_bounded n₀ n₁).approx_pi (.fin ?_)
  have := bounded_element_of_bounded_set (P := Σ π, weight_set (n₀ π) (n₁ π)) (h₀.comp (.approx_pi .id')) (h₁.comp (.approx_pi .id')) fun p => p.2
  exact ((admissible_growth.const 2).mul this).sub_2.mul (hg.comp (.approx_pi .id')).sub_2

abbrev tree_node_tree_pullback_submodule (π : sieve_parameter_conditions) : Type := Box π.n ⊕ Fin π.s ⊕ Fin π.M ⊕ graded_index_type π.g π.n₀ π.n₁ × Fin π.M

def decays_at_infinity_with_integrable_weight (π : sieve_parameter_conditions) {k K : Type} [Field k] [Field K] [Algebra k K] (y : tree_node_tree_pullback_submodule π → k) (X : Frame k K)
    (f : graded_index_type π.g π.n₀ π.n₁ → K) : Prop := bounded_coefficient_condition_transcendence_main_implications π.N X (fun i => y (.inr (.inl i))) ∧ ∃ Q,
  frame_point_condition X (fun i => y (.inr (.inl i))) π.N (fun j => y (.inr (.inr (.inl j)))) Q ∧
    ∀ t, y (.inr (.inr (.inr t))) = (Q t.2).val (f t.1)

def lift_chain_structure (π : sieve_parameter_conditions) (y : tree_node_tree_pullback_submodule π → ℂ) (C : two_generator_field_structure) : Prop := ∃ X e,
  frame_branch_basis_condition π.g π.n₀ π.n₁ π.N π.N C.z X (fun i => y (.inr (.inl i))) e ∧ decays_at_infinity_with_integrable_weight π y X fun j => e j.1 j.2

theorem global_solution_from_local (perturbation_weight : main_hypotheses_bundle_transcendence_main_implications) (wl : main_transfer_properties) (Γ : reduction_problem_data) (ρ : Γ.P → sieve_parameter_conditions) (y : ∀ π, Γ.X π → tree_node_tree_pullback_submodule (ρ π) → ℂ) (C)
    (h : admissible_growth ρ) (hy : is_section_with_fiber Γ (fun π => tree_node_tree_pullback_submodule (ρ π)) y) (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) :
    norm_decomposition Γ fun π x => lift_chain_structure (ρ π) (y π x) (C π x) := by
  obtain ⟨hg, -, h₀, h₁, hN, hs, hM⟩ := chain_from_atTop_convergence h
  refine wl.forcing_parametrized_solution_with_property (R := fun π x X f => decays_at_infinity_with_integrable_weight (ρ π) (y π x) X f) hC hs (sub_2 hy fun _ i => .inr (.inl i)) hg h₀ h₁ hN
    fun Γ' τ X e hX he _ => ?_
  have p : frame_data_structure_transcendence_main_implications Γ' (τ.pull_2 C) X _ _ := ⟨hC.pull τ, hX, hs.comp τ.chain_from_atTop_convergence, sub_2 (hy.pull τ) fun _ i => .inr (.inl i)⟩
  refine perturbation_weight.defs.and (wl.exact p (hN.comp τ.chain_from_atTop_convergence)) (perturbation_weight.pl.ex p.cur (.fin (hM.comp τ.chain_from_atTop_convergence)) fun Γ'' υ Q hQ => ?_)
  have t := τ.chain_from_atTop_convergence.comp υ.chain_from_atTop_convergence
  have hy' := (hy.pull τ).pull υ
  exact perturbation_weight.defs.and (bounded_evaluation_composition perturbation_weight wl (pull p υ) (hN.comp t) (hM.comp t) (sub_2 hy' fun _ j => .inr (.inr (.inl j))) hQ)
    (product_type_evaluation_identity perturbation_weight (p.cur.pull υ) (product_of_multiplicative_functions_is_multiplicative (hg.comp t) (h₀.comp t) (h₁.comp t)) (.fin (hM.comp t))
      (sub_2 hy' fun _ j => .inr (.inr (.inr j))) hQ (he.pull υ))

theorem local_solution_implies_global (reflection_fixes_v : countability_condition) (π : sieve_parameter_conditions) (C : two_generator_field_structure) : thin_condition .inl fun y => lift_chain_structure π y C := fun c => by
  obtain ⟨r1, r2⟩ := reflection_fixes_v ℂ C.K C.z π.g π.n₀ π.n₁ π.N π.s
  refine (r1.biUnion fun X _ => (r2 X).1.biUnion fun b _ => ((r2 X).2 b).biUnion fun f _ =>
    (product_card_le_n (clamped_quantized_step X b π.N) π.M).image fun Q => (Sum.elim c (Sum.elim b (Sum.elim (fun j => (Q j).val X.x)
      fun t => (Q t.2).val (f t.1))) : tree_node_tree_pullback_submodule π → ℂ)).mono ?_
  rintro y ⟨⟨X, e, h1, h2, Q, h3, h4⟩, rfl⟩
  obtain ⟨j, l, l', -, -, hx⟩ := h1.x
  refine Set.mem_biUnion (x := X) ⟨j, l, l', hx⟩ (Set.mem_biUnion h2 (Set.mem_biUnion ⟨e, h1, rfl⟩ ⟨Q, h3.1, ?_⟩))
  funext v
  rcases v with t | t | t | t
  exacts [rfl, rfl, (h3.2 t).symm, (h4 t).symm]

def supremum_bound (π : sieve_parameter_conditions) (τ : valuation_data_valuation_norm_height_bounds (tree_node_tree_pullback_submodule π)) : ℝ := ⨆ w : weight_set π.n₀ π.n₁,
  height_bound_valuation_norm_height_bounds τ.v (Matrix.of fun i j => τ.φ (.inr (.inr (.inr (⟨w, i⟩, j)))))
    (wt τ.v (fun i => τ.φ (.inr (.inl i))) (fun j => τ.φ (.inr (.inr (.inl j)))) w)

theorem supremum_is_valid_measure (perturbation_weight : main_hypotheses_bundle_transcendence_main_implications) (mm : matrix_weighted_sum_identity) (equiv_gamma_in_lie_algebra : basis_vector_weighted_sum_property_transcendence_main_implications) : grid_index_type tree_node_tree_pullback_submodule supremum_bound := by
  refine (perturbation_weight.mon.many (pointwise_bounded sieve_parameter_conditions.n₀ sieve_parameter_conditions.n₁) fun P _ ρ h w => ?_).1
  obtain ⟨hg, -, h₀, h₁, -, hs, hM⟩ := chain_from_atTop_convergence h
  have hw := bounded_element_of_bounded_set h₀ h₁ w
  exact (mm P (fun π => tree_node_tree_pullback_submodule (ρ π)) (fun π => Fin (ρ π).M) (fun π => dim (ρ π).g (w π)) _ _
    (((admissible_growth.const 2).mul hw).sub_2.mul hg.sub_2) (.fin hM) (fun P' _ υ _ j => perturbation_weight.alg.atom _) fun P' _ υ t j =>
      equiv_gamma_in_lie_algebra P' (fun π => tree_node_tree_pullback_submodule (ρ (υ π))) _ _ (fun π => w (υ π)) (fun _ i => .inr (.inl i)) (fun _ i => .inr (.inr (.inl i)))
        j (hs.comp t) (hw.comp t)).2.1

theorem of_target (drop_prefix_x : binary_tree.entropy_admissibility) (proj_omega_action : injective_nonzero_galois_stable) {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K]
    {X : Frame dual_algebraic_closure_Q K} {s L w M r : ℕ} {b : Fin s → dual_algebraic_closure_Q} {Q : Fin M → valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K} {f : Fin r → K} (hb : tower_solution X b)
    (hw : 0 < w) (hL : approximation_conditions_one_point_action_gl_transform X s w L) (hQ : Set.range Q = clamped_quantized_step X b L) (hf : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X w f) {v : AbsoluteValue dual_algebraic_closure_Q ℝ}
    (frame_derivative_formula : IsNonarchimedean v) (hu : v (L.factorial : dual_algebraic_closure_Q) = 1) {m : ℝ} (hm : 0 < m)
    (h : m * height_bound_valuation_norm_height_bounds v (exponential_weight_set Q f) (wt v b (fun j => (Q j).val X.x) w) ≤ 1) : witt_congruence_pair v X b w f (-Real.log m) := by
  refine ⟨hf.2, fun c => ?_⟩
  obtain ⟨p1, -, p2⟩ := proj_omega_action dual_algebraic_closure_Q K X s b hb L w M Q r f hw hL hQ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 hf)
  have pos (j) : 0 < wt v b (fun j => (Q j).val X.x) w j := by
    obtain ⟨c, h, h'⟩ := (p2 v).1 j
    exact h' ▸ v.pos h
  have le : height_bound_valuation_norm_height_bounds v (exponential_weight_set Q f) (wt v b (fun j => (Q j).val X.x) w) ≤ Real.exp (-Real.log m) := by
    rwa [Real.exp_neg, Real.exp_log hm, ← one_div, le_div_iff₀' hm]
  obtain ⟨d1, d2⟩ := (drop_prefix_x.negative_inner_sum dual_algebraic_closure_Q (Fin M) _ v _ _ frame_derivative_formula fun j => ((p2 v).1 j).imp fun _ h => h.2).1
    (((drop_prefix_x.row_at_label dual_algebraic_closure_Q (Fin M) _ (exponential_weight_set Q f)).2 v _ fun j => (pos j).le).2.2.2.2 (p1 hf.1) pos) c
  rw [(p2 v).2 frame_derivative_formula hu c]
  exact ⟨d1.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => mul_nonneg (v.nonneg _) (pos j).le)),
    d2.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => v.nonneg _))⟩

end existence_of_frame_data

open existence_of_frame_data in
theorem main_implication_to_frame_data_existence_transcendence_main_implications_2 : main_implication_to_frame_data_existence_transcendence_main_implications_3 := by
  intro ⟨k, _, twisted_sum_map, hp, drop_prefix_x, sp⟩ perturbation_weight wl reflection_fixes_v ⟨c, matrix_product_identity_implication, proper_subgroup_existence⟩ en li mm equiv_gamma_in_lie_algebra
  have re := final_result_implies_prop_h k.def_X twisted_sum_map.index_indicator
  have proj_omega_action := lattice_axioms_imply_valuation_lift k.def_X twisted_sum_map.entropy_admissibility_2 re (lattice_reduction_implies_frame_valuation_bound k.def_X twisted_sum_map re)
    (implies_to_holds k.def_X twisted_sum_map twisted_sum_map.poly_eval_formula (valuation_extension_implies_schmidt_subspace twisted_sum_map.poly) re)
  have valuation_subalgebra_aeval := base_case_preservation_holds sp (prop_chain_b drop_prefix_x.row_at_label (opaque_theorem_instance_2 k.def_X twisted_sum_map.index_indicator re) (opaque_implication_chain_3 k.def_X twisted_sum_map twisted_sum_map.poly_eval_formula re))
    (hypothesis_implies_opaque_result2_holds sp)
  obtain ⟨-, pairwise_sup_bound, -, -, -, s_component, -⟩ := chain_from_atTop_convergence (P := sieve_parameter_conditions) .id'
  obtain ⟨d, coefficient_true_branch⟩ := exists_frame_bound perturbation_weight wl (V := tree_node_tree_pullback_submodule) pairwise_sup_bound (fun _ => .inl) (fun _ t => t) lift_chain_structure (global_solution_from_local perturbation_weight wl) (local_solution_implies_global reflection_fixes_v)
  obtain ⟨c₁, t₁, h₁⟩ := perturbation_weight.height sieve_parameter_conditions tree_node_tree_pullback_submodule _ _ _ (finite_pair_type_is_bounded pairwise_sup_bound) d coefficient_true_branch (fun π => Fin π.s)
    (fun π τ i => τ.φ (.inr (.inl i))) ⟨.fin s_component, perturbation_weight.alg.atom _⟩
  obtain ⟨c₂, t₂, h₂⟩ := perturbation_weight.clear sieve_parameter_conditions tree_node_tree_pullback_submodule _ _ _ (finite_pair_type_is_bounded pairwise_sup_bound) d coefficient_true_branch _ (supremum_is_valid_measure perturbation_weight mm equiv_gamma_in_lie_algebra)
  obtain ⟨B, auxiliary_expr_a23, power_bound_formula, hB⟩ := (t₁.nat_coe_real.real_add t₂.real_abs).bound
  refine ⟨fun p => c p.2, fun p => B (p.1 + p.2.1 + p.2.2.1 + p.2.2.2 + c p.2 + c p.2 +
    c p.2 * c p.2 * (c p.2 + 1) * c p.2), by fun_prop, by fun_prop, fun g n n₀ n₁ hg h₀ h₁' =>
      ⟨_, _, rfl, rfl, Nat.cast_nonneg _, fun F K _ _ _ _ _ _ C hK => ?_⟩⟩
  obtain ⟨X, s, b, e, hex, hf⟩ := proper_subgroup_existence K C.z C.G g n n₀ n₁ _ C.half_module hK hg h₀ h₁' le_rfl
  simp only
  set N := c (n, n₀, n₁)
  obtain ⟨M, hM, Q, hQ⟩ := en dual_algebraic_closure_Q K X s b hf.branch N
  obtain ⟨σ, C', j, X', derivation_expansion, hz, hx, hl, hσ, hm, he⟩ := li K C.z X C.half_module.1
  have hX : ∀ᶠ _ : Unit in (pure () : Ultrafilter Unit), X'.x = j X.x := .of_forall fun _ => hx
  let π : sieve_parameter_conditions := ⟨g, n, n₀, n₁, N, s, M⟩
  let y : tree_node_tree_pullback_submodule π → dual_algebraic_closure_Q := Sum.elim (fun t => C.G.coeff (box t)) (Sum.elim b (Sum.elim (fun j => (Q j).val X.x)
    fun t => (Q t.2).val (e t.1.1 t.1.2)))
  obtain ⟨_, e1, e2, eval_one_neg_three_sum_twelve⟩ := ((hypothesis_implies_opaque_result2_holds sp _ _ _ _ _ _ _ _ hl X (fun _ => X') _ hX hσ g n₀ n₁ N N C.z s b e hf).and
    ((eventually_range_preserved sp hl hσ (X := fun _ => X') hX hQ).and (eventually_eval_commutes_with_sigma hσ (X := fun _ => X') hX Q))).exists
  have hR : ∃ C₁ : two_generator_field_structure, C₁.filtered_ring_structure_witt_verschiebung_filtration (2 * n) ∧ auxiliary_polynomial_system_height_bound_transcendence (fun t => (σ ∘ y) (.inl t)) C₁.z ∧ lift_chain_structure π (σ ∘ y) C₁ :=
    ⟨C', (hm n _ (make_instance C.half_module)).2, (hm n _ (make_instance C.half_module)).1, X', fun w i => j (e w i), hz ▸ e1, he N s b hex,
      fun i => derivation_expansion (Q i), ⟨e2, fun i => (congrFun eval_one_neg_three_sum_twelve i).symm⟩,
        fun t => (hσ.val (Q t.2) (e t.1.1 t.1.2)).exists.choose_spec.symm⟩
  obtain ⟨r1, r2⟩ := valuation_subalgebra_aeval n F K C g n₀ n₁ N N X s b e hf fun i => (hex i).imp_left fun ⟨m, _, h⟩ => ⟨m, h⟩
  obtain ⟨u1, primrec_snd_unpair⟩ := height_coefficient_bound_main_conjecture_and_valuation_frame hp C (box (n := n))
  have hc := hf.card
  have hA : (c₁ π : ℝ) + |c₂ π| ≤ B (g + n + n₀ + n₁ + N + N + N * N * (N + 1) * N) := by
    refine (le_abs_self _).trans ((hB π).trans (Nat.cast_le.2 (power_bound_formula ?_)))
    have : s * s * (N + 1) * degree_2 X ≤ N * N * (N + 1) * N := by gcongr <;> omega
    show g + n + n₀ + n₁ + N + s + M ≤ _
    omega
  have le (A : ℝ) (hC : A ≤ c₁ π + |c₂ π|) : A * (ht (y ∘ .inl) + 1) ≤
      B (g + n + n₀ + n₁ + N + N + N * N * (N + 1) * N) * (C.H + 1) :=
    mul_le_mul (hC.trans hA) (add_le_add_left primrec_snd_unpair 1) (add_nonneg u1 zero_le_one) (Nat.cast_nonneg _)
  obtain ⟨m, m1, double_poly_map, implication_chain_7⟩ := h₂ π σ y hR F fun t => C.rat _
  refine ⟨N, X, s, b, e, hf, hf.branch, hc, hf.ne, r1, r2,
    (h₁ π σ y .trivial hR).1.trans (le _ (le_add_of_nonneg_right (abs_nonneg _))), m, m1,
    double_poly_map.trans (mul_le_mul_of_nonneg_left (le _ ((le_abs_self _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))))
      (Nat.cast_nonneg _)), fun v frame_derivative_formula hu w hw => ?_⟩
  have hw' := weight_in_range_bounds h₀ h₁' hw
  refine of_target drop_prefix_x proj_omega_action hf.branch (by omega) (hf.submodule_family_from_aux.1.mono hw'.2) hQ (hf.basis w hw).1 frame_derivative_formula hu
    (v.pos (Nat.cast_ne_zero.2 m1)) (le_trans (mul_le_mul_of_nonneg_left ?_ (v.nonneg _)) (implication_chain_7 v frame_derivative_formula))
  exact le_ciSup (f := fun w : weight_set n₀ n₁ => height_bound_valuation_norm_height_bounds v (exponential_weight_set Q (e w)) (wt v b (fun j => (Q j).val X.x) w))
    (Set.finite_range _).bddAbove ⟨w, hw⟩

end bounded_height_framework.algebraic_independence_bounding
