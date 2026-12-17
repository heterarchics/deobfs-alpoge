module

public import Proofs.independent_sigma_algebra

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
open normed_smul_metric_space

variable {Γ Δ Θ : Type}

theorem indep_pair_projection {Γ' : Type} {A : product_finite_type → Γ} {B : product_finite_type → Δ} {Z : product_finite_type → Γ'} (hA : measurable_wrt A Z) (hB : measurable_wrt B Z) :
    measurable_wrt (computable_pair_computable_function_closure_5_2 A B) Z := fun _ _ e => Prod.ext (hA _ _ e) (hB _ _ e)

theorem indep_mixed_product {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {A : product_finite_type → Γ} {B : product_finite_type → Δ} {Z : product_finite_type → Θ}
    (hA : Indep A (computable_pair_computable_function_closure_5_2 B Z)) (hB : Indep B Z) {a b y d : W.M.F} (nonarchimedean_valuation_sum_bound : is_nonpositive_on_special_set a) (fa : stabilizer_of_fixed_point A a) (nb : is_nonpositive_on_special_set b)
    (fb : stabilizer_of_fixed_point B b) (fin_rank_congruence : stabilizer_of_fixed_point Z y) (fd : stabilizer_of_fixed_point Z d) : (a ⊞₂ b) ⊞₂ (y ⊞₂ d) = (a ⊞₂ y) ⊞₂ (b ⊞₂ d) := by
  have h_eq_13 : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 B Z) b := fb.mono relation_left_projection
  have h_exists_6 : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 B Z) y := fin_rank_congruence.mono relation_right_projection
  have adjoin_finite_dim : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 B Z) d := fd.mono relation_right_projection
  rw [← (isometry_and_assoc_independent hA nonarchimedean_valuation_sum_bound fa h_eq_13 (cond_set_closed_add h_exists_6 adjoin_finite_dim)).2, ← (isometry_and_assoc_independent hA nonarchimedean_valuation_sum_bound fa h_exists_6 (cond_set_closed_add h_eq_13 adjoin_finite_dim)).2,
    add2_comm y (b ⊞₂ d), ← (isometry_and_assoc_independent hB nb fb fd fin_rank_congruence).2, add2_comm d]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : bounded_computable_fn W n lam η}
  {j : ℕ} {E₁ E₂ : product_finite_type → ZMod (p ^ n)}

abbrev local_height (T : bounded_computable_fn W n lam η) (j : ℕ) (E₁ E₂ : product_finite_type → ZMod (p ^ n)) (s : ℤ) : W.M.F :=
  T.q j (linear_form_shift E₁ E₂ s) ⊞₂ epsilon_bound_v2 η lam • T.G j E₂

omit [Fact p.Prime] in
theorem combined_seq_properties {Z : product_finite_type → Θ} (h₁ : proper_analytic_action_data E₁) (hi : Indep E₁ (computable_pair_computable_function_closure_5_2 E₂ Z)) (s : ℤ) :
    proper_analytic_action_data (linear_form_shift E₁ E₂ s) ∧ Indep (linear_form_shift E₁ E₂ s) (computable_pair_computable_function_closure_5_2 E₂ Z) :=
  hi.shear_map h₁ fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c.1)

theorem combined_seq_pair_property (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂)) (s : ℤ) : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (linear_form_shift E₁ E₂ s) E₂) := by
  obtain ⟨h₁, h₂, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h
  obtain ⟨u, i⟩ := combined_seq_properties h₁ (hi.mono measurable_self (indep_pair_projection measurable_self measurable_self)) s
  exact indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨u, h₂, i.mono measurable_self relation_left_projection⟩

theorem aux_element_nonzero_and_distributed (hj : j < n) (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂)) (s : ℤ) :
    is_nonpositive_on_special_set (local_height T j E₁ E₂ s) ∧ stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 E₁ E₂) (local_height T j E₁ E₂ s) := by
  obtain ⟨u, h₂, i⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property h s)
  have scale_integer_matrix := (T.h_eqv_measurable j hj).eqv.holds_operator_norm_indicator_properties u
  have constraint_function := cond_set_closed_smul ((T.S_G_is j hj.le).eqv.holds_operator_norm_indicator_properties h₂) (epsilon_bound_v2 η lam)
  refine ⟨(norm_and_null_independent_shift i ((T.h_eqv_measurable j hj).phi_satisfies_property _ u) scale_integer_matrix constraint_function).2 (((T.S_G_is j hj.le).phi_satisfies_property _ h₂).smul _),
    cond_set_closed_add (scale_integer_matrix.mono fun _ _ e => ?_) (constraint_function.mono relation_right_projection)⟩
  simp only [linear_form_shift, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

variable {q : ℕ} [NeZero q] {δ : ℝ} {yo : (product_finite_type → ZMod q) → W.M.F} {X : product_finite_type → ZMod q} {Z : product_finite_type → Θ}

abbrev project_x (p n : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ n) := (x.val : ZMod (p ^ n))

theorem dist_bound_under_translation_equidistribution_approximation_2 (hj : j < n) (h : approx_condition_A T j δ yo) (hX : proper_analytic_action_data X) (hi : Indep X Z) {E : product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data E)
    (lift_to_zmod_p_pow : measurable_wrt E Z) (h₁ : proper_analytic_action_data E₁) (h₂ : proper_analytic_action_data E₂) (i₁ : Indep E₁ (computable_pair_computable_function_closure_5_2 E₂ (computable_pair_computable_function_closure_5_2 X Z))) (i₂ : Indep E₂ (computable_pair_computable_function_closure_5_2 X Z))
    {g : equiv_relabeling_as_monodromy_matrix} (g₁ : loc_rename g E₁ = fun ω => E₁ ω + project_x p n (X ω)) (g₂ : loc_rename g E₂ = fun ω => E₂ ω + E ω)
    (seq_toM : loc_rename g (computable_pair_computable_function_closure_5_2 X Z) = computable_pair_computable_function_closure_5_2 X Z) (s : ℤ) (f : Θ → ℤ) {τ κ : ℝ}
    (wrap : probability_x (fun ω => project_x p n (X ω) + s * E ω ≠ project_x p n (poly_aeval X (fun ω => f (Z ω)) ω)) ≤ τ)
    (mod : ∀ L L', proper_analytic_action_data L → proper_analytic_action_data L' → probability_x (fun ω => L ω ≠ L' ω) ≤ τ → dist (T.q j L) (T.q j L') ≤ κ) :
    dist (g • (local_height T j E₁ E₂ s ⊞₂ (yo (poly_aeval X fun ω => f (Z ω)) ⊞₂ epsilon_bound_v2 η lam • T.G j E)))
      (local_height T j E₁ E₂ s ⊞₂ (yo (poly_aeval X fun ω => f (Z ω)) ⊞₂ epsilon_bound_v2 η lam • T.G j E)) ≤ δ + κ := by
  obtain ⟨hV, -⟩ := compose_preserves_good_and_independent hX hi f
  obtain ⟨hL, iL⟩ := combined_seq_properties h₁ i₁ s
  set V := poly_aeval X fun ω => f (Z ω)
  have perm_invariant_family_pointwise : measurable_wrt V (computable_pair_computable_function_closure_5_2 X Z) := composed_variable_independent_of_sigma_algebra f
  have h_finitely_generated_2 : measurable_wrt E (computable_pair_computable_function_closure_5_2 X Z) := fun _ _ e => lift_to_zmod_p_pow _ _ (Prod.mk.inj e).2
  have W_to_V_ring_hom : Indep (linear_form_shift E₁ E₂ s) V := iL.mono measurable_self fun _ _ e => perm_invariant_family_pointwise _ _ (Prod.mk.inj e).2
  have q := T.h_eqv_measurable j hj
  have G := T.S_G_is j hj.le
  have fin_rank_congruence : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 X Z) (yo V) := (h.eqv.holds_operator_norm_indicator_properties hV).mono perm_invariant_family_pointwise
  have fd : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 X Z) (epsilon_bound_v2 η lam • T.G j E) := cond_set_closed_smul ((G.eqv.holds_operator_norm_indicator_properties hE).mono h_finitely_generated_2) _
  have flat := (T.h_le_refl j hj.le).smul (epsilon_bound_v2 η lam) E₂ E (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨h₂, hE, i₂.mono measurable_self h_finitely_generated_2⟩)
  rw [indep_mixed_product iL i₂ (q.phi_satisfies_property _ hL) (q.eqv.holds_operator_norm_indicator_properties hL) ((G.phi_satisfies_property _ h₂).smul _) (cond_set_closed_smul (G.eqv.holds_operator_norm_indicator_properties h₂) _) fin_rank_congruence fd,
    smul_add_2, smul_add_2, smul_add_2, fin_rank_congruence g seq_toM, fd g seq_toM, q.eqv g _ hL, smul_comm g, G.eqv g _ h₂, g₂, flat]
  refine (shift_isometry _ _ _ _).trans ?_
  have shift := h.eval_composed_with_w_nonzero V hV _ hL W_to_V_ring_hom
  have hL' : proper_analytic_action_data fun ω => linear_form_shift E₁ E₂ s ω + project_x p n (V ω) := (W_to_V_ring_hom.shear_map hL fun c => Equiv.addRight (project_x p n c)).1
  have of_target := mod _ _ (hL.loc_rename g) hL' (le_of_eq_of_le (congrArg probability_x (funext fun ω => ?_)) wrap)
  · have triangular_map := shift_isometry (T.q j (loc_rename g (linear_form_shift E₁ E₂ s))) (yo V) (T.q j fun ω => linear_form_shift E₁ E₂ s ω + project_x p n (V ω)) (yo V)
    rw [dist_self] at triangular_map ⊢
    linarith [dist_triangle (T.q j (loc_rename g (linear_form_shift E₁ E₂ s)) ⊞₂ yo V)
      ((T.q j fun ω => linear_form_shift E₁ E₂ s ω + project_x p n (V ω)) ⊞₂ yo V) (T.q j (linear_form_shift E₁ E₂ s) ⊞₂ yo V)]
  · have e₁ : E₁ (g.1.symm ω) = E₁ ω + project_x p n (X ω) := congrFun g₁ ω
    have e₂ : E₂ (g.1.symm ω) = E₂ ω + E ω := congrFun g₂ ω
    have e : loc_rename g (linear_form_shift E₁ E₂ s) ω = linear_form_shift E₁ E₂ s ω + (project_x p n (X ω) + s * E ω) := by
      simp only [linear_form_shift, Function.comp, e₁, e₂]
      ring
    rw [e, ne_eq, add_right_inj]

omit [NeZero q] in
theorem dist_bound_simplified_equidistribution_approximation (hj : j < n) (h₁ : proper_analytic_action_data E₁) (h₂ : proper_analytic_action_data E₂) (i₁ : Indep E₁ (computable_pair_computable_function_closure_5_2 E₂ (computable_pair_computable_function_closure_5_2 X Z)))
    (i₂ : Indep E₂ (computable_pair_computable_function_closure_5_2 X Z)) {g : equiv_relabeling_as_monodromy_matrix} (g₁ : loc_rename g E₁ = fun ω => E₁ ω + project_x p n (X ω)) (variable_inl : loc_rename g X = X)
    {u : W.M.F} (hu : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 X Z) u) :
    dist (T.q j (fun ω => E₁ ω + project_x p n (X ω)) ⊞₂ proj_onto_config_range X u) (T.q j E₁ ⊞₂ proj_onto_config_range X u) ≤
      dist (g • (local_height T j E₁ E₂ 0 ⊞₂ u)) (local_height T j E₁ E₂ 0 ⊞₂ u) := by
  have q := T.h_eqv_measurable j hj
  have G := T.S_G_is j hj.le
  have constraint_function : stabilizer_of_fixed_point E₂ (epsilon_bound_v2 η lam • T.G j E₂) := cond_set_closed_smul (G.eqv.holds_operator_norm_indicator_properties h₂) _
  have zero : linear_form_shift E₁ E₂ 0 = E₁ := funext fun ω => by simp [linear_form_shift]
  have reindexed_sum : loc_rename g (computable_pair_computable_function_closure_5_2 E₁ X) = computable_pair_computable_function_closure_5_2 (fun ω => E₁ ω + project_x p n (X ω)) X :=
    funext fun ω => Prod.ext (congrFun g₁ ω) (congrFun variable_inl ω)
  have proj := group_action_distance_inequality (g := g) (Z := computable_pair_computable_function_closure_5_2 E₁ X) (reindexed_sum ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ (congrArg _ e₂.symm)))) e₂) (reindexed_sum ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (congrArg₂ _ e₁ (congrArg _ e₂)) e₂) (local_height T j E₁ E₂ 0 ⊞₂ u)
  refine le_of_eq_of_le ?_ proj
  rw [local_height, zero, ← (isometry_and_assoc_independent i₁ (q.phi_satisfies_property _ h₁) (q.eqv.holds_operator_norm_indicator_properties h₁) (constraint_function.mono relation_left_projection) (hu.mono relation_right_projection)).2,
    proj_add_two_independent i₁ i₂ relation_left_projection (q.phi_satisfies_property _ h₁) (q.eqv.holds_operator_norm_indicator_properties h₁) ((G.phi_satisfies_property _ h₂).smul _) constraint_function hu, smul_add_2, q.eqv g _ h₁, g₁,
    projection_is_fixed_point X u g variable_inl]

theorem main_equidistribution_result_equidistribution_approximation (hj : j < n) (h : approx_condition_A T j δ yo) (hX : proper_analytic_action_data X) (hi : Indep X Z) {ε : Θ → ZMod (p ^ n)}
    (hE : proper_analytic_action_data fun ω => ε (Z ω)) {ι : Type} [Fintype ι] (c : ι → ℤ) (f : ι → Θ → ℤ) {y : W.M.F}
    {L : valuation_extension_structure W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} (hν : ∀ i, ν i = c i) {ϑ R τ τ' κ D : ℝ}
    {u : W.M.F} (hu : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 X Z) u)
    (hs : bounded_orbit_point L ν ϑ R τ D (computable_pair_computable_function_closure_5_2 X Z) (fun i => yo (poly_aeval X fun ω => f i (Z ω)) ⊞₂ y) u)
    (hy : dist y (epsilon_bound_v2 η lam • T.G j fun ω => ε (Z ω)) ≤ τ) {a : ℝ≥0} (ha : (a : ℝ) ≤ R)
    (clip : ∀ E₁ E₂ s, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂) → dist (local_height T j E₁ E₂ s) ((local_height T j E₁ E₂ s).is_unit_dilation a) ≤ τ)
    (def_X : ∀ E₁ E₂, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂) → ∃ χ : step_function_structure_entropy_decomposition_determinant L.S, step_function_bounded_support_probabilistic_independence_bounds χ R ∧ L.integrated_degree χ ≠ ∞ ∧ ϑ * (L.integrated_degree χ).toReal ≤ 1 ∧
      ∀ s : ℤ, dist (L.eval_bind_one_eq_compose (s : AlgebraicClosure (ZMod p)) χ) (local_height T j E₁ E₂ s) ≤ 3)
    (wrap : ∀ i, probability_x (fun ω => project_x p n (X ω) + c i * ε (Z ω) ≠ project_x p n (poly_aeval X (fun ω => f i (Z ω)) ω)) ≤ τ')
    (mod : ∀ L L', proper_analytic_action_data L → proper_analytic_action_data L' → probability_x (fun ω => L ω ≠ L' ω) ≤ τ' → dist (T.q j L) (T.q j L') ≤ κ)
    (X' : product_finite_type → ZMod q) (hX' : proper_analytic_action_data X') :
    approximate_independence_bound (δ + κ + 4 * τ + D) (T.q j) X' (project_x p n) (transport_point_along_coloring X (proj_onto_config_range X u) X') := by
  obtain ⟨E₂, h₂, i₂⟩ := integer_module_rank_bound (ZMod (p ^ n)) (hX.1.computable_pair_computable_function_closure_5_2 hi.2.1)
  obtain ⟨E₁, h₁, i₁⟩ := integer_module_rank_bound (ZMod (p ^ n)) (h₂.1.computable_pair_computable_function_closure_5_2 i₂.2.1)
  have h₁₂ : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂) := indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨h₁, h₂, i₁.mono measurable_self relation_left_projection⟩
  have i₁₂ := (i₁.shift_assoc i₂).1
  obtain ⟨g, next_n_formula, seq_toM⟩ := fiberwise_renaming h₁₂ i₁₂ fun z => Equiv.addRight (project_x p n z.1, ε z.2)
  have g₁ : loc_rename g E₁ = fun ω => E₁ ω + project_x p n (X ω) := congrArg (Prod.fst ∘ ·) next_n_formula
  have g₂ : loc_rename g E₂ = fun ω => E₂ ω + ε (Z ω) := congrArg (Prod.snd ∘ ·) next_n_formula
  obtain ⟨χ, range, fin, dg, of_target⟩ := def_X E₁ E₂ h₁₂
  have indicator_weighted_sum_circuit_complexity_encoding := hs (computable_pair_computable_function_closure_5_2 E₁ E₂) (fun i => local_height T j E₁ E₂ (c i)) (fun i => (local_height T j E₁ E₂ (c i)).is_unit_dilation a)
    (local_height T j E₁ E₂ 0) χ g (δ + κ + 4 * τ) h₁₂ i₁₂ (fun i => ⟨(aux_element_nonzero_and_distributed hj h₁₂ _).1, (aux_element_nonzero_and_distributed hj h₁₂ _).2,
      (ball_of_z a _).mono ha, dist_comm _ _ |>.trans_le (clip E₁ E₂ _ h₁₂)⟩) (aux_element_nonzero_and_distributed hj h₁₂ 0).1
    (aux_element_nonzero_and_distributed hj h₁₂ 0).2 range fin dg (fun i => hν i ▸ of_target (c i)) (by simpa using of_target 0) fun i => by
      set v := yo (poly_aeval X fun ω => f i (Z ω))
      have inner := shift_isometry v y v (epsilon_bound_v2 η lam • T.G j fun ω => ε (Z ω))
      have rank_one_matrix_map := shift_isometry ((local_height T j E₁ E₂ (c i)).is_unit_dilation a) (v ⊞₂ y) (local_height T j E₁ E₂ (c i))
        (v ⊞₂ epsilon_bound_v2 η lam • T.G j fun ω => ε (Z ω))
      rw [dist_self] at inner
      rw [dist_comm (step_function_structure_entropy_decomposition_determinant.is_unit_dilation _ _)] at rank_one_matrix_map
      linarith [isometric_smul_dist_bound g ((local_height T j E₁ E₂ (c i)).is_unit_dilation a ⊞₂ (v ⊞₂ y))
        (local_height T j E₁ E₂ (c i) ⊞₂ (v ⊞₂ epsilon_bound_v2 η lam • T.G j fun ω => ε (Z ω))), clip E₁ E₂ (c i) h₁₂,
        dist_bound_under_translation_equidistribution_approximation_2 hj h hX hi hE (fun _ _ e => congrArg ε e) h₁ h₂ i₁ i₂ g₁ g₂ seq_toM (c i) (f i) (wrap i) mod]
  obtain ⟨eqv, self⟩ := equiv_and_proj_fixed_point hX (projection_is_fixed_point X u)
  refine equivariance_perturbation_bound (T.h_eqv_measurable j hj).eqv eqv (E := E₁) (X := X) (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨h₁, hX, i₁.mono measurable_self
    fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩) ?_ X' hX'
  rw [self]
  exact (dist_bound_simplified_equidistribution_approximation hj h₁ h₂ i₁ i₂ g₁ (congrArg (Prod.fst ∘ ·) seq_toM) hu).trans indicator_weighted_sum_circuit_complexity_encoding

end entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
