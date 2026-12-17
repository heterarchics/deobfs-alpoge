module

public import Proofs.isometric_displacement_control

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
open normed_smul_metric_space

section Vars
variable {q : ℕ} [NeZero q] {Θ Γ : Type} {X : product_finite_type → ZMod q} {Z : product_finite_type → Θ}

theorem compose_preserves_good_and_independent (hX : proper_analytic_action_data X) (hi : Indep X Z) (f : Θ → ℤ) :
    proper_analytic_action_data (poly_aeval X fun ω => f (Z ω)) ∧ Indep (poly_aeval X fun ω => f (Z ω)) Z :=
  hi.shear_map hX fun c => Equiv.addRight (f c : ZMod q)

omit [NeZero q] in
theorem composed_variable_independent_of_sigma_algebra (f : Θ → ℤ) : measurable_wrt (poly_aeval X fun ω => f (Z ω)) (computable_pair_computable_function_closure_5_2 X Z) := fun _ _ e => by
  simp only [poly_aeval, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

theorem relation_left_projection {A : product_finite_type → Γ} : measurable_wrt A (computable_pair_computable_function_closure_5_2 A Z) := fun _ _ e => (Prod.mk.inj e).1
theorem relation_right_projection {A : product_finite_type → Γ} : measurable_wrt Z (computable_pair_computable_function_closure_5_2 A Z) := fun _ _ e => (Prod.mk.inj e).2
theorem measurable_self : measurable_wrt Z Z := fun _ _ e => e
end Vars

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : bounded_computable_fn W n lam η}
  {q : ℕ} [NeZero q] {j : ℕ} {δ : ℝ} {yo : (product_finite_type → ZMod q) → W.M.F} {Θ : Type} {X : product_finite_type → ZMod q} {Z : product_finite_type → Θ}

theorem group_action_distance_bound_equidistribution_approximation_2 (h : approx_condition_A T j δ yo) (hX : proper_analytic_action_data X) (hi : Indep X Z) {X' : product_finite_type → ZMod q} (hX' : proper_analytic_action_data X')
    (hi' : Indep X' (computable_pair_computable_function_closure_5_2 X Z)) {g : equiv_relabeling_as_monodromy_matrix} (variable_inl : loc_rename g X = fun ω => X ω + X' ω) (h_x_prime_fixed : loc_rename g X' = X') (seq_toM : loc_rename g Z = Z)
    (f : Θ → ℤ) {y : W.M.F} (hy : stabilizer_of_fixed_point Z y) :
    dist (g • (epsilon_bound_v2 η lam • algebraic_zeros_property W X' ⊞₂ (yo (poly_aeval X fun ω => f (Z ω)) ⊞₂ y)))
      (epsilon_bound_v2 η lam • algebraic_zeros_property W X' ⊞₂ (yo (poly_aeval X fun ω => f (Z ω)) ⊞₂ y)) ≤ δ := by
  obtain ⟨hV, -⟩ := compose_preserves_good_and_independent hX hi f
  have fixed_by_all_equiv_implies_in_field : stabilizer_of_fixed_point X' (epsilon_bound_v2 η lam • algebraic_zeros_property W X') := cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 hX'.1) _
  have indicator_weighted_sum_circuit_complexity_encoding : loc_rename g (poly_aeval X fun ω => f (Z ω)) = fun ω => (poly_aeval X fun ω => f (Z ω)) ω + X' ω := funext fun ω => by
    have e₁ : X (g.1.symm ω) = X ω + X' ω := congrFun variable_inl ω
    have e₂ : Z (g.1.symm ω) = Z ω := congrFun seq_toM ω
    simp only [poly_aeval, Function.comp, e₁, e₂, add_right_comm]
  rw [(isometry_and_assoc_independent hi' ((loc_implies_of_map hX'.1).smul _) fixed_by_all_equiv_implies_in_field ((h.eqv.holds_operator_norm_indicator_properties hV).mono (composed_variable_independent_of_sigma_algebra f)) (hy.mono relation_right_projection)).2,
    smul_add_2, smul_add_2, fixed_by_all_equiv_implies_in_field g h_x_prime_fixed, hy g seq_toM, h.eqv g _ hV, indicator_weighted_sum_circuit_complexity_encoding]
  refine (shift_isometry _ _ _ _).trans ?_
  rw [dist_self, add_zero, add2_comm, add2_comm _ (yo (poly_aeval _ _))]
  exact h.up _ _ (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hV, hX', (hi'.mono measurable_self (composed_variable_independent_of_sigma_algebra f)).symm⟩)

theorem main_counting_estimate_with_clipping (h : approx_condition_A T j δ yo) (hX : proper_analytic_action_data X) (hi : Indep X Z) {ι : Type} [Fintype ι] (f : ι → Θ → ℤ) {y : W.M.F}
    (hy : stabilizer_of_fixed_point Z y) {L : valuation_extension_structure W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} {ϑ R τ D : ℝ} {u : W.M.F}
    (hu : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 X Z) u) (hs : bounded_orbit_point L ν ϑ R τ D (computable_pair_computable_function_closure_5_2 X Z) (fun i => yo (poly_aeval X fun ω => f i (Z ω)) ⊞₂ y) u)
    {a : ℝ≥0} (ha : (epsilon_bound_v2 η lam : ℝ) * a ≤ R) (hτ : τ ≤ 3)
    (clip : ∀ X' : product_finite_type → ZMod q, proper_analytic_action_data X' → epsilon_bound_v2 η lam * dist (algebraic_zeros_property W X') ((algebraic_zeros_property W X').is_unit_dilation a) ≤ τ) :
    pairwise_approximate_independence (δ + 2 * τ + D) (transport_point_along_coloring X (proj_onto_config_range X u)) fun X => epsilon_bound_v2 η lam • algebraic_zeros_property W X := by
  obtain ⟨X', hX', hi'⟩ := integer_module_rank_bound (ZMod q) (hX.1.computable_pair_computable_function_closure_5_2 hi.2.1)
  obtain ⟨g, variable_inl, seq_toM⟩ := fiberwise_renaming hX (hi'.shift_assoc hi).2 fun c => Equiv.addRight c.1
  have h_x_prime_fixed : loc_rename g X' = X' := congrArg (Prod.fst ∘ ·) seq_toM
  set x := epsilon_bound_v2 η lam • algebraic_zeros_property W X'
  set witt_index_inr_inr_inr_inl := epsilon_bound_v2 η lam • (algebraic_zeros_property W X').is_unit_dilation a
  have phi_satisfies_property : is_nonpositive_on_special_set x := (loc_implies_of_map hX'.1).smul _
  have fix : stabilizer_of_fixed_point X' x := cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 hX'.1) _
  have range : step_function_bounded_support_probabilistic_independence_bounds witt_index_inr_inr_inr_inl R := ((ball_of_z a _).smul _).mono ha
  have of_target : dist witt_index_inr_inr_inr_inl x ≤ τ := by rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, dist_comm]; exact clip X' hX'
  have indicator_weighted_sum_circuit_complexity_encoding := hs X' (fun _ => x) (fun _ => witt_index_inr_inr_inr_inl) x (L.lift_to_step_function witt_index_inr_inr_inr_inl) g (δ + 2 * τ) hX' hi' (fun _ => ⟨phi_satisfies_property, fix, range, of_target⟩)
    phi_satisfies_property fix ((L.shift_preserves_radius_bound 0).1 (by rwa [L.left_inverse_integrated_degree_energy])) (by simp [L.zero_integrated_degree_energy_2]) (by simp [L.zero_integrated_degree_energy_2])
    (fun _ => by rw [L.left_inverse_integrated_degree_energy]; linarith) (by rw [L.left_inverse_integrated_degree_energy]; linarith) fun i => by
      have shift_isometry_applied := shift_isometry witt_index_inr_inr_inr_inl (yo (poly_aeval X fun ω => f i (Z ω)) ⊞₂ y) x (yo (poly_aeval X fun ω => f i (Z ω)) ⊞₂ y)
      rw [dist_self] at shift_isometry_applied
      linarith [isometric_smul_dist_bound g (witt_index_inr_inr_inr_inl ⊞₂ (yo (poly_aeval X fun ω => f i (Z ω)) ⊞₂ y)) (x ⊞₂ (yo (poly_aeval X fun ω => f i (Z ω)) ⊞₂ y)),
        group_action_distance_bound_equidistribution_approximation_2 h hX hi hX' hi' variable_inl h_x_prime_fixed (congrArg (Prod.snd ∘ ·) seq_toM) (f i) hy]
  have reindexed_sum : loc_rename g (computable_pair_computable_function_closure_5_2 X' X) = computable_pair_computable_function_closure_5_2 X' fun ω => X ω + X' ω :=
    funext fun ω => Prod.ext (congrFun h_x_prime_fixed ω) (congrFun variable_inl ω)
  have proj := (group_action_distance_inequality (g := g) (Z := computable_pair_computable_function_closure_5_2 X' X) (reindexed_sum ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))) (reindexed_sum ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (congrArg₂ _ e₂ e₁)) (x ⊞₂ u)).trans indicator_weighted_sum_circuit_complexity_encoding
  obtain ⟨eqv, self⟩ := equiv_and_proj_fixed_point hX (projection_is_fixed_point X u)
  rw [proj_add_independent_left hi' relation_left_projection phi_satisfies_property fix hu, smul_add_2, fix g h_x_prime_fixed, ← self, eqv g X hX, variable_inl, add2_comm, add2_comm x] at proj
  exact approx_dist_criterion eqv (fun g E hE => by rw [smul_comm, group_action_on g hE.1])
    (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hX, hX', (hi'.mono measurable_self relation_left_projection).symm⟩) proj

end entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
