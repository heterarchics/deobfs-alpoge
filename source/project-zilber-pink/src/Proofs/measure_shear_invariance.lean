import Proofs.lattice_approximation_construction_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

private theorem pairwise_independent_mod_p_j {L L' : saturation_set → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data (pair_height_add L L')) :
    proper_analytic_action_data (pair_height_add (distribution_concentration_property p 0 ∘ L) (distribution_concentration_property p 0 ∘ L')) ∧ proper_analytic_action_data (pair_height_add (divide_to_zmod_p_pow_j p j ∘ L) (divide_to_zmod_p_pow_j p j ∘ L')) ∧
      Indep (pair_height_add (distribution_concentration_property p 0 ∘ L) (distribution_concentration_property p 0 ∘ L')) (pair_height_add (divide_to_zmod_p_pow_j p j ∘ L) (divide_to_zmod_p_pow_j p j ∘ L')) :=
  indep_pair_iff_probabilistic_independence_bounds_3.1 ((bijective_map_preserves_independent hL ((digit_trunc_bijective j).prodMap (digit_trunc_bijective j))).comp
    (equiv_is_measurable (Equiv.prodProdProdComm _ _ _ _)))

private theorem scaling_additivity_of_measure [W.IsDense] (c : ℝ≥0) {L L' : saturation_set → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data (pair_height_add L L'))
    {x y : W.M.F} (hx : stabilizer_of_coloring (divide_to_zmod_p_pow_j p j ∘ L) x) (hy : stabilizer_of_coloring (divide_to_zmod_p_pow_j p j ∘ L') y) :
    (c • gamma_condition W (distribution_concentration_property p 0 ∘ L) ⊞₂ x) ⊞₂ (c • gamma_condition W (distribution_concentration_property p 0 ∘ L') ⊞₂ y) =
      c • gamma_condition W (pair_height_add (distribution_concentration_property p 0 ∘ L) (distribution_concentration_property p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    c • gamma_condition W (pair_height_add (distribution_concentration_property p 0 ∘ L) (distribution_concentration_property p 0 ∘ L')) ⊞₂ (x ⊞₂ y) =
      (c • gamma_condition W (pair_height_add (distribution_concentration_property p 0 ∘ L) (distribution_concentration_property p 0 ∘ L')) ⊞₂ x) ⊞₂ y := by
  obtain ⟨low, -, ind⟩ := pairwise_independent_mod_p_j hL
  obtain ⟨e, e', iterated_covering_nonvanishing⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 low
  have hx := hx.mono (array_satisfies_property_with_shift _ (divide_to_zmod_p_pow_j p j ∘ L'))
  have hy := hy.mono (Z_satisfies_property_with_shift (divide_to_zmod_p_pow_j p j ∘ L) _)
  have submatrix_2 : c • gamma_condition W (pair_height_add (distribution_concentration_property p 0 ∘ L) (distribution_concentration_property p 0 ∘ L')) =
      c • gamma_condition W (distribution_concentration_property p 0 ∘ L) ⊞₂ c • gamma_condition W (distribution_concentration_property p 0 ∘ L') := by
    rw [(indep_pair_map_add_and_orthogonal iterated_covering_nonvanishing).1, box_equivariant]
  refine ⟨?_, (dist_add_indep_eq ind ((loc_implies_of_construction low.1).smul c) (measurable_smul_closed (W_Z_satisfies_predicate low.1) c) hx hy).2⟩
  rw [submatrix_2]
  exact (pythagorean_indep_families ind ((loc_implies_of_construction e.1).smul c) ((loc_implies_of_construction e'.1).smul c) (submatrix_2 ▸ (loc_implies_of_construction low.1).smul c)
    (measurable_smul_closed ((W_Z_satisfies_predicate e.1).mono (array_satisfies_property_with_shift _ _)) c) (measurable_smul_closed ((W_Z_satisfies_predicate e'.1).mono (Z_satisfies_property_with_shift _ _)) c) hx hy).2.2

private theorem mod_p_j_multiplication_error_bilinear (s : ℤ) : ∃ κ : ZMod p × ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    divide_to_zmod_p_pow_j p j (x + (s : ZMod (p ^ (j + 1))) * y) = divide_to_zmod_p_pow_j p j x + (s : ZMod (p ^ j)) * divide_to_zmod_p_pow_j p j y + κ (distribution_concentration_property p 0 x, distribution_concentration_property p 0 y) := by
  obtain ⟨κ₁, h₁⟩ := trunc_additive_cocycle (p := p) j
  obtain ⟨κ₂, h₂⟩ := trunc_mul_cocycle (p := p) j (s : ZMod (p ^ (j + 1)))
  refine ⟨fun a => κ₁ a.1 (distribution_concentration_property p 0 (s : ZMod (p ^ (j + 1))) * a.2) + κ₂ a.2, fun x y => ?_⟩
  rw [h₁, h₂, digit_zero_multiplicative_probabilistic_independence_bounds_3, equals_cast_hom (Nat.le_succ j), map_intCast]
  ring

private theorem measure_invariant_under_shear (A₁ A₂ : saturation_set → ZMod (p ^ (j + 1))) (s : ℤ) :
    gamma_condition W (pair_height_add (distribution_concentration_property p 0 ∘ height_inv_real_le_two A₁ A₂ s) (distribution_concentration_property p 0 ∘ A₂)) = gamma_condition W (pair_height_add (distribution_concentration_property p 0 ∘ A₁) (distribution_concentration_property p 0 ∘ A₂)) := by
  refine W_eq_of_mutual_equiv (fun _ _ e => ?_) fun _ _ e => ?_ <;>
    simp only [pair_height_add, height_inv_real_le_two, Prod.mk.injEq, Function.comp, digit_zero_additive_probabilistic_independence_bounds_3, digit_zero_multiplicative_probabilistic_independence_bounds_3] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨by simpa [e.2] using e.1, e.2⟩

theorem pre_composition_identity_lattice_approximation_construction_3 : pre_composition_identity_lattice_approximation_construction_2 := by
  intro p _ _ W _ j c x x' hx hxF hx' A₁ A₂ hA s
  have hL := uniformity_scaled_pair hA s
  obtain ⟨-, h_pairwise_indep_mod_p, -⟩ := pairwise_independent_mod_p_j hL
  obtain ⟨h_basis_ext_2, sum_problem_instance_parameters, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_pairwise_indep_mod_p
  obtain ⟨low, high, ind⟩ := pairwise_independent_mod_p_j hA
  obtain ⟨-, h_indep_bound_6, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 high
  obtain ⟨s₁, s₂⟩ := scaling_additivity_of_measure c hL (hx.eqv.span_implies h_basis_ext_2) (hx'.eqv.span_implies sum_problem_instance_parameters)
  obtain ⟨κ, hκ⟩ := mod_p_j_multiplication_error_bilinear (p := p) (j := j) s
  set representable_by_polynomial := pair_height_add (distribution_concentration_property p 0 ∘ A₁) (distribution_concentration_property p 0 ∘ A₂)
  set H := height_inv_real_le_two (divide_to_zmod_p_pow_j p j ∘ A₁) (divide_to_zmod_p_pow_j p j ∘ A₂) s
  have uH : proper_analytic_action_data H := (indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair high s)).1
  have vanishing_condition_set : measurable_wrt H (pair_height_add (divide_to_zmod_p_pow_j p j ∘ A₁) (divide_to_zmod_p_pow_j p j ∘ A₂)) := scaled_difference_preserves_property (array_satisfies_property_with_shift _ _) (Z_satisfies_property_with_shift _ _) s
  have d_n_times_sum_squared_plus_one : divide_to_zmod_p_pow_j p j ∘ height_inv_real_le_two A₁ A₂ s = fun ω => H ω + κ (representable_by_polynomial ω) := funext fun ω => hκ (A₁ ω) (A₂ ω)
  have carry : c • gamma_condition W representable_by_polynomial ⊞₂ x (fun ω => H ω + κ (representable_by_polynomial ω)) = c • gamma_condition W representable_by_polynomial ⊞₂ x H := by
    rw [op_commutativity, le_implies_shift_invariance hx.eqv hxF uH (ind.symm.mono vanishing_condition_set fun _ _ e => e) κ, op_commutativity]
  show (c • gamma_condition W (distribution_concentration_property p 0 ∘ height_inv_real_le_two A₁ A₂ s) ⊞₂ x (divide_to_zmod_p_pow_j p j ∘ height_inv_real_le_two A₁ A₂ s)) ⊞₂
      (c • gamma_condition W (distribution_concentration_property p 0 ∘ A₂) ⊞₂ x' (divide_to_zmod_p_pow_j p j ∘ A₂)) = _
  rw [s₁, s₂, measure_invariant_under_shear, d_n_times_sum_squared_plus_one, carry]
  exact (dist_add_indep_eq ind ((loc_implies_of_construction low.1).smul c) (measurable_smul_closed (W_Z_satisfies_predicate low.1) c) ((hx.eqv.span_implies uH).mono vanishing_condition_set)
    ((hx'.eqv.span_implies h_indep_bound_6).mono (Z_satisfies_property_with_shift _ _))).2.symm

end bounded_height_framework.E.lattice_approximation_construction
