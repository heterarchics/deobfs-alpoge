module

public import Proofs.box_lift_integral_sums
public import Proofs.cell_distance_bound
public import Proofs.sieve_weighted_measure
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.multidim_sieve_data
public import Proofs.box_approximation_error
public import Proofs.shear_matrix_equidistribution
public import Proofs.bracket_norm_bounds
public import Proofs.product_metric_decomp
public import Proofs.cone_tendsto_product_dist
public import Proofs.projection_norm_lipschitz
public import Proofs.good_regime_bounds
public import Proofs.conditional_expectation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.matrix_word_data

theorem product_dependence_decomposition {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {A : product_finite_type → ∀ α, Γ α} {X : product_finite_type → ∀ α, Δ α} (h : uniform_random_variable (shifted_pair A X)) :
    (∀ α, uniform_random_variable fun o => (A o α, X o α)) ∧ mutually_independent fun α o => (A o α, X o α) := by
  have hu : uniform_random_variable (fun o (α : σ) => (A o α, X o α)) :=
    matrix_word_data.composition_preserves_property_predicate_height_bounds (f := fun p α => (p.1 α, p.2 α))
      (matrix_word_data.equiv_is_valid
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }) _ h
  exact indep_pi_iff.1 hu

theorem sieve_distance_bound_sieve_equidistribution_uniqueness {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {N Q : σ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0}
    (hQ : ∀ α, (N α : ℝ) * sc.T ^ 10 ≤ Q α) (pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T / 2)
    (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (ζ : ∀ α, structure_with_cell_distance_bound w sc (N α) (st α))
    {B : product_finite_type → ∀ α, ZMod (Q α)} {W : product_finite_type → ∀ α, ZMod (N α)} (h_wronskian_vanish : uniform_random_variable (shifted_pair B W)) :
    dist (approximation_data_field_sieve_construction.max_of_equivariance_maps (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun o => zmod_shift_add (B o) (W o)) ⊞₂
        (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B)
      (approximation_data_field_sieve_construction.max_of_equivariance_maps (fun α => (ζ α).toapproximation_data_field_sieve_construction) W ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤
      1 / sc.T * √(Fintype.card σ) := by
  obtain ⟨hcu, hci⟩ := product_dependence_decomposition h_wronskian_vanish
  have hB : uniform_random_variable B := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_wronskian_vanish).1
  have hW : uniform_random_variable W := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_wronskian_vanish).2.1
  have hWs := (indep_pi_iff (E := fun α o => W o α)).1 hW
  have hBs := (indep_pi_iff (E := fun α o => B o α)).1 hB
  have hF : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B = span_of_finset_pairwise Finset.univ fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => B o α :=
    (product_of_local_spaces w.A hBs.2 fun α => (hBs.1 α).1).symm
  rw [one_smul, hF]
  set set_mapped_x : ∀ α, product_finite_type → ZMod (Q α) × ZMod (N α) := fun α o => (B o α, W o α) with four_k_eq
  set x : σ → w.A.M.F := fun α => (J α).Y (shift_label (fun o => B o α) (lift_vec_to_O fun o => W o α)) with hx
  set x' : σ → w.A.M.F := fun α => (ζ α).Y fun o => W o α with hx'
  set f : σ → w.A.M.F := fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => B o α with hf
  have hS : ∀ α, (fun o => zmod_shift_add (B o) (W o) α) = shift_label (fun o => B o α) (lift_vec_to_O fun o => W o α) := by
    intro α
    funext o
    simp [zmod_shift_add, shift_label, lift_vec_to_O]
  have left_kernel_of_one_minus_eps : approximation_data_field_sieve_construction.max_of_equivariance_maps (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun o => zmod_shift_add (B o) (W o)) = span_of_finset_pairwise Finset.univ x := by
    unfold approximation_data_field_sieve_construction.max_of_equivariance_maps
    refine congrArg _ (funext fun α => ?_)
    show (J α).Y _ = _
    rw [hS α]
  have one_point_weighted_sum_probabilistic_independence_bounds : approximation_data_field_sieve_construction.max_of_equivariance_maps (fun α => (ζ α).toapproximation_data_field_sieve_construction) W = span_of_finset_pairwise Finset.univ x' := rfl
  rw [left_kernel_of_one_minus_eps, one_point_weighted_sum_probabilistic_independence_bounds]
  have hmem : ∀ α, x α ∈ zero_valued_set w.A (set_mapped_x α) ∧ x' α ∈ zero_valued_set w.A (set_mapped_x α) ∧
      f α ∈ zero_valued_set w.A (set_mapped_x α) := by
    intro α
    have nested_projection : uniform_random_variable fun o => B o α := hBs.1 α
    have h_dvd_factor : uniform_random_variable fun o => W o α := hWs.1 α
    have hind : Indep (fun o => B o α) (lift_vec_to_O fun o => W o α) :=
      ((indep_pair_iff_probabilistic_independence_bounds_3 (E := fun o => B o α) (E' := fun o => W o α)).1 (hcu α)).2.2.mono
        (fun o o' h => h) (fun o o' h => by simp only [lift_vec_to_O, h])
    have cover_by_balls : uniform_random_variable (shift_label (fun o => B o α) (lift_vec_to_O fun o => W o α)) := entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation.independent_shift_preserves_property nested_projection hind
    have h_finite_4 : measurable_wrt (shift_label (fun o => B o α) (lift_vec_to_O fun o => W o α)) (set_mapped_x α) := fun o o' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [shift_label, lift_vec_to_O]
      rw [h1, h2]
    refine ⟨⟨((J α).fix _ cover_by_balls).mono h_finite_4, (J α).mean _ cover_by_balls⟩,
      ⟨((ζ α).fix _ h_dvd_factor).mono fun o o' h => (Prod.mk.inj h).2, (ζ α).mean _ h_dvd_factor⟩,
      ⟨(W_Z_satisfies_predicate nested_projection.1).mono fun o o' h => (Prod.mk.inj h).1, ?_⟩⟩
    simpa using approximation_data_field_sieve_construction.mean_zero_smul_tower (w := w) (1 : ℝ≥0) _ nested_projection
  have hxf : ∀ α, x α ⊞₂ f α ∈ zero_valued_set w.A (set_mapped_x α) := fun α =>
    ⟨entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds.indep_add_mem (hmem α).1.1 (hmem α).2.2.1, by
      rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have eval_extension : ∀ α, x' α ⊞₂ f α ∈ zero_valued_set w.A (set_mapped_x α) := fun α =>
    ⟨entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds.indep_add_mem (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  rw [(product_dist_and_shift w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    (product_dist_and_shift w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2]
  have hsq := (product_dist_and_shift w.A hci hxf eval_extension).1
  have hcell : ∀ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ≤ 1 / sc.T := fun α =>
    (ζ α).cell (Q α) (hQ α) (pair_second_component α) (J α) (fun o => B o α) (fun o => W o α) (hcu α)
  have valuation_subring_integral : 0 < sc.T := by linarith [sc.sc_T_lower_bound]
  have modular_difference_expression_derivative : dist (span_of_finset_pairwise Finset.univ fun α => x α ⊞₂ f α) (span_of_finset_pairwise Finset.univ fun α => x' α ⊞₂ f α) ^ 2 ≤
      (1 / sc.T * √(Fintype.card σ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsq]
    calc ∑ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ^ 2 ≤ ∑ _α : σ, (1 / sc.T) ^ 2 :=
          Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hcell α) 2
      _ = (1 / sc.T) ^ 2 * Fintype.card σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have h := Real.sqrt_le_sqrt modular_difference_expression_derivative
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h

theorem main_sieve_error_bound_sieve_equidistribution_uniqueness (hS : uniform_nonempty_property) :
    ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (ζ : ∀ α, structure_with_cell_distance_bound w sc (N α) (st α)) (analytic_tangent_kernel_series : ℝ), 2 ≤ analytic_tangent_kernel_series →
      h_j_n_bound_condition e N (|u| * analytic_tangent_kernel_series) 1 →
      matrix_word_data.corner_distance_structure (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N) (lift_zmod_to_box e (fun α => (ζ α).toapproximation_data_field_sieve_construction) u)
        (√(Fintype.card σ) * (5 * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + 10 / sc.T)) := by
  refine ⟨10, ?_⟩
  intro w sc g _ _ Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H h_set_eq_singleton J u _ ζ analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond Z one_point_weighted_sum_probabilistic_independence_bounds
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : 1 ≤ sc.T := by linarith
  have valuation_subring_integral : 0 < sc.T := by linarith
  have aeval_ne_zero_2 : ∀ α, (N α : ℝ) * sc.T ^ 10 ≤ Q α := h_set_eq_singleton.q_lower_bound
  have h_iterate_lower_bound : ∀ α, (N α : ℝ) * sc.T ^ 8 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) (Nat.cast_nonneg _)) (aeval_ne_zero_2 α)
  have pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T / 2 := fun α => (h_set_eq_singleton.log_q_bound_4 α).trans (by linarith)
  obtain ⟨B', hB', h_indep_59⟩ := exists_independent_rename (∀ α, ZMod (Q α)) one_point_weighted_sum_probabilistic_independence_bounds.1
  have h_omega_bound_2 : uniform_random_variable (shifted_pair B' Z) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hB', one_point_weighted_sum_probabilistic_independence_bounds, h_indep_59⟩
  obtain ⟨B, h_wronskian_vanish, hrel, h_exists_f_2⟩ := box_approximation_error.box_approximation_with_error w e u h_j_le_span hT sieve_nonzero_cond h_iterate_lower_bound B' Z h_omega_bound_2
  have hB : uniform_random_variable B := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_wronskian_vanish).1
  have h_support_subset_6 : Indep Z B :=
    ((indep_pair_iff_probabilistic_independence_bounds_3.1 h_wronskian_vanish).2.2.mono (fun o o' h => h) (fun o o' h => (e.rel_update u).injective h)).symm
  have hcell : (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z =
      preserves_truncation Z (approximation_data_field_sieve_construction.max_of_equivariance_maps (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun o => zmod_shift_add (B o) (e.rel_update u (Z o))) ⊞₂
        (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') := by
    rw [step_intersection, approximation_data_field_sieve_construction.proj_y_action_decomp_via_proj _ B' Z h_omega_bound_2]
    have existence_special_eigenvector : (fun o => e.rel_update u (zmod_shift_add (B' o) (Z o))) = fun o => zmod_shift_add (B o) (e.rel_update u (Z o)) :=
      funext hrel
    show preserves_truncation Z (approximation_data_field_sieve_construction.max_of_equivariance_maps (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun o => e.rel_update u (zmod_shift_add (B' o) (Z o))) ⊞₂
      (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => B' o) = _
    rw [existence_special_eigenvector]
  have h_nonpositive_5 : is_nonpositive_on_special_set ((lift_zmod_to_box e (fun α => (ζ α).toapproximation_data_field_sieve_construction) u).Y Z) :=
    zero_norm_implies_special_property ((lift_zmod_to_box e (fun α => (ζ α).toapproximation_data_field_sieve_construction) u).mean Z one_point_weighted_sum_probabilistic_independence_bounds)
  have left_cancellation_x : preserves_truncation Z (approximation_data_field_sieve_construction.max_of_equivariance_maps (fun α => (ζ α).toapproximation_data_field_sieve_construction) (fun o => e.rel_update u (Z o)) ⊞₂
      (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) = approximation_data_field_sieve_construction.max_of_equivariance_maps (fun α => (ζ α).toapproximation_data_field_sieve_construction) (fun o => e.rel_update u (Z o)) :=
    spectral_character_approximation.jacobian_chart_compatibility_lifting.bracket_projection_recovers_original w.A.toadmissible_structure_entropy_decomposition_determinant one_point_weighted_sum_probabilistic_independence_bounds.1 hB.1 h_support_subset_6 h_nonpositive_5 ((lift_zmod_to_box e (fun α => (ζ α).toapproximation_data_field_sieve_construction) u).fix Z one_point_weighted_sum_probabilistic_independence_bounds) 1
  show dist ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z) ((lift_zmod_to_box e (fun α => (ζ α).toapproximation_data_field_sieve_construction) u).Y Z) ≤ _
  rw [hcell]
  change dist _ (approximation_data_field_sieve_construction.max_of_equivariance_maps (fun α => (ζ α).toapproximation_data_field_sieve_construction) (fun o => e.rel_update u (Z o))) ≤ _
  rw [← left_cancellation_x]
  refine (field_lifting_and_implicit_function.map_is_lipschitz_projection_norm_quasirandom_bounds Z _ _).trans ?_
  have h1 : ∀ P : w.A.M.F, dist (P ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') (P ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤
      dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) := fun P => by
    rw [one_smul, one_smul]
    exact (op_lipschitz _ _ _ _).trans (by rw [dist_self, zero_add])
  have h2 := sieve_distance_bound_sieve_equidistribution_uniqueness aeval_ne_zero_2 pair_second_component J ζ h_wronskian_vanish
  refine (dist_triangle _ (approximation_data_field_sieve_construction.max_of_equivariance_maps (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun o => zmod_shift_add (B o) (e.rel_update u (Z o))) ⊞₂
    (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) _).trans ?_
  refine (add_le_add (h1 _) h2).trans ?_
  have hM := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  have hϖ := Real.sqrt_nonneg (10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series)
  have h5 : 5 / sc.T ≤ 10 / sc.T := div_le_div_of_nonneg_right (by norm_num) valuation_subring_integral.le
  calc dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) + 1 / sc.T * √(Fintype.card σ)
      ≤ √(Fintype.card σ) * (4 * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + 4 / sc.T) + 1 / sc.T * √(Fintype.card σ) := by
        linarith
    _ = √(Fintype.card σ) * (4 * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + 5 / sc.T) := by ring
    _ ≤ √(Fintype.card σ) * (5 * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + 10 / sc.T) :=
        mul_le_mul_of_nonneg_left (by linarith) hM

end spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness
