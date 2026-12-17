module
public import Proofs.sieve_weighted_indicator
public import Proofs.pointwise_sum_distance
public import Proofs.additive_combinatorics_sieve_9
public import Proofs.zmod_density_equidistribution
public import Proofs.convex_finsum_properties
public import Proofs.norm_lattice_join
public import Proofs.conditional_expectation
public import Proofs.good_regime_eventual_bounds
public import Proofs.midpoint_distance_identities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.path_x
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space katet_metric_space spectral_character_approximation.normalization_structure

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

theorem equiv_sum_scaled_eqv {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {m : ℕ} [NeZero m] (θ : ℝ≥0)
    {yp : (product_finite_type → σ → ZMod m) → W.M.F} (hy : Eqv yp) :
    Eqv fun E : product_finite_type → σ → ZMod m => span_of_finset_pairwise Finset.univ (fun α => θ • kernel_quotient_path_construction W fun o => E o α) ⊞₂ yp E := by
  intro g E hE
  simp only
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action, ← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, ← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, smul_finite_sum,
    hy g E hE]
  congr 1
  refine finset_sum_congr_modular_pair_constructions fun α _ => ?_
  rw [smul_comm, W_equivariance g (Loc.pair_relation_base hE.1 fun o o' h => by rw [h])]
  rfl

private theorem indep_cross_term_vanishes {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {Γ Δ : Type} {Z : product_finite_type → Γ}
    {Z' : product_finite_type → Δ} (h : Indep Z Z') {N u : W.M.F} (hN : is_nonpositive_on_special_set N) (nf_exists : stabilizer_of_coloring Z N) (hu : stabilizer_of_coloring Z' u) : inner_product_form N u = 0 := by
  have e := convex_finset_sum_and_digit_independence.inner_bary_indep h hN nf_exists (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds Z') hu
  rwa [op_zero_right, zero_cone_shift_subtraction_properties] at e

private theorem indep_rearrangement_zmod_approximation_bounds {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {Γ Δ : Type} {Z : product_finite_type → Γ}
    {Z' : product_finite_type → Δ} (h : Indep Z Z') {N a M y : W.M.F} (hN : is_nonpositive_on_special_set N) (nf_exists : stabilizer_of_coloring Z N) (ha : stabilizer_of_coloring Z' a)
    (hM : stabilizer_of_coloring Z' M) (hy : stabilizer_of_coloring Z' y) : a ⊞₂ ((M ⊞₂ N) ⊞₂ y) = N ⊞₂ (a ⊞₂ (M ⊞₂ y)) := by
  have hz : stabilizer_of_coloring Z' (M ⊞₂ y) := sieve_projection_bounds.indep_add_mem hM hy
  have s1 : (M ⊞₂ N) ⊞₂ y = N ⊞₂ (M ⊞₂ y) := by
    have c1 : inner_product_form y (N ⊞₂ M) ≤ inner_product_form y N + inner_product_form y M := by
      rw [inner_symm_normed_cone_structure y (N ⊞₂ M), convex_finset_sum_and_digit_independence.inner_bary_indep h hN nf_exists hM hy, inner_symm_normed_cone_structure y N,
        indep_cross_term_vanishes h hN nf_exists hy, inner_symm_normed_cone_structure M y]
      linarith
    have c2 : inner_product_form N (y ⊞₂ M) ≤ inner_product_form N y + inner_product_form N M := by
      rw [indep_cross_term_vanishes h hN nf_exists (sieve_projection_bounds.indep_add_mem hy hM), indep_cross_term_vanishes h hN nf_exists hy,
        indep_cross_term_vanishes h hN nf_exists hM]
      norm_num
    calc (M ⊞₂ N) ⊞₂ y = y ⊞₂ (N ⊞₂ M) := by rw [op_commutativity, op_commutativity M N]
      _ = N ⊞₂ (y ⊞₂ M) := Top.lattice_swap_under_triangle_inequality c1     c2
      _ = N ⊞₂ (M ⊞₂ y) := by rw [op_commutativity y M]
  rw [s1]
  have c1 : inner_product_form a (N ⊞₂ (M ⊞₂ y)) ≤ inner_product_form a N + inner_product_form a (M ⊞₂ y) := by
    rw [inner_symm_normed_cone_structure a (N ⊞₂ _), convex_finset_sum_and_digit_independence.inner_bary_indep h hN nf_exists hz ha, inner_symm_normed_cone_structure a N,
      indep_cross_term_vanishes h hN nf_exists ha, inner_symm_normed_cone_structure (M ⊞₂ y) a]
    linarith
  have c2 : inner_product_form N (a ⊞₂ (M ⊞₂ y)) ≤ inner_product_form N a + inner_product_form N (M ⊞₂ y) := by
    rw [indep_cross_term_vanishes h hN nf_exists (sieve_projection_bounds.indep_add_mem ha hz), indep_cross_term_vanishes h hN nf_exists ha, indep_cross_term_vanishes h hN nf_exists hz]
    norm_num
  exact Top.lattice_swap_under_triangle_inequality c1 c2

private theorem indep_convolution_isometry {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {Γ Δ : Type} {Z : product_finite_type → Γ}
    {Z' : product_finite_type → Δ} (h : Indep Z Z') {N u v : W.M.F} (hN : is_nonpositive_on_special_set N) (nf_exists : stabilizer_of_coloring Z N) (hu : stabilizer_of_coloring Z' u)
    (boolean_component_weight : stabilizer_of_coloring Z' v) : dist (N ⊞₂ u) (N ⊞₂ v) = dist u v := by
  rw [op_commutativity N u, op_commutativity N v]
  refine dist_invariant_under_additive_map ?_
  rw [indep_cross_term_vanishes h hN nf_exists (sieve_projection_bounds.indep_add_mem hu boolean_component_weight), indep_cross_term_vanishes h hN nf_exists hu, indep_cross_term_vanishes h hN nf_exists boolean_component_weight]
  norm_num

private theorem uniform_scaling_decomposition {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {Z : product_finite_type → ∀ α, Γ α} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (θ : ℝ≥0) :
    matrix_patch W (fun α o => Z o α) (fun _ => θ) = θ • kernel_quotient_path_construction W Z := by
  have hI := (indep_pi_iff (E := fun α o => Z o α)).1 one_point_weighted_sum_probabilistic_independence_bounds
  have e1 : (fun _ : σ => θ) = θ • (1 : σ → ℝ≥0) := by funext; simp
  rw [e1, weighted_sum_smul_linearity, scale_one_gives_second W hI.2 fun α => (hI.1 α).1]

theorem distance_preservation_under_core_map {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (h_proj : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (c : Core W)
    {m : ℕ} [NeZero m] {E_le_A combined_approximation_property_number_theoretic_transfer : product_finite_type → σ → ZMod m} {T : product_finite_type → ∀ α, Fin (q α / m)}
    (hE : uniform_random_variable (fun o => (E_le_A o, combined_approximation_property_number_theoretic_transfer o))) (h_e_le_t : Indep (fun o => (E_le_A o, combined_approximation_property_number_theoretic_transfer o)) T) (proper_analytic_data_9 : uniform_random_variable (shifted_pair combined_approximation_property_number_theoretic_transfer T))
    {x y : (product_finite_type → σ → ZMod m) → c.W'.M.F} (hx : Eqv x) (hy : Eqv y) (θ : ℝ≥0) :
    dist (x (fun o => E_le_A o + combined_approximation_property_number_theoretic_transfer o) ⊞₂ (span_of_finset_pairwise Finset.univ (fun α => θ • kernel_quotient_path_construction c.W' fun o => combined_approximation_property_number_theoretic_transfer o α) ⊞₂ y combined_approximation_property_number_theoretic_transfer))
        (x E_le_A ⊞₂ (span_of_finset_pairwise Finset.univ (fun α => θ • kernel_quotient_path_construction c.W' fun o => combined_approximation_property_number_theoretic_transfer o α) ⊞₂ y combined_approximation_property_number_theoretic_transfer)) =
      dist (c.core_morphism_map (x (fun o => E_le_A o + combined_approximation_property_number_theoretic_transfer o)) ⊞₂
          (matrix_patch W (fun α => shifted_pair (fun o => combined_approximation_property_number_theoretic_transfer o α) (fun o => T o α)) (fun _ => θ) ⊞₂ c.core_morphism_map (y combined_approximation_property_number_theoretic_transfer)))
        (c.core_morphism_map (x E_le_A) ⊞₂ (matrix_patch W (fun α => shifted_pair (fun o => combined_approximation_property_number_theoretic_transfer o α) (fun o => T o α)) (fun _ => θ) ⊞₂ c.core_morphism_map (y combined_approximation_property_number_theoretic_transfer))) := by
  classical
  obtain ⟨h_indep_58, analytic_action_data_2, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  obtain ⟨-, h_mem_filter, h_norm_le_t⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 proper_analytic_data_9
  set Z' : product_finite_type → (σ → ZMod m) × (σ → ZMod m) := fun o => (E_le_A o, combined_approximation_property_number_theoretic_transfer o) with hZ'
  have hind : Indep T Z' := h_e_le_t.symm
  let e : (σ → ZMod m) × (∀ α, Fin (q α / m)) ≃ ∀ α, ZMod m × Fin (q α / m) :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : uniform_random_variable fun ω α => shifted_pair (fun o => combined_approximation_property_number_theoretic_transfer o α) (fun o => T o α) ω := independent_family_measure.indep_equiv_map proper_analytic_data_9 e
  have local_hyp := (indep_pi_iff (E := fun α => shifted_pair (fun o => combined_approximation_property_number_theoretic_transfer o α) (fun o => T o α))).1 hP
  have hM : span_of_finset_pairwise Finset.univ (fun α => θ • kernel_quotient_path_construction c.W' fun o => combined_approximation_property_number_theoretic_transfer o α) = θ • kernel_quotient_path_construction c.W' combined_approximation_property_number_theoretic_transfer :=
    uniform_scaling_decomposition c.W' analytic_action_data_2 θ
  have h_lift_preserves_pair : matrix_patch c.W' (fun α => shifted_pair (fun o => combined_approximation_property_number_theoretic_transfer o α) (fun o => T o α)) (fun _ => θ) =
      θ • kernel_quotient_path_construction c.W' combined_approximation_property_number_theoretic_transfer ⊞₂ θ • kernel_quotient_path_construction c.W' T := by
    have e1 : (fun _ : σ => θ) = θ • (1 : σ → ℝ≥0) := by funext; simp
    rw [e1, weighted_sum_smul_linearity, scale_one_gives_second c.W' local_hyp.2 fun α => (local_hyp.1 α).1]
    have e2 : kernel_quotient_path_construction c.W' (fun ω α => shifted_pair (fun o => combined_approximation_property_number_theoretic_transfer o α) (fun o => T o α) ω) = kernel_quotient_path_construction c.W' (shifted_pair combined_approximation_property_number_theoretic_transfer T) :=
      W_eq_of_mutual_equiv (loc_composed_measurable (shifted_pair combined_approximation_property_number_theoretic_transfer T) fun p α => (p.1 α, p.2 α))
        (loc_composed_measurable (fun ω α => shifted_pair (fun o => combined_approximation_property_number_theoretic_transfer o α) (fun o => T o α) ω) fun f => (fun α => (f α).1, fun α => (f α).2))
    rw [e2, (indep_pair_map_add_and_orthogonal h_norm_le_t).1, smul_dist_add]
  have h_iterated_deriv_eval : is_nonpositive_on_special_set (θ • kernel_quotient_path_construction c.W' T) := is_nonpositive_on_special_set.smul (loc_implies_of_construction h_mem_filter.1) θ
  have nf_exists : stabilizer_of_coloring T (θ • kernel_quotient_path_construction c.W' T) := sieve_projection_bounds.scalar_mul_preserves_vanishing (W_Z_satisfies_predicate h_mem_filter.1) θ
  have hMf : stabilizer_of_coloring Z' (θ • kernel_quotient_path_construction c.W' combined_approximation_property_number_theoretic_transfer) :=
    stabilizer_of_coloring.mono (sieve_projection_bounds.scalar_mul_preserves_vanishing (W_Z_satisfies_predicate analytic_action_data_2.1) θ) (loc_composed_measurable Z' Prod.snd)
  have hyf : stabilizer_of_coloring Z' (y combined_approximation_property_number_theoretic_transfer) := stabilizer_of_coloring.mono (Eqv.span_implies hy analytic_action_data_2) (loc_composed_measurable Z' Prod.snd)
  have hx0 : stabilizer_of_coloring Z' (x E_le_A) := stabilizer_of_coloring.mono (Eqv.span_implies hx h_indep_58) (loc_composed_measurable Z' Prod.fst)
  have hx1 : stabilizer_of_coloring Z' (x fun o => E_le_A o + combined_approximation_property_number_theoretic_transfer o) :=
    stabilizer_of_coloring.mono (Eqv.span_implies hx (independent_family_pair_2.pairwise_indep_sum hE)) (loc_composed_measurable Z' fun p => p.1 + p.2)
  have hLP : ∀ α, Loc (shifted_pair (fun o => combined_approximation_property_number_theoretic_transfer o α) (fun o => T o α)) := fun α => (local_hyp.1 α).1
  rw [← core_map_preserves_weighted_sum W c hLP, ← c.additive_probabilistic_independence_bounds, ← c.additive_probabilistic_independence_bounds, ← c.additive_probabilistic_independence_bounds, c.core_map_is_isometry.dist_eq, h_lift_preserves_pair, hM,
    indep_rearrangement_zmod_approximation_bounds hind h_iterated_deriv_eval nf_exists hx1 hMf hyf, indep_rearrangement_zmod_approximation_bounds hind h_iterated_deriv_eval nf_exists hx0 hMf hyf,
    indep_convolution_isometry hind h_iterated_deriv_eval nf_exists (sieve_projection_bounds.indep_add_mem hx1 (sieve_projection_bounds.indep_add_mem hMf hyf))
      (sieve_projection_bounds.indep_add_mem hx0 (sieve_projection_bounds.indep_add_mem hMf hyf))]

theorem approximation_error_bound_zmod_approximation_bounds {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) (h_proj : ∃ a : K, a ≠ 0 ∧ a ≠ 1) {m : ℕ} [NeZero m]
    {X : product_finite_type → ∀ α, ZMod (q α)} {combined_approximation_property_number_theoretic_transfer : product_finite_type → σ → ZMod m} {T : product_finite_type → ∀ α, Fin (q α / m)} (hX : uniform_random_variable X)
    (proper_analytic_data_9 : uniform_random_variable (shifted_pair combined_approximation_property_number_theoretic_transfer T))
    (h_mutually_indep : mutually_independent (fun α => shifted_pair (fun o => X o α) (shifted_pair (fun o => combined_approximation_property_number_theoretic_transfer o α) (fun o => T o α))))
    (hc : ∀ α, probability_x (fun o => lift_vec_to_O (fun o => X o α) o ≠ lift_vec_to_O (fun o => combined_approximation_property_number_theoretic_transfer o α) o + (m : ℤ) * ((T o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α) (integrality_iff_real_cast : ∀ α, m ≤ q α) (θ : ℝ≥0) :
    dist (matrix_patch W (fun α o => X o α) (fun _ => θ)) (matrix_patch W (fun α => shifted_pair (fun o => combined_approximation_property_number_theoretic_transfer o α) (fun o => T o α)) (fun _ => θ)) ≤
      θ * ∑ α, 2 * sqrt_three_tau_power_plus_tau_h ((m : ℝ) / q α) (Real.log (q α)) := by
  classical
  have proper_analytic_action_4 : ∀ α, uniform_random_variable fun o => X o α := ((indep_pi_iff (E := fun α o => X o α)).1 hX).1
  let e : (σ → ZMod m) × (∀ α, Fin (q α / m)) ≃ ∀ α, ZMod m × Fin (q α / m) :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : uniform_random_variable fun ω α => shifted_pair (fun o => combined_approximation_property_number_theoretic_transfer o α) (fun o => T o α) ω := independent_family_measure.indep_equiv_map proper_analytic_data_9 e
  have hPα := ((indep_pi_iff (E := fun α => shifted_pair (fun o => combined_approximation_property_number_theoretic_transfer o α) (fun o => T o α))).1 hP).1
  have hd : ∀ α, dist (kernel_quotient_path_construction W fun o => X o α) (kernel_quotient_path_construction W (shifted_pair (fun o => combined_approximation_property_number_theoretic_transfer o α) (fun o => T o α))) ≤
      2 * sqrt_three_tau_power_plus_tau_h ((m : ℝ) / q α) (Real.log (q α)) := by
    intro α
    have jac_det_field : uniform_random_variable (fun o (_ : Unit) => X o α) :=
      independent_family_measure.indep_equiv_map (proper_analytic_action_4 α) (Equiv.funUnique Unit (ZMod (q α))).symm
    have affine_theta_formula : uniform_random_variable (shifted_pair (fun o (_ : Unit) => combined_approximation_property_number_theoretic_transfer o α) (fun o (_ : Unit) => T o α)) :=
      independent_family_measure.indep_equiv_map (hPα α)
        ((Equiv.funUnique Unit (ZMod m)).symm.prodCongr (Equiv.funUnique Unit (Fin (q α / m))).symm)
    have h1 : ∑ _a : Unit, (m : ℝ) / q α ≤ 1 := by
      rw [Finset.univ_unique, Finset.sum_singleton]
      exact div_le_one_of_le₀ (by exact_mod_cast integrality_iff_real_cast α) (by positivity)
    have h := additive_combinatorics_sieve.matrix_split_data.decomposition_distance_bound_via_entropy (σ := Unit) (q := fun _ => q α) W jac_det_field (m := m) affine_theta_formula (fun _ => hc α) h1
    have e1 : kernel_quotient_path_construction W (fun o (_ : Unit) => X o α) = kernel_quotient_path_construction W fun o => X o α :=
      W_eq_of_mutual_equiv (loc_composed_measurable (fun o => X o α) fun a (_ : Unit) => a) (loc_composed_measurable (fun o (_ : Unit) => X o α) fun f => f ())
    have e2 : kernel_quotient_path_construction W (shifted_pair (fun o (_ : Unit) => combined_approximation_property_number_theoretic_transfer o α) (fun o (_ : Unit) => T o α)) =
        kernel_quotient_path_construction W (shifted_pair (fun o => combined_approximation_property_number_theoretic_transfer o α) (fun o => T o α)) :=
      W_eq_of_mutual_equiv (loc_composed_measurable (shifted_pair (fun o => combined_approximation_property_number_theoretic_transfer o α) (fun o => T o α)) fun p => (fun _ : Unit => p.1, fun _ : Unit => p.2))
        (loc_composed_measurable (shifted_pair (fun o (_ : Unit) => combined_approximation_property_number_theoretic_transfer o α) (fun o (_ : Unit) => T o α)) fun p => (p.1 (), p.2 ()))
    rw [e1, e2] at h
    simpa [Finset.univ_unique, Fintype.card_fun, ZMod.card] using h
  calc dist (matrix_patch W (fun α o => X o α) (fun _ => θ)) (matrix_patch W (fun α => shifted_pair (fun o => combined_approximation_property_number_theoretic_transfer o α) (fun o => T o α)) (fun _ => θ))
      ≤ ∑ α, dist (θ • kernel_quotient_path_construction W fun o => X o α) (θ • kernel_quotient_path_construction W (shifted_pair (fun o => combined_approximation_property_number_theoretic_transfer o α) (fun o => T o α))) := dist_weighted_avg_le_sum_dist _ _ _
    _ = ∑ α, (θ : ℝ) * dist (kernel_quotient_path_construction W fun o => X o α) (kernel_quotient_path_construction W (shifted_pair (fun o => combined_approximation_property_number_theoretic_transfer o α) (fun o => T o α))) :=
        Finset.sum_congr rfl fun α _ => dist_smul_eq_mul_dist_v2 _ _ _
    _ ≤ ∑ α, (θ : ℝ) * (2 * sqrt_three_tau_power_plus_tau_h ((m : ℝ) / q α) (Real.log (q α))) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (hd α) θ.2
    _ = θ * ∑ α, 2 * sqrt_three_tau_power_plus_tau_h ((m : ℝ) / q α) (Real.log (q α)) := by rw [Finset.mul_sum]

theorem error_bound_at_most_one_over_T {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {m : ℕ}
    (h_derivation_in : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hm : ∀ α, (m : ℝ) / q α ≤ sc.τ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    θ * ∑ α, 2 * sqrt_three_tau_power_plus_tau_h ((m : ℝ) / q α) (Real.log (q α)) ≤ 1 / sc.T := by
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  set u := 1 / sc.T with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_sc_lower_bound
  have h_mem_filter : sc.T = 1 / u := by rw [hu, one_div_one_div]
  have he : sc.e ≤ u ^ 20 := by
    have h := hT.2.2
    have e : sc.T ^ (-20 : ℝ) = u ^ 20 := by
      rw [Real.rpow_neg valuation_subring_integral.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hu, div_pow,
        one_pow, one_div]
    linarith
  have hτ : sc.τ ≤ u ^ 84 := by
    have h2 : sc.e / sc.T ≤ u ^ 21 := by
      rw [div_eq_mul_one_div, ← hu, pow_succ]
      exact mul_le_mul_of_nonneg_right he hu0.le
    have h3 : (sc.e / sc.T) ^ 4 ≤ (u ^ 21) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le) h2 4
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_le_bound_2
      _ ≤ (u ^ 21) ^ 4 := h3
      _ = u ^ 84 := by ring
  have analytic_approx : sc.T ^ (1 / 1000 : ℝ) ≤ 1 / u := by
    rw [← h_mem_filter]
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hk : ∀ α, sqrt_three_tau_power_plus_tau_h ((m : ℝ) / q α) (Real.log (q α)) ≤ u ^ 31 := by
    intro α
    have height_of_finite_family_nonneg : 0 ≤ (m : ℝ) / q α := by positivity
    have ht : (m : ℝ) / q α ≤ u ^ 84 := (hm α).trans hτ
    have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ Real.log (q α) := Real.log_nonneg integral_valued_implies_bounded_denominator
    have hh : Real.log (q α) ≤ 1 / u := (hlq α).trans analytic_approx
    have im_lower_bound_relaxation : ((m : ℝ) / q α) ^ ((3 : ℝ) / 4) ≤ u ^ 63 := by
      calc ((m : ℝ) / q α) ^ ((3 : ℝ) / 4) ≤ (u ^ 84) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow height_of_finite_family_nonneg ht (by norm_num)
        _ = u ^ 63 := by
          rw [← Real.rpow_natCast u 84, ← Real.rpow_mul hu0.le,
            show ((84 : ℕ) : ℝ) * (3 / 4) = ((63 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have H_product_rule : (m : ℝ) / q α * Real.log (q α) ≤ u ^ 84 * (1 / u) := mul_le_mul ht hh height_bound_with_discriminant_height_and_lattice_definitions (by positivity)
    have pow_mul_inv_eq : u ^ 84 * (1 / u) = u ^ 83 := by field_simp
    have h_cube_lower_bound : u ^ 83 ≤ u ^ 63 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have h4 : 4 * u ^ 63 ≤ u ^ 62 := by
      have e : u ^ 63 = u * u ^ 62 := by ring
      rw [e]
      nlinarith [pow_pos hu0 62]
    have opaque_X_property_from_group_data : 3 * ((m : ℝ) / q α) ^ ((3 : ℝ) / 4) + (m : ℝ) / q α * Real.log (q α) ≤ (u ^ 31) ^ 2 := by
      have e : (u ^ 31) ^ 2 = u ^ 62 := by ring
      rw [e]
      linarith
    unfold sqrt_three_tau_power_plus_tau_h
    calc Real.sqrt _ ≤ Real.sqrt ((u ^ 31) ^ 2) := Real.sqrt_le_sqrt opaque_X_property_from_group_data
      _ = u ^ 31 := Real.sqrt_sq (by positivity)
  have hsum : ∑ α, 2 * sqrt_three_tau_power_plus_tau_h ((m : ℝ) / q α) (Real.log (q α)) ≤ (Fintype.card σ : ℝ) * (2 * u ^ 31) := by
    calc ∑ α, 2 * sqrt_three_tau_power_plus_tau_h ((m : ℝ) / q α) (Real.log (q α)) ≤ ∑ _α : σ, 2 * u ^ 31 :=
          Finset.sum_le_sum fun α _ => by linarith [hk α]
      _ = (Fintype.card σ : ℝ) * (2 * u ^ 31) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card σ : ℝ) ≤ 1 / u := h_derivation_in.trans analytic_approx
  have h_theta_2 : (θ : ℝ) ≤ 1 / u := hθ.trans analytic_approx
  have hs0 : 0 ≤ ∑ α, 2 * sqrt_three_tau_power_plus_tau_h ((m : ℝ) / q α) (Real.log (q α)) :=
    Finset.sum_nonneg fun α _ => by unfold sqrt_three_tau_power_plus_tau_h; positivity
  have h_is_integral_12 : u ^ 28 ≤ u := by
    calc u ^ 28 ≤ u ^ 1 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
      _ = u := pow_one u
  calc (θ : ℝ) * ∑ α, 2 * sqrt_three_tau_power_plus_tau_h ((m : ℝ) / q α) (Real.log (q α))
      ≤ (1 / u) * ((1 / u) * (2 * u ^ 31)) :=
        mul_le_mul h_theta_2 (hsum.trans (mul_le_mul_of_nonneg_right hcard (by positivity))) hs0 (by positivity)
    _ = 2 * u ^ 29 := by field_simp
    _ ≤ u := by
        have e : 2 * u ^ 29 = u * (2 * u ^ 28) := by ring
        rw [e]
        nlinarith

end spectral_character_approximation.path_x
