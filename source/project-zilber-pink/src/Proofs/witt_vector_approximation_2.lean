import Proofs.fiber_degree_bound_chain_2

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace witt_vector_approximation_2

variable {p : ℕ} [Fact p.Prime]

theorem countable_module : Countable (probabilistic_independence_bounds.positive_valuation_set p) := by
  have h := Algebra.IsAlgebraic.cardinalMk_le_max (ZMod p) (probabilistic_independence_bounds.positive_valuation_set p)
  rw [max_eq_right Cardinal.mk_le_aleph0] at h
  exact Cardinal.mk_le_aleph0_iff.1 h

theorem identity_matrix_nonvanishing {σ : Type} [Fintype σ] [DecidableEq σ] : matrix_factorization_of_submodule (1 : Matrix σ σ (witt_vector_over_Zp p)) := by
  rw [matrix_factorization_of_submodule, Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrFun hg i
  simpa [Matrix.one_apply, apply_ite (fun x : witt_vector_over_Zp p => x.coeff 0), Finset.sum_apply] using h

theorem matrix_witt_vector_property {A σ : Type} [Fintype σ] [DecidableEq σ] {w : Matrix σ A (witt_vector_over_Zp p)} {α γ : σ} (hαγ : α ≠ γ)
    (t : witt_vector_over_Zp p) (hw : matrix_factorization_of_submodule w) : matrix_factorization_of_submodule (single_swap_matrix_update α γ t w) := by
  rw [matrix_factorization_of_submodule, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ x l, (single_swap_matrix_update α γ t w x l).coeff 0 =
      (w x l).coeff 0 + if x = α then t.coeff 0 * (w γ l).coeff 0 else 0 := fun x l => by
    simp [single_swap_matrix_update, matrix_sum_elim_construction, WittVector.add_coeff_zero, apply_ite (fun x : witt_vector_over_Zp p => x.coeff 0),
      WittVector.mul_coeff_zero, eq_comm]
  have key := hw (g + Pi.single γ (g α * t.coeff 0)) (by
    rw [← hg]
    funext l
    simp only [row, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.single_apply,
      ite_mul, zero_mul]
    ring)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using key α
  intro x
  by_cases hx : x = γ
  · subst hx; simpa [hα] using key x
  · simpa [Pi.single_apply, hx] using key x

theorem transvection_identity_matrix_mul {A σ : Type} [Fintype σ] [DecidableEq σ] (w : Matrix σ A (witt_vector_over_Zp p)) (α γ : σ) (t : witt_vector_over_Zp p) :
    single_swap_matrix_update α γ t (1 : Matrix σ σ (witt_vector_over_Zp p)) * w = single_swap_matrix_update α γ t w := by
  ext x l
  simp [single_swap_matrix_update, matrix_sum_elim_construction, Matrix.mul_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply, ite_mul]

theorem hom_monotone {K : Type} [Field K] [Infinite K] {Λ : matrix_step_filtration_foundations.chain_threshold_structure K} {M N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) (c : matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth Λ M) :
    (c.hom φ hφ).cyclic_vector_property_cartan_subalgebra_spectral ≤ c.cyclic_vector_property_cartan_subalgebra_spectral :=
  MeasureTheory.lintegral_mono fun a => matrix_step_filtration_foundations.transfer_structure_embedding_tower_proportionality.hom_decreases_norm φ hφ (c.step a)

def one_point_extend_by_zero {X : Type} [Zero X] (y : probabilistic_independence_bounds.positive_valuation_set p → X) (v : OnePoint (probabilistic_independence_bounds.positive_valuation_set p)) : X := v.elim 0 y

theorem dist_xi_zeta_bound {M : finite_strict_complete_distance.{0} (probabilistic_independence_bounds.positive_valuation_set p)} (T : Finset (probabilistic_independence_bounds.positive_valuation_set p)) (hT : T.Nonempty)
    (y : probabilistic_independence_bounds.positive_valuation_set p → M.F) {r δ D : ℝ} (hr : 0 ≤ r) (hy : ∀ t ∈ T, p_adic_norm_formula (y t) = r)
    {c : matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth (matrix_step_filtration_foundations.chain_threshold_structure.main_conclusion_under_induction (probabilistic_independence_bounds.positive_valuation_set p) p) M} (hc : c.martingale_integrable) (eigenvalue_equation_for_P_e : c.digit_weighted_with_piecewise_gamma ≤ D) (hn : p_adic_norm_formula c = r)
    (hcon : ∀ t ∈ T, r ^ 2 - δ ≤ matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.derivation_image (t : OnePoint (probabilistic_independence_bounds.positive_valuation_set p)) (y t) c) :
    dist c (((T.card : ℝ≥0)⁻¹) • probabilistic_independence_bounds.omega_comap p (T.map ⟨((↑) : probabilistic_independence_bounds.positive_valuation_set p → OnePoint (probabilistic_independence_bounds.positive_valuation_set p)),
      OnePoint.coe_injective⟩) (one_point_extend_by_zero y)) ^ 2 ≤ 2 * δ + 2 * D / T.card := by
  set N := T.map ⟨((↑) : probabilistic_independence_bounds.positive_valuation_set p → OnePoint (probabilistic_independence_bounds.positive_valuation_set p)), OnePoint.coe_injective⟩
  set h := probabilistic_independence_bounds.omega_comap p N (one_point_extend_by_zero y)
  have H := probabilistic_independence_bounds.limit_satisfies_property p N (one_point_extend_by_zero y)
  have hm : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hsum : ∀ ξ : matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth (matrix_step_filtration_foundations.chain_threshold_structure.main_conclusion_under_induction (probabilistic_independence_bounds.positive_valuation_set p) p) M,
      matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N (one_point_extend_by_zero y) ξ = ∑ t ∈ T, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.derivation_image (t : OnePoint (probabilistic_independence_bounds.positive_valuation_set p)) (y t) ξ - ξ.digit_weighted_with_piecewise_gamma := fun ξ => by
    simp only [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration, N, Finset.sum_map]
    rfl
  have low : T.card * (r ^ 2 - δ) - D ≤ fin_sum_inclusion c h := by
    have le := H.le c hc
    rw [hsum] at le
    have s := Finset.sum_le_sum hcon
    rw [Finset.sum_const, nsmul_eq_mul] at s
    linarith
  have up : p_adic_norm_formula h ≤ T.card * r := by
    have e := H.eq
    rw [hsum] at e
    have reindex_valuation : ∀ t ∈ T, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.derivation_image (t : OnePoint (probabilistic_independence_bounds.positive_valuation_set p)) (y t) h ≤ r * p_adic_norm_formula h := fun t ht => by
      have l := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z h (t : OnePoint (probabilistic_independence_bounds.positive_valuation_set p)) (y t) 0
      rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz, show dist (y t) 0 = p_adic_norm_formula (y t) from rfl, hy t ht] at l
      linarith
    have s := Finset.sum_le_sum reindex_valuation
    rw [Finset.sum_const, nsmul_eq_mul] at s
    have eval_zero_iff_dvd_coefficients_valuation_integral_closure_2 : 0 ≤ h.digit_weighted_with_piecewise_gamma := ENNReal.toReal_nonneg
    have n0 := norm_nonneg_normed_cone_structure_3 h
    nlinarith [mul_nonneg hm.le hr]
  set u := ((T.card : ℝ≥0)⁻¹) • h
  have nu : p_adic_norm_formula u ≤ r := by
    rw [norm_smul_nnreal, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hm]
    exact up
  have valuation_prime_not_dvd : fin_sum_inclusion c u = (T.card : ℝ)⁻¹ * fin_sum_inclusion c h := by
    rw [hermitian_trace_form_symmetric, inner_smul_left_nnreal, NNReal.coe_inv, NNReal.coe_natCast, hermitian_trace_form_symmetric]
  have h_inner_product_bound_2 : r ^ 2 - δ - D / T.card ≤ fin_sum_inclusion c u := by
    rw [valuation_prime_not_dvd, le_inv_mul_iff₀ hm]
    have : (T.card : ℝ) * (r ^ 2 - δ - D / T.card) = T.card * (r ^ 2 - δ) - D := by field_simp
    linarith
  rw [dist_sq_expansion_normed_cone_structure, hn]
  have := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 u) nu 2
  have two : 2 * D / T.card = 2 * (D / T.card) := by ring
  linarith

section Rule
variable [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {ξ : encoding_function_type W n} {κ : ℝ}

def witt_vector_approximation_property (ξ : encoding_function_type W n) (κ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → saturation_set → ZMod (p ^ n)) (α γ : A) (j : Fin n)
    (F : Finset (probabilistic_independence_bounds.positive_valuation_set p)), α ≠ γ → proper_analytic_action_data (fun ω α => Z α ω) →
    ∃ c, single_swap_fiber_bound_structure ξ κ Z (1 : Matrix A A (witt_vector_over_Zp p)) α γ (indicator_pair_def α γ j) F c

theorem eq_norm_x (hR : encoding_properties ζ ξ κ) {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype σ] [DecidableEq σ] (Z : A → saturation_set → ZMod (p ^ n)) (Z' : A' → saturation_set → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p))
    (w' : Matrix σ A' (witt_vector_over_Zp p)) (a : σ × Fin n → ℝ≥0) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) (hZ' : proper_analytic_action_data (fun ω α => Z' α ω))
    (hw : matrix_factorization_of_submodule w) (hw' : matrix_factorization_of_submodule w') : p_adic_norm_formula (ξ Z w a) = p_adic_norm_formula (ξ Z' w' a) := by
  have e := (hR.gram Z w a a one_point_weighted_sum_probabilistic_independence_bounds hw).trans (hR.gram Z' w' a a hZ' hw').symm
  rw [norm_sq_eq_sq_norm, norm_sq_eq_sq_norm] at e
  exact (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 e

omit [NeZero p] in
theorem dist_bound_by_epsilon (lim : p_adic_separation_and_convergence) {x y : W.M.F} {ε : ℝ} (hε : 0 ≤ ε) (h : module_map_teichmuller.witt_congruence_pair x y ε) :
    dist x y ≤ ε :=
  (lim p W.M fun _ => x).2.2 x y ε W.mass hε h

theorem teichmuller_lift_invariance (lim : p_adic_separation_and_convergence) (pred_trace : transport_condition ξ) (constant_direction_field : witt_vector_approximation_property ξ κ) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → saturation_set → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) {α γ : σ}
    (j : Fin n) (hαγ : α ≠ γ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) (hw : matrix_factorization_of_submodule w) (t : probabilistic_independence_bounds.positive_valuation_set p) (t' : witt_vector_over_Zp p)
    (ht : t'.coeff 0 = t) :
    ξ Z (single_swap_matrix_update α γ t' w) (indicator_pair_def α γ j) =
      ξ Z (single_swap_matrix_update α γ (WittVector.teichmuller p t) w) (indicator_pair_def α γ j) := by
  obtain ⟨E, hE, Z_satisfies_relation⟩ := pred_trace (I := Bool) (τ := fun _ => σ) Z w
    (fun b => single_swap_matrix_update α γ (if b then t' else WittVector.teichmuller p t) 1) (fun _ => indicator_pair_def α γ j) one_point_weighted_sum_probabilistic_independence_bounds hw
    (fun _ => matrix_witt_vector_property hαγ _ identity_matrix_nonvanishing)
  obtain ⟨c, -, -, B, hB, fib⟩ := constant_direction_field E α γ j {t} hαγ hE
  have h_teichmuller_zero : t ∉ B := Finset.disjoint_singleton_right.1 hB
  have joint_condition_transfer : ξ E (single_swap_matrix_update α γ t' 1) (indicator_pair_def α γ j) =
      ξ E (single_swap_matrix_update α γ (WittVector.teichmuller p t) 1) (indicator_pair_def α γ j) :=
    (fib t h_teichmuller_zero t' ht).1.symm.trans (fib t h_teichmuller_zero _ (WittVector.teichmuller_coeff_zero p t)).1
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨Φ, -, hΦ, -, -, h⟩ := Z_satisfies_relation (ε / 2) (half_pos hε)
  have h₁ := dist_bound_by_epsilon lim (half_pos hε).le (h true)
  have h₂ := dist_bound_by_epsilon lim (half_pos hε).le (h false)
  simp only [ite_true, ite_false, Bool.false_eq_true, transvection_identity_matrix_mul, joint_condition_transfer] at h₁ h₂
  linarith [dist_triangle_left (ξ Z (single_swap_matrix_update α γ t' w) (indicator_pair_def α γ j))
    (ξ Z (single_swap_matrix_update α γ (WittVector.teichmuller p t) w) (indicator_pair_def α γ j))
    (module_map_teichmuller.transported_element hΦ (ξ E (single_swap_matrix_update α γ (WittVector.teichmuller p t) 1) (indicator_pair_def α γ j)))]

theorem field_large_sieve_bound_2 (lim : p_adic_separation_and_convergence) (pred_trace : transport_condition ξ) (hR : encoding_properties ζ ξ κ) (constant_direction_field : witt_vector_approximation_property ξ κ)
    {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → saturation_set → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_over_Zp p)) {α γ : σ} (j : Fin n) (hαγ : α ≠ γ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) (hw : matrix_factorization_of_submodule w)
    (T : Finset (probabilistic_independence_bounds.positive_valuation_set p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth (matrix_step_filtration_foundations.chain_threshold_structure.main_conclusion_under_induction (probabilistic_independence_bounds.positive_valuation_set p) p) W.M, c.martingale_integrable ∧
      c.digit_weighted_with_piecewise_gamma ≤ lift_sum_formula n κ (fun i => indicator_pair_def α γ j (α, i)) - lift_sum_formula n κ (fun i => indicator_pair_def α γ j (γ, i)) ∧
      p_adic_norm_formula c = p_adic_norm_formula (ξ Z w (indicator_pair_def α γ j)) ∧ ∀ t ∈ T,
        dist (c.box_sum_over_finite_set t) (ξ Z (single_swap_matrix_update α γ (WittVector.teichmuller p t) w) (indicator_pair_def α γ j)) ≤ ε ∧
        p_adic_norm_formula (ξ Z w (indicator_pair_def α γ j)) ^ 2 ≤ c.derivation_image t (c.box_sum_over_finite_set t) := by
  obtain ⟨E, hE, Z_satisfies_relation⟩ := pred_trace (I := T) (τ := fun _ => σ) Z w
    (fun t => single_swap_matrix_update α γ (WittVector.teichmuller p t.1) 1) (fun _ => indicator_pair_def α γ j) one_point_weighted_sum_probabilistic_independence_bounds hw
    (fun _ => matrix_witt_vector_property hαγ _ identity_matrix_nonvanishing)
  obtain ⟨c, fin, dg, B, hB, fib⟩ := constant_direction_field E α γ j T hαγ hE
  obtain ⟨Φ, -, hΦ, -, -, h⟩ := Z_satisfies_relation ε hε
  have zero_set_characterization_iterate_bounds_and_zero_sets : ∀ t ∉ B, c.box_sum_over_finite_set t = ξ E (single_swap_matrix_update α γ (WittVector.teichmuller p t) 1) (indicator_pair_def α γ j) ∧
      p_adic_norm_formula (ξ E 1 (indicator_pair_def α γ j)) ^ 2 ≤
        c.derivation_image t (ξ E (single_swap_matrix_update α γ (WittVector.teichmuller p t) 1) (indicator_pair_def α γ j)) :=
    fun t ht => fib t ht _ (WittVector.teichmuller_coeff_zero p t)
  have norm_eq_6 : p_adic_norm_formula (ξ E 1 (indicator_pair_def α γ j)) = p_adic_norm_formula (ξ Z w (indicator_pair_def α γ j)) :=
    eq_norm_x hR E Z 1 w _ hE one_point_weighted_sum_probabilistic_independence_bounds identity_matrix_nonvanishing hw
  have Dg := hom_monotone Φ (hΦ Unit) c
  refine ⟨c.hom Φ (hΦ Unit), ne_top_of_le_ne_top fin Dg, (ENNReal.toReal_mono fin Dg).trans dg, ?_,
    fun t ht => ⟨?_, ?_⟩⟩
  · obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset B
    have iso : ∀ x : W.M.F, p_adic_norm_formula (finite_strict_complete_distance.lift_filter_from_submodule Φ (hΦ Unit) x) = p_adic_norm_formula x := fun x => by
      have d := (finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation Φ (hΦ Unit)).dist_eq x 0
      rw [finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation] at d
      exact d
    rw [← matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 _ (t₀ : OnePoint (probabilistic_independence_bounds.positive_valuation_set p)), matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.hom_app_unit, iso, (zero_set_characterization_iterate_bounds_and_zero_sets t₀ ht₀).1]
    exact eq_norm_x hR E Z _ w _ hE one_point_weighted_sum_probabilistic_independence_bounds (matrix_witt_vector_property hαγ _ identity_matrix_nonvanishing) hw
  · have d := dist_bound_by_epsilon lim hε.le (h ⟨t, ht⟩)
    rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.hom_app_unit, (zero_set_characterization_iterate_bounds_and_zero_sets t (Finset.disjoint_right.1 hB ht)).1]
    simpa only [transvection_identity_matrix_mul] using d
  · rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.hom_app_unit, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.beta_homomorphism_invariance, ← norm_eq_6]
    have f := zero_set_characterization_iterate_bounds_and_zero_sets t (Finset.disjoint_right.1 hB ht)
    rw [f.1]
    exact f.2

theorem constant_over_k_tends_to_zero (C : ℝ) : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat C)
  simpa only [Nat.cast_add, Nat.cast_one] using h

theorem existence_rat_approximation_C21 (lim : p_adic_separation_and_convergence) (pred_trace : transport_condition ξ) (hR : encoding_properties ζ ξ κ) (constant_direction_field : witt_vector_approximation_property ξ κ)
    {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → saturation_set → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_over_Zp p)) {α γ : σ} (j : Fin n) (F : Finset (probabilistic_independence_bounds.positive_valuation_set p)) (hαγ : α ≠ γ)
    (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) (hw : matrix_factorization_of_submodule w) : ∃ c, single_swap_fiber_bound_structure ξ κ Z w α γ (indicator_pair_def α γ j) F c := by
  have := countable_module (p := p)
  have : Denumerable (probabilistic_independence_bounds.positive_valuation_set p) := (nonempty_denumerable _).some
  have := step_function_structure_entropy_decomposition_determinant.is_adic_complete_span_p (L := matrix_step_filtration_foundations.transfer_structure_embedding_tower_proportionality (matrix_step_filtration_foundations.chain_threshold_structure.main_conclusion_under_induction (probabilistic_independence_bounds.positive_valuation_set p) p) W.M)
  set q : ℕ ≃ probabilistic_independence_bounds.positive_valuation_set p := (Denumerable.eqv (probabilistic_independence_bounds.positive_valuation_set p)).symm
  set e := indicator_pair_def α γ j
  set D := lift_sum_formula n κ (fun i => e (α, i)) - lift_sum_formula n κ (fun i => e (γ, i))
  set r := p_adic_norm_formula (ξ Z w e)
  set z : probabilistic_independence_bounds.positive_valuation_set p → W.M.F := fun t => ξ Z (single_swap_matrix_update α γ (WittVector.teichmuller p t) w) e
  set T : ℕ → Finset (probabilistic_independence_bounds.positive_valuation_set p) := fun k => (Finset.range (k + 1)).map q.toEmbedding
  have hr : 0 ≤ r := norm_nonneg_normed_cone_structure_3 _
  have hz : ∀ t, p_adic_norm_formula (z t) = r := fun t => eq_norm_x hR Z Z _ w e one_point_weighted_sum_probabilistic_independence_bounds one_point_weighted_sum_probabilistic_independence_bounds (matrix_witt_vector_property hαγ _ hw) hw
  have all_transform_zero_implies_in_T : ∀ t k, q.symm t ≤ k → t ∈ T k := fun t k h =>
    Finset.mem_map.2 ⟨q.symm t, Finset.mem_range.2 (by omega), q.apply_symm_apply t⟩
  choose c fin dg norm Z_satisfies_relation using fun k : ℕ =>
    field_large_sieve_bound_2 lim pred_trace hR constant_direction_field Z w j hαγ one_point_weighted_sum_probabilistic_independence_bounds hw (T k) (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  have con : ∀ k, ∀ t ∈ T k, r ^ 2 - r / ((k : ℝ) + 1) ≤ (c k).derivation_image t (z t) := fun k t ht => by
    have l := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z (c k) (t : OnePoint (probabilistic_independence_bounds.positive_valuation_set p)) ((c k).box_sum_over_finite_set t) (z t)
    have d := mul_le_mul_of_nonneg_right (Z_satisfies_relation k t ht).1 (norm_nonneg_normed_cone_structure_3 (c k))
    rw [norm k] at d l
    have : 1 / ((k : ℝ) + 1) * r = r / ((k : ℝ) + 1) := by ring
    linarith [(Z_satisfies_relation k t ht).2]
  have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans (dg 0)
  have cauchy_schwarz_pos_def : CauchySeq c := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * √((2 * r + 2 * D) / ((N : ℝ) + 1))) (fun k l N hk hl => ?_) ?_
    · have card : ((T N).card : ℝ) = (N : ℝ) + 1 := by simp [T]
      have bound : ∀ m, N ≤ m → dist (c m) (((T N).card : ℝ≥0)⁻¹ • probabilistic_independence_bounds.omega_comap p ((T N).map
          ⟨((↑) : probabilistic_independence_bounds.positive_valuation_set p → OnePoint (probabilistic_independence_bounds.positive_valuation_set p)), OnePoint.coe_injective⟩) (one_point_extend_by_zero z)) ≤
            √((2 * r + 2 * D) / ((N : ℝ) + 1)) := fun m hm => by
        refine Real.le_sqrt_of_sq_le ?_
        have le := dist_xi_zeta_bound (T N) ⟨q 0, all_transform_zero_implies_in_T _ N (by simp)⟩ z hr (fun t _ => hz t) (fin m) (dg m) (norm m)
          (δ := r / ((N : ℝ) + 1)) fun t ht => by
            have mono : r / ((m : ℝ) + 1) ≤ r / ((N : ℝ) + 1) :=
              div_le_div_of_nonneg_left hr (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
            have sub : T N ⊆ T m := Finset.map_subset_map.2 fun x hx => by
              simp only [Finset.mem_range] at hx ⊢; omega
            linarith [con m t (sub ht)]
        rw [card] at le
        have : 2 * (r / ((N : ℝ) + 1)) + 2 * D / ((N : ℝ) + 1) = (2 * r + 2 * D) / ((N : ℝ) + 1) := by ring
        linarith
      linarith [dist_triangle_right (c k) (c l) (((T N).card : ℝ≥0)⁻¹ • probabilistic_independence_bounds.omega_comap p ((T N).map
          ⟨((↑) : probabilistic_independence_bounds.positive_valuation_set p → OnePoint (probabilistic_independence_bounds.positive_valuation_set p)), OnePoint.coe_injective⟩) (one_point_extend_by_zero z)), bound k hk,
        bound l hl]
    · have h := ((Real.continuous_sqrt.tendsto 0).comp (constant_over_k_tends_to_zero (2 * r + 2 * D))).const_mul 2
      simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using h
  obtain ⟨c', lim'⟩ := cauchySeq_tendsto_of_complete cauchy_schwarz_pos_def
  have Dg : c'.cyclic_vector_property_cartan_subalgebra_spectral ≤ ENNReal.ofReal D := by
    refine (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.liminf_lower_semi_continuity c' c lim').trans (Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_))
    rw [← ENNReal.ofReal_toReal (fin k)]
    exact ENNReal.ofReal_le_ofReal (dg k)
  have iterate_set_finite : c'.martingale_integrable := ne_top_of_le_ne_top ENNReal.ofReal_ne_top Dg
  have dist_tendsto_zero := tendsto_iff_dist_tendsto_zero.1 lim'
  have h_support_pair_tendsto : ∀ s : OnePoint (probabilistic_independence_bounds.positive_valuation_set p), Tendsto (fun k => (c k).box_sum_over_finite_set s) atTop (𝓝 (c'.box_sum_over_finite_set s)) := fun s =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.distance_bound_via_approximation_data_sieve_approximation_bounds_2 _ _ s) dist_tendsto_zero)
  have h_support_eq : ∀ t : probabilistic_independence_bounds.positive_valuation_set p, c'.box_sum_over_finite_set t = z t := fun t => by
    refine dist_le_zero.1 (le_of_tendsto_of_tendsto ((h_support_pair_tendsto t).dist tendsto_const_nhds) (constant_over_k_tends_to_zero 1)
      (eventually_atTop.2 ⟨q.symm t, fun k hk => (Z_satisfies_relation k t (all_transform_zero_implies_in_T t k hk)).1⟩))
  have h_r2_le_c : ∀ t : probabilistic_independence_bounds.positive_valuation_set p, r ^ 2 ≤ c'.derivation_image t (z t) := fun t => by
    have padic_matrix_limit_exists : Tendsto (fun k : ℕ => r ^ 2 - r / ((k : ℝ) + 1) - r * dist (c k) c') atTop (𝓝 (r ^ 2 - 0 - r * 0)) :=
      (tendsto_const_nhds.sub (constant_over_k_tends_to_zero r)).sub (dist_tendsto_zero.const_mul r)
    rw [sub_zero, mul_zero, sub_zero] at padic_matrix_limit_exists
    refine le_of_tendsto padic_matrix_limit_exists (eventually_atTop.2 ⟨q.symm t, fun k hk => ?_⟩)
    have l := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.eval_lipschitz_bound_evaluation_continuity_lipschitz (c k) c' (t : OnePoint (probabilistic_independence_bounds.positive_valuation_set p)) (z t)
    rw [hz] at l
    linarith [con k t (all_transform_zero_implies_in_T t k hk)]
  refine ⟨c', iterate_set_finite, ENNReal.toReal_le_of_le_ofReal hD Dg, ∅, Finset.disjoint_empty_left F, fun t _ t' ht => ?_⟩
  rw [teichmuller_lift_invariance lim pred_trace constant_direction_field Z w j hαγ one_point_weighted_sum_probabilistic_independence_bounds hw t t' ht]
  exact ⟨h_support_eq t, h_r2_le_c t⟩

end Rule

end witt_vector_approximation_2
theorem matrix_extension_property_holds : witt_vector_approximation_2 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ _ pred_trace hR constant_direction_field A σ _ _ _ _ Z w α γ j F hαγ one_point_weighted_sum_probabilistic_independence_bounds hw
  exact witt_vector_approximation_2.existence_rat_approximation_C21 lim pred_trace hR constant_direction_field Z w j F hαγ one_point_weighted_sum_probabilistic_independence_bounds hw

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
