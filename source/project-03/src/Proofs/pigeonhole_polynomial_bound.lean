module
public import Proofs.gaussian_theta_degree_bound
public import Proofs.witt_vector_norm_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions NumberField Height Module height_bound_roth_theorem
  norm_set_witt_bounds

private theorem main_pigeonhole_bound_theorem {𝒞 : Cone} {d₀ d' g e b a a' k p₁ p₂ : ℕ} {a₀ : 𝒞.θ}
    {α : 𝒞.A} {coeff_invert_map : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)}
    (h_deformation : Ideal.span (coeff_invert_map : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I)
    (hgp : equivalence_of_vanishing_prop) (hsplit : root_factorization_over_alg_closed) (h_cone_admissibility : cone_admissibility_from_vanishing_gaussian_theta_transformations_3)
    (fiber_product_construction : witt_vector_evaluation_coincidence) (hnz : witt_vector_nonvanishing_gaussian_theta_transformations_2)
    (hp₁ : ∀ (p : ℕ) [Fact p.Prime], p₁ < p →
      ∀ x : Fin d' → tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), (∀ j, 𝒞.cone_good_point (x j)) →
        ∃ P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth, 𝒞.weighted_homogeneity_condition p g e b P ∧
          ∀ j, ∃ f, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (x j) (P f) ≠ 0)
    (hp₂ : ∀ (p : ℕ) [Fact p.Prime], p₂ < p → a * b ≤ p →
      ∀ P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth, 𝒞.weighted_homogeneity_condition p g e b P →
        ∀ c : Bool, ∃ R, factorization_property_gaussian_theta_transformations (d₀ := d₀) (d' := d') p g a b a' a₀ c P R)
    (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ)
    (hζ : ∀ i, eval ζ (all_generators_lifted (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0)
    (τ : height_bound_roth_theorem 𝒞 d₀ d' → ℝ) (τ₀ : ℝ) (hτ : ∀ l, matches_bool_top true l → τ l = τ₀) (h_tau0_nonneg : 0 ≤ τ₀)
    (hk₁ : p₁ ≤ k) (hk₂ : p₂ ≤ k) (hab : a * b ≤ k) (hka : a' + 2 ≤ k)
    (p : ℕ) [Fact p.Prime] (hkp : k < p)
    (hM : ¬ (p : ℤ) ∣ eval ζ (discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)) :
    ∃ P R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : height_bound_roth_theorem 𝒞 d₀ d' => 2),
      P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ (a' * τ₀) ∧
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ζ) P ≠ 0 ∧
      ∀ (S : Type) [Field S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S),
        (∀ j, aeval x (lift_polynomial_by_case (d₀ := d₀) (d' := d') coeff_invert_map g e a a' j) = 0) →
        IsUnit ((aeval x (discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x P = ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (map_stab p _ _ (X (inject_fin_six 2)) * R) := by
  classical
  set x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ζ with hx
  have h_aeval_eq_zero : ∀ i, aeval x (all_generators_lifted (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0 := by
    intro i
    rw [hx, aeval_witt_eval, hζ i, Int.cast_zero]
  have hunit : IsUnit ((aeval x (discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) := by
    rw [hx, aeval_witt_eval, witt_int_coeff_zero, isUnit_iff_ne_zero]
    intro h
    exact hM ((CharP.intCast_eq_zero_iff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p _).mp h)
  have h_x_dvd : (X (den true) : base_ring_multivariate_polynomial 𝒞 d₀ d') ∣
      discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold discriminant_element
    exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _)
  have lift_gaussian_theta : lift_element_gaussian_theta_transformations (discriminant_of_polynomial (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (evaluation_pair true) (𝒞.Δ α))) ∣ discriminant_element (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold discriminant_element
    exact (dvd_mul_left _ _).mul_right _
  have hden : IsUnit ((x (den true)).coeff 0) := by
    have := divisibility_constant_term_unit h_x_dvd x hunit
    rwa [aeval_X] at this
  have hΔ := divisibility_constant_term_unit lift_gaussian_theta x hunit
  obtain ⟨ρ, hρ, -, -⟩ := hsplit 𝒞 d₀ d' a₀ α true p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) x hunit
  have bounded_integral_power_and_root : ∀ σ, ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (eval_ring_hom_to_witt x)).eval
      (ρ σ) = 0 := by
    intro σ
    rw [hρ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  have hy : ∀ σ, 𝒞.cone_good_point (mapped_evaluation true x (ρ σ)) := fun σ =>
    h_cone_admissibility 𝒞 d₀ d' g α p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) x (ρ σ) (fun i => h_aeval_eq_zero (Sum.inl (true, i))) hden hΔ
      (bounded_integral_power_and_root σ)
  obtain ⟨P, poly_degree_bound_4, h_mapped_evaluation⟩ := hp₁ p (by omega) (fun σ => mapped_evaluation true x (ρ σ)) hy
  have hab' : a * b ≤ p := by omega
  obtain ⟨R, hR⟩ := hp₂ p (by omega) hab' P poly_degree_bound_4 true
  obtain ⟨R', hR'⟩ := hp₂ p (by omega) hab' P poly_degree_bound_4 false
  have a_prime_plus_two_le_k : ((a' : ℝ) + 2) ≤ k := by exact_mod_cast hka
  refine ⟨R, map_stab p _ _ (X (inject_fin_six 4)) * map_stab p _ _ (X (inject_fin_six 3)) * R' +
    map_stab p _ _ (X (inject_fin_six 5)) * R, ?_, ?_, ?_, ?_, ?_⟩
  · exact norm_set_monotone_root_height_bounds_3 (by linarith) hR.1
  · have h4 := variable_in_unit_interval_ball (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (inject_fin_six 4 : height_bound_roth_theorem 𝒞 d₀ d')
    have h3 := variable_in_unit_interval_ball (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (inject_fin_six 3 : height_bound_roth_theorem 𝒞 d₀ d')
    have h5 := variable_in_unit_interval_ball (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (inject_fin_six 5 : height_bound_roth_theorem 𝒞 d₀ d')
    refine Submodule.add_mem _ ?_ ?_
    · exact norm_set_monotone_root_height_bounds_3 (by linarith)
        (norm_set_witt_bounds.norm_set_mul (norm_set_witt_bounds.norm_set_mul h4 h3) hR'.1)
    · exact norm_set_monotone_root_height_bounds_3 (by linarith) (norm_set_witt_bounds.norm_set_mul h5 hR.1)
  · rw [mul_comm]
    exact norm_set_weight_scaling_norm_set_witt_bounds hR.1 hR.2.1 hτ h_tau0_nonneg
  · exact hnz 𝒞 d₀ d' g e b a a' a₀ α p hab' P poly_degree_bound_4 R hR x ρ h_aeval_eq_zero hunit hρ h_mapped_evaluation
  · intro S _ _ y hy' hUy
    have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
    have aeval_vanishes : ∀ j, aeval y (all_generators_lifted (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j) = 0 :=
      ((hgp 𝒞 d₀ d' g e a a' a₀ α coeff_invert_map h_deformation).2 p S y hUy).mpr hy'
    have fiber_product_exists := fiber_product_construction 𝒞 d₀ d' g e b a a' a₀ α p hab' P poly_degree_bound_4 R R' hR hR' S y aeval_vanishes hUy
    have h1 := aeval_vanishes (Sum.inr (Sum.inr 1))
    have h2 := aeval_vanishes (Sum.inr (Sum.inr 2))
    simp only [all_generators_lifted, relation_family, map_sub, map_mul, map_add, aeval_X, map_one] at h1 h2
    have h_coeff_eq_9 : (y (inject_fin_six 0)).coeff 0 = (y (inject_fin_six 2)).coeff 0 * (y (inject_fin_six 3)).coeff 0 := by
      rw [← WittVector.mul_coeff_zero, sub_eq_zero.mp h1]
    have h2' : (y (inject_fin_six 4)).coeff 0 * (y (inject_fin_six 1)).coeff 0 +
        (y (inject_fin_six 5)).coeff 0 * (y (inject_fin_six 2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, ← WittVector.mul_coeff_zero, ← WittVector.add_coeff_zero,
        sub_eq_zero.mp h2, WittVector.one_coeff_zero]
    have h_coeff_product : ((y (inject_fin_six 4)).coeff 0) ^ p * ((y (inject_fin_six 1)).coeff 0) ^ p +
        ((y (inject_fin_six 5)).coeff 0) ^ p * ((y (inject_fin_six 2)).coeff 0) ^ p = 1 := by
      rw [← mul_pow, ← mul_pow, ← add_pow_char, h2', one_pow]
    have h0p : ((y (inject_fin_six 0)).coeff 0) ^ p =
        ((y (inject_fin_six 2)).coeff 0) ^ p * ((y (inject_fin_six 3)).coeff 0) ^ p := by
      rw [h_coeff_eq_9, mul_pow]
    simp only [map_mul, map_add, ev_X_coeff_zero_pow_p] at fiber_product_exists ⊢
    linear_combination (-(ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y R)) * h_coeff_product +
      ((y (inject_fin_six 4)).coeff 0) ^ p * fiber_product_exists +
      ((y (inject_fin_six 4)).coeff 0) ^ p * (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ y R') * h0p

private structure bound_constants where
  bound_constants_fn_2 : ℕ → ℕ
  auxiliary_nat_function_g_N_def : ℕ → ℕ → ℕ → ℕ → ℕ
  bound_constants_2 : ℕ → ℕ → ℕ
  bound_constants_fn : ℕ → ℕ → ℕ
  tuple_component_sum : ℕ → ℕ → ℕ → ℕ
  final_bound_gaussian_theta_transformations_2 : ℕ → ℕ → ℕ
  bound_function : ℕ → ℕ


private def bound_constants.shifted_n (K : bound_constants) (n : ℕ) : ℕ := K.bound_constants_fn_2 n + 1

private def bound_constants.degree_bound_gaussian_theta_transformations_2 (K : bound_constants) (N d n : ℕ) : ℕ :=
  K.bound_constants_2 (N + d) (K.shifted_n n)

private def bound_constants.coefficient_count (K : bound_constants) (N d n : ℕ) : ℕ :=
  K.auxiliary_nat_function_g_N_def (N + d) n (K.shifted_n n) (K.degree_bound_gaussian_theta_transformations_2 N d n) + 1

private def bound_constants.size (K : bound_constants) (N d n : ℕ) : ℕ :=
  K.tuple_component_sum (N + d) (K.shifted_n n) (K.degree_bound_gaussian_theta_transformations_2 N d n)

private def bound_constants.intermediate_bound (K : bound_constants) (N d n : ℕ) : ℕ :=
  1 + K.shifted_n n * N + K.degree_bound_gaussian_theta_transformations_2 N d n + 2 + N + K.bound_constants_fn (N + d) (K.shifted_n n) + K.size N d n +
    K.size N d n * (K.size N d n + 1)

private def bound_constants.total_dimension_bound (K : bound_constants) (N d n : ℕ) : ℕ :=
  K.intermediate_bound N d n + K.size N d n

private def bound_constants.scaled_degree_bound_gaussian_theta_transformations (K : bound_constants) (N d n : ℕ) : ℕ :=
  64 * K.coefficient_count N d n * (n + 1) - 1

private def bound_constants.auxiliary_bound_gaussian_theta_transformations (K : bound_constants) (N d n : ℕ) : ℕ :=
  K.final_bound_gaussian_theta_transformations_2 (K.total_dimension_bound N d n) (K.scaled_degree_bound_gaussian_theta_transformations N d n) +
    4 * (n + 1) * K.degree_bound_gaussian_theta_transformations_2 N d n * K.coefficient_count N d n + 1

private def bound_constants.bound (K : bound_constants) (N d n : ℕ) : ℕ :=
  K.auxiliary_nat_function_g_N_def (N + d) n (K.shifted_n n) (K.degree_bound_gaussian_theta_transformations_2 N d n) +
    N * (N * K.auxiliary_bound_gaussian_theta_transformations N d n + K.bound_function N)

private theorem bound_constants.computable_bound_from_components (K : bound_constants)
    (h₁ : Computable K.bound_constants_fn_2)
    (hC : Computable (fun x : ℕ × ℕ × ℕ × ℕ => K.auxiliary_nat_function_g_N_def x.1 x.2.1 x.2.2.1 x.2.2.2))
    (ha : Computable₂ K.bound_constants_2) (hp : Computable₂ K.bound_constants_fn)
    (hF : Computable (fun x : ℕ × ℕ × ℕ => K.tuple_component_sum x.1 x.2.1 x.2.2))
    (left_kernel_of_one_minus_eps : Computable₂ K.final_bound_gaussian_theta_transformations_2) (hc : Computable K.bound_function) :
    Computable (fun x : ℕ × ℕ × ℕ => K.bound x.1 x.2.1 x.2.2) := by
  have add : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have mul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have sub : Computable₂ ((· - ·) : ℕ → ℕ → ℕ) := Primrec.nat_sub.to_comp
  have cN : Computable (fun x : ℕ × ℕ × ℕ => x.1) := Computable.fst
  have cd : Computable (fun x : ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
  have cn : Computable (fun x : ℕ × ℕ × ℕ => x.2.2) := Computable.snd.comp Computable.snd
  have cc : ∀ c : ℕ, Computable (fun _ : ℕ × ℕ × ℕ => c) := fun c => Computable.const c
  have h_computable_add : Computable (fun x : ℕ × ℕ × ℕ => x.1 + x.2.1) := add.comp cN cd
  have cpow : Computable (fun x : ℕ × ℕ × ℕ => K.shifted_n x.2.2) := add.comp (h₁.comp cn) (cc 1)
  have from_lie_algebra_and_group_action : Computable (fun x : ℕ × ℕ × ℕ => K.degree_bound_gaussian_theta_transformations_2 x.1 x.2.1 x.2.2) := ha.comp h_computable_add cpow
  have geometric_decay_term_power_sum_bounds : Computable (fun x : ℕ × ℕ × ℕ =>
      K.auxiliary_nat_function_g_N_def (x.1 + x.2.1) x.2.2 (K.shifted_n x.2.2) (K.degree_bound_gaussian_theta_transformations_2 x.1 x.2.1 x.2.2)) :=
    hC.comp (h_computable_add.pair (cn.pair (cpow.pair from_lie_algebra_and_group_action)))
  have h_computable_17 : Computable (fun x : ℕ × ℕ × ℕ => K.coefficient_count x.1 x.2.1 x.2.2) := add.comp geometric_decay_term_power_sum_bounds (cc 1)
  have mono_monotonicity_growth_bounds_2 : Computable (fun x : ℕ × ℕ × ℕ => K.size x.1 x.2.1 x.2.2) :=
    hF.comp (h_computable_add.pair (cpow.pair from_lie_algebra_and_group_action))
  have cp : Computable (fun x : ℕ × ℕ × ℕ => K.bound_constants_fn (x.1 + x.2.1) (K.shifted_n x.2.2)) :=
    hp.comp h_computable_add cpow
  have h_comp_2 : Computable (fun x : ℕ × ℕ × ℕ => K.intermediate_bound x.1 x.2.1 x.2.2) :=
    add.comp (add.comp (add.comp (add.comp (add.comp (add.comp (add.comp (cc 1)
      (mul.comp cpow cN)) from_lie_algebra_and_group_action) (cc 2)) cN) cp) mono_monotonicity_growth_bounds_2) (mul.comp mono_monotonicity_growth_bounds_2 (add.comp mono_monotonicity_growth_bounds_2 (cc 1)))
  have cls : Computable (fun x : ℕ × ℕ × ℕ => K.total_dimension_bound x.1 x.2.1 x.2.2) :=
    add.comp h_comp_2 mono_monotonicity_growth_bounds_2
  have h_computable_gauss_theta : Computable (fun x : ℕ × ℕ × ℕ => K.scaled_degree_bound_gaussian_theta_transformations x.1 x.2.1 x.2.2) :=
    sub.comp (mul.comp (mul.comp (cc 64) h_computable_17) (add.comp cn (cc 1))) (cc 1)
  have rational_positivity_result : Computable (fun x : ℕ × ℕ × ℕ => K.auxiliary_bound_gaussian_theta_transformations x.1 x.2.1 x.2.2) :=
    add.comp (add.comp (left_kernel_of_one_minus_eps.comp cls h_computable_gauss_theta)
      (mul.comp (mul.comp (mul.comp (cc 4) (add.comp cn (cc 1))) from_lie_algebra_and_group_action) h_computable_17)) (cc 1)
  exact add.comp geometric_decay_term_power_sum_bounds (mul.comp cN (add.comp (mul.comp cN rational_positivity_result) (hc.comp cN)))


private theorem real_valued_contradiction {c C' J n a J₀ l v : ℝ} (hC' : 0 < C')
    (j_squared_eq_neg_one : 0 ≤ J) (hn : 0 ≤ n) (ha : 1 ≤ a) (hJ₀ : 0 ≤ J₀)
    (v_le_bound_expr : v ≤ (c * ((l + C') / (16 * C' * (J + 1))) + 1 / (64 * C' * (n + 1))) *
      (16 * C' * (J + 1)))
    (cl_plus_aj_bound : c * l + a * J / (2 * (n + 1)) ≤ v)
    (left_kernel_of_one_minus_eps : J₀ + 4 * (n + 1) * c * C' + 1 < J) : False := by
  have hq : 0 < n + 1 := by linarith
  have hJ1 : 0 < J + 1 := by linarith
  have e1 : (c * ((l + C') / (16 * C' * (J + 1))) + 1 / (64 * C' * (n + 1))) *
      (16 * C' * (J + 1)) = c * (l + C') + (J + 1) / (4 * (n + 1)) := by
    field_simp; ring
  rw [e1] at v_le_bound_expr
  set w := J / (4 * (n + 1)) with hw
  have hA : a * J / (2 * (n + 1)) = 2 * a * w := by rw [hw]; field_simp; ring
  have hB : (J + 1) / (4 * (n + 1)) = w + 1 / (4 * (n + 1)) := by rw [hw]; ring
  rw [hA] at cl_plus_aj_bound
  rw [hB] at v_le_bound_expr
  have hw0 : 0 ≤ w := div_nonneg j_squared_eq_neg_one (by positivity)
  have w_le_a_w : 2 * w ≤ 2 * a * w := by
    have := mul_le_mul_of_nonneg_right ha hw0
    linarith
  have h1 : w ≤ c * C' + 1 / (4 * (n + 1)) := by linarith
  have j_eq_formula : J = 4 * (n + 1) * w := by rw [hw]; field_simp
  have hu : 4 * (n + 1) * (1 / (4 * (n + 1))) = 1 := by field_simp
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * (n + 1) by positivity)
  have h2 : J ≤ 4 * (n + 1) * (c * C') + 1 := by linarith
  linarith

private theorem height_bound_contradiction_gaussian_theta_transformations_3 (K : bound_constants)
    (hJ₀ : p_adic_bound_property K.final_bound_gaussian_theta_transformations_2)
    (hgp : equivalence_of_vanishing_prop) (hF : bounded_degree_bound_gaussian_theta_transformations K.tuple_component_sum)
    (hsplit : root_factorization_over_alg_closed) (bounded_integer_matrix_span : witt_vector_existence_prop K.bound_constants_2 K.bound_constants_fn)
    (fiber_product_construction : witt_vector_evaluation_coincidence) (hnz : witt_vector_nonvanishing_gaussian_theta_transformations_2)
    (h_cone_admissibility : cone_admissibility_from_vanishing_gaussian_theta_transformations_3) (divisibility_property_for_object : height_bound_with_specialization K.bound_constants_fn_2 K.auxiliary_nat_function_g_N_def)
    {𝒞 : Cone} {g e b N : ℕ} {p₀ : ℕ → ℕ} (hN : 𝒞.bounded_size_condition N) (hg : 0 < g) (h_g_le_n : g ≤ N)
    (heN : e ≤ N) (h_b_le_n : b ≤ N) (cone_witt_cond : 𝒞.cone_witt_vector_condition g e b p₀) {d n : ℕ} (hp₀ : p₀ d ≤ N)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (hd : finrank ℚ L' ≤ d) (t : 𝒞.θ → L) (y : 𝒞.η → L')
    (hadj : IntermediateField.adjoin L (Set.range y) = ⊤)
    (hrel : ∀ G ∈ 𝒞.I, aeval (𝒞.cone_combined_map t y) G = 0) {α : 𝒞.A}
    (hα : aeval (𝒞.cone_combined_map t y) (𝒞.Δ α) ≠ 0) {a₀ : 𝒞.θ} (ha₀ : t a₀ ≠ 0)
    (left_kernel_of_one_minus_eps : (K.auxiliary_bound_gaussian_theta_transformations N d n : ℝ) < logHeight t / finrank ℚ L)
    (boolean_component_weight : (e + 1 / (n + 1 : ℝ)) * (logHeight t / finrank ℚ L) +
                              g * (Real.log |(discr L : ℝ)| / finrank ℚ L) +
                              (K.auxiliary_nat_function_g_N_def (N + d) n (K.shifted_n n) (K.degree_bound_gaussian_theta_transformations_2 N d n) : ℝ) <
      g * (logHeight (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) / finrank ℚ L')) : False := by
  classical
  have h_finrank_pos_2 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have finrank_pos_11 : 0 < finrank ℚ L' := Module.finrank_pos
  have h_finrank_le_2 : finrank ℚ L ≤ finrank ℚ L' :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (algebraMap L L').toRatAlgHom.toLinearMap) (algebraMap L L').injective
  have j_squared_eq_neg_one : 0 ≤ logHeight t / finrank ℚ L := div_nonneg (logHeight_nonneg _) h_finrank_pos_2.le
  obtain ⟨coeff_invert_map, q, h_deformation, hcard, h_subspace_bound, -, hθ, hη, hΦ, -, hwt, hk₁, hW, hΔ, -⟩ := id hN
  have hN' : 𝒞.bounded_size_condition (N + d) := cone_property_upward_closed_norm_set_witt_bounds hN (Nat.le_add_right _ _)
  obtain ⟨ζ, h_zeta_prop_2, h_remainder_6, h_bound_30, h_zeta_cond, h_prop_5, h_last_component_7⟩ :=
    divisibility_property_for_object 𝒞 (N + d) g e d n hN' hg (by omega) (by omega) (by omega) (K.shifted_n n)
      (by unfold bound_constants.shifted_n; omega) (finrank ℚ L) (finrank ℚ L') (K.degree_bound_gaussian_theta_transformations_2 N d n)
      a₀ α L L' rfl rfl hd t y hadj hrel hα ha₀ boolean_component_weight
  have log_height_upper_bound_height_bounds_and_monotonicity : bounded_integer_polynomial_family (lift_polynomial_by_case (d₀ := finrank ℚ L) (d' := finrank ℚ L') coeff_invert_map g e
        (K.shifted_n n) (K.degree_bound_gaussian_theta_transformations_2 N d n)) (K.size N d n) ∧
      (discriminant_element (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α).totalDegree ≤
        K.size N d n ∧
      ∀ m, |(discriminant_element (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α).coeff m| ≤
        K.size N d n :=
    hF 𝒞 (N + d) (finrank ℚ L) (finrank ℚ L') g e (K.shifted_n n) (K.degree_bound_gaussian_theta_transformations_2 N d n) a₀ α coeff_invert_map
      (by omega) (fun G hG => ⟨(h_subspace_bound G hG).1.trans (by omega),
        fun m => ((h_subspace_bound G hG).2 m).trans (by omega)⟩) (by omega) (by omega) (by omega)
      (by omega) (fun y => (hwt y).trans (by omega))
      (fun f => ⟨(hW f).1.trans (by omega), fun m => ((hW f).2 m).trans (by omega)⟩)
      ((hΔ α).1.trans (by omega)) (fun m => ((hΔ α).2 m).trans (by omega)) (by omega) (by omega)
      (by omega) (by omega)
  have kernel_nonzero : ∀ l, (X l : base_ring_multivariate_polynomial 𝒞 (finrank ℚ L) (finrank ℚ L')) ∣
      discriminant_element (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α → ζ l ≠ 0 := by
    rintro l ⟨c, hc⟩ h0
    apply h_remainder_6
    rw [hc, eval_mul, eval_X, h0, zero_mul]
  have hρ := ((hgp 𝒞 (finrank ℚ L) (finrank ℚ L') g e (K.shifted_n n) (K.degree_bound_gaussian_theta_transformations_2 N d n) a₀ α coeff_invert_map
    h_deformation).1 ζ
    (kernel_nonzero _ (by unfold discriminant_element; exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right
      _).mul_right  _).mul_right _)))
    (kernel_nonzero _ (by unfold discriminant_element; exact ((((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right
      _).mul_right  _).mul_right _)))
    (kernel_nonzero _ (by unfold discriminant_element; exact (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right
      _).mul_right  _)))).mp h_zeta_prop_2
  set J := logHeight t / finrank ℚ L with def_j_eq
  set integral_valuation_lift : ℝ := (K.auxiliary_nat_function_g_N_def (N + d) n (K.shifted_n n) (K.degree_bound_gaussian_theta_transformations_2 N d n) : ℝ) with integral_lift_def_eq
  set C' : ℝ := (K.coefficient_count N d n : ℝ) with h_c_def_6
  have hC' : C' = integral_valuation_lift + 1 := by
    rw [h_c_def_6, integral_lift_def_eq]; simp only [bound_constants.coefficient_count]; push_cast; ring
  have h_lift_nonneg : 0 ≤ integral_valuation_lift := Nat.cast_nonneg _
  have h_c_prime_pos : 0 < C' := by linarith
  have negation_vector_bound_4 : ∀ l, bounded_height_framework.negation_vector (ζ l) ≤ C' * (J + 1) := fun l =>
    (h_zeta_cond l).trans (by rw [hC']; nlinarith)
  set J' : ℝ := 16 * C' * (J + 1) with h_j_prime_def
  have hJ1 : 0 < J + 1 := by linarith
  have h_j_prime_pos : 0 < J' := by positivity
  set τ₀ : ℝ := (bounded_height_framework.negation_vector (ζ (den true)) + C') / J' with tau_def
  have h_tau_mul_j_eq : τ₀ * J' = bounded_height_framework.negation_vector (ζ (den true)) + C' := div_mul_cancel₀ _ h_j_prime_pos.ne'
  have h_valuation_nonneg := valuation_nonneg_witt_vector_weight_filtration (ζ (den true))
  have h_tau_nonneg : 0 ≤ τ₀ := div_nonneg (by linarith) h_j_prime_pos.le
  set τ : height_bound_roth_theorem 𝒞 (finrank ℚ L) (finrank ℚ L') → ℝ :=
    fun l => if matches_bool_top true l then τ₀ else 1 / 8 with tau_def_proof
  have hab : K.shifted_n n * b ≤ K.shifted_n n * N := Nat.mul_le_mul_left _ h_b_le_n
  have h_nonneg_prod_3 : 0 ≤ C' * J := mul_nonneg h_c_prime_pos.le j_squared_eq_neg_one
  have v_le_bound_expr := hJ₀ (height_bound_roth_theorem 𝒞 (finrank ℚ L) (finrank ℚ L'))
    (case_analysis_sum_type 𝒞 (finrank ℚ L') coeff_invert_map)
    (lift_polynomial_by_case (d₀ := finrank ℚ L) (d' := finrank ℚ L') coeff_invert_map g e (K.shifted_n n)
      (K.degree_bound_gaussian_theta_transformations_2 N d n)) (discriminant_element (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α)
    (K.total_dimension_bound N d n) (K.intermediate_bound N d n) (K.scaled_degree_bound_gaussian_theta_transformations N d n)
    (poly_system_property_upward_closed log_height_upper_bound_height_bounds_and_monotonicity.1 (Nat.le_add_left _ _)) (log_height_upper_bound_height_bounds_and_monotonicity.2.1.trans (Nat.le_add_left _ _))
    (fun m => (log_height_upper_bound_height_bounds_and_monotonicity.2.2 m).trans (by unfold bound_constants.total_dimension_bound; omega))
    (by unfold bound_constants.intermediate_bound; omega) (Nat.le_add_right _ _)
    J' ζ τ (inject_fin_six 2) (K.degree_bound_gaussian_theta_transformations_2 N d n * τ₀)
    (eval ζ (discriminant_element (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α)) ?_ ?_ hρ h_bound_30
    (mul_nonneg (Nat.cast_nonneg _) h_tau_nonneg) h_remainder_6 dvd_rfl ?_ ?_
  rotate_left
  · have h1 : K.final_bound_gaussian_theta_transformations_2 (K.total_dimension_bound N d n) (K.scaled_degree_bound_gaussian_theta_transformations N d n) ≤
        K.auxiliary_bound_gaussian_theta_transformations N d n := by unfold bound_constants.auxiliary_bound_gaussian_theta_transformations; omega
    have h_coeff_eq_9 : (K.final_bound_gaussian_theta_transformations_2 (K.total_dimension_bound N d n) (K.scaled_degree_bound_gaussian_theta_transformations N d n) : ℝ) ≤
        K.auxiliary_bound_gaussian_theta_transformations N d n := by exact_mod_cast h1
    have h2 : J + 1 ≤ J' := by rw [h_j_prime_def]; nlinarith
    linarith
  · intro l
    by_cases hl : matches_bool_top true l
    · simp only [tau_def_proof, hl, ↓reduceIte]
      refine ⟨?_, h_tau_nonneg, ?_⟩
      · rw [h_tau_mul_j_eq]; linarith [h_prop_5 l hl]
      · rw [div_le_iff₀ h_j_prime_pos, h_j_prime_def]; linarith [negation_vector_bound_4 (den true)]
    · simp only [tau_def_proof, hl, ↓reduceIte]
      refine ⟨?_, by norm_num, le_rfl⟩
      rw [h_j_prime_def]; linarith [negation_vector_bound_4 l]
  · have hB : 0 ≤ C' * (J + 1) := by positivity
    have ring_equiv_mul_div_identity := eval_bound_total_degree (discriminant_element  (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α) ζ
      _ hB negation_vector_bound_4
    have nonvanishing_log_representation := coeff_sum_log_bound
      (discriminant_element (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α) (K.size N d n)
      log_height_upper_bound_height_bounds_and_monotonicity.1.1 log_height_upper_bound_height_bounds_and_monotonicity.2.1 log_height_upper_bound_height_bounds_and_monotonicity.2.2
    have total_coeff_degree : ((discriminant_element (𝒞 := 𝒞) (d₀ := finrank ℚ L) (d' := finrank ℚ L') a₀ α).totalDegree
        : ℝ) ≤ K.size N d n := by exact_mod_cast log_height_upper_bound_height_bounds_and_monotonicity.2.1
    have transition_matrix_existence : K.size N d n + K.size N d n * (K.size N d n + 1) ≤ K.intermediate_bound N d n := by
      unfold bound_constants.intermediate_bound; omega
    have hk : (K.size N d n : ℝ) + K.size N d n * (K.size N d n + 1) ≤ K.intermediate_bound N d n := by
      exact_mod_cast transition_matrix_existence
    have h_bound_cj : C' * (J + 1) ≤ J' := by rw [h_j_prime_def]; nlinarith
    have j_prime_ge_one : 1 ≤ J' := by rw [h_j_prime_def]; nlinarith
    have hs0 : (0 : ℝ) ≤ K.size N d n := Nat.cast_nonneg _
    have e1 := mul_le_mul total_coeff_degree h_bound_cj hB hs0
    have e2 : (K.size N d n : ℝ) * (K.size N d n + 1) ≤
        K.size N d n * (K.size N d n + 1) * J' := le_mul_of_one_le_right (by positivity) j_prime_ge_one
    have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_right hk h_j_prime_pos.le
    linarith
  · intro p _ hkp h_mem_filter_snd
    exact main_pigeonhole_bound_theorem (a' := K.degree_bound_gaussian_theta_transformations_2 N d n) h_deformation hgp hsplit h_cone_admissibility fiber_product_construction hnz
      (cone_polynomial_nonvanishing cone_witt_cond hd finrank_pos_11)
      (bounded_integer_matrix_span 𝒞 (N + d) (finrank ℚ L) (finrank ℚ L') g e b (K.shifted_n n) a₀ (by omega) (by omega)
        (by omega) (by omega) (by omega))
      ζ h_zeta_prop_2 τ τ₀ (fun l hl => by simp only [tau_def_proof, hl, ↓reduceIte]) h_tau_nonneg
      (k := K.intermediate_bound N d n) (by unfold bound_constants.intermediate_bound; omega)
      (by unfold bound_constants.intermediate_bound; omega)
      (le_trans hab (by unfold bound_constants.intermediate_bound; omega))
      (by unfold bound_constants.intermediate_bound; omega) p hkp h_mem_filter_snd
  have hn' : ((K.scaled_degree_bound_gaussian_theta_transformations N d n : ℕ) : ℝ) + 1 = 64 * C' * (n + 1) := by
    have hpos : 1 ≤ 64 * K.coefficient_count N d n * (n + 1) := by
      unfold bound_constants.coefficient_count; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h : K.scaled_degree_bound_gaussian_theta_transformations N d n + 1 = 64 * K.coefficient_count N d n * (n + 1) := by
      unfold bound_constants.scaled_degree_bound_gaussian_theta_transformations; omega
    rw [h_c_def_6]; exact_mod_cast h
  rw [hn', log_bound_eq_real_log h_bound_30] at v_le_bound_expr
  have one_le_dim : (1 : ℝ) ≤ K.shifted_n n := by
    have : 1 ≤ K.shifted_n n := by unfold bound_constants.shifted_n; omega
    exact_mod_cast this
  have h_height_error_eq : (K.auxiliary_bound_gaussian_theta_transformations N d n : ℝ) =
      K.final_bound_gaussian_theta_transformations_2 (K.total_dimension_bound N d n) (K.scaled_degree_bound_gaussian_theta_transformations N d n) +
        4 * (n + 1) * K.degree_bound_gaussian_theta_transformations_2 N d n * C' + 1 := by
    rw [h_c_def_6]; simp only [bound_constants.auxiliary_bound_gaussian_theta_transformations]; push_cast; ring
  rw [h_height_error_eq] at left_kernel_of_one_minus_eps
  exact real_valued_contradiction h_c_prime_pos j_squared_eq_neg_one (Nat.cast_nonneg n) one_le_dim (Nat.cast_nonneg _) v_le_bound_expr h_last_component_7 left_kernel_of_one_minus_eps

private theorem height_upper_bound_gaussian_theta_transformations (K : bound_constants) (hJ₀ : p_adic_bound_property K.final_bound_gaussian_theta_transformations_2)
    (hgp : equivalence_of_vanishing_prop) (hF : bounded_degree_bound_gaussian_theta_transformations K.tuple_component_sum)
    (hsplit : root_factorization_over_alg_closed) (bounded_integer_matrix_span : witt_vector_existence_prop K.bound_constants_2 K.bound_constants_fn)
    (fiber_product_construction : witt_vector_evaluation_coincidence) (hnz : witt_vector_nonvanishing_gaussian_theta_transformations_2)
    (h_cone_admissibility : cone_admissibility_from_vanishing_gaussian_theta_transformations_3) (divisibility_property_for_object : height_bound_with_specialization K.bound_constants_fn_2 K.auxiliary_nat_function_g_N_def)
    (term_mrsfkq : height_bound_property_gaussian_theta_transformations K.bound_function)
    {𝒞 : Cone} {g e b N : ℕ} {p₀ : ℕ → ℕ} (hN : 𝒞.bounded_size_condition N) (hg : 0 < g) (h_g_le_n : g ≤ N)
    (heN : e ≤ N) (h_b_le_n : b ≤ N) (cone_witt_cond : 𝒞.cone_witt_vector_condition g e b p₀) {d n : ℕ} (hp₀ : p₀ d ≤ N)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (hd : finrank ℚ L' ≤ d) (t : 𝒞.θ → L) (y : 𝒞.η → L')
    (hadj : IntermediateField.adjoin L (Set.range y) = ⊤)
    (hrel : ∀ G ∈ 𝒞.I, aeval (𝒞.cone_combined_map t y) G = 0) {α : 𝒞.A}
    (hα : aeval (𝒞.cone_combined_map t y) (𝒞.Δ α) ≠ 0) {a₀ : 𝒞.θ} (ha₀ : t a₀ ≠ 0) :
    g * logHeight (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) / finrank ℚ L' ≤
      (e + 1 / (n + 1 : ℝ)) * logHeight t / finrank ℚ L +
        (g * (Real.log |(discr L : ℝ)| / finrank ℚ L) + (K.bound N d n : ℝ)) := by
  classical
  have h_finrank_pos_2 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have finrank_pos_11 : 0 < finrank ℚ L' := Module.finrank_pos
  have h_finrank_le_2 : finrank ℚ L ≤ finrank ℚ L' :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (algebraMap L L').toRatAlgHom.toLinearMap) (algebraMap L L').injective
  have j_squared_eq_neg_one : 0 ≤ logHeight t / finrank ℚ L := div_nonneg (logHeight_nonneg _) h_finrank_pos_2.le
  have hdisc : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) h_finrank_pos_2.le
    have h := discr_ne_zero L
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs h
    exact_mod_cast this
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have h_log_height_nonneg_3 : 0 ≤ logHeight (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) / finrank ℚ L' :=
    div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hbound : ((K.bound N d n : ℕ) : ℝ) =
      (K.auxiliary_nat_function_g_N_def (N + d) n (K.shifted_n n) (K.degree_bound_gaussian_theta_transformations_2 N d n) : ℝ) +
        N * (N * (K.auxiliary_bound_gaussian_theta_transformations N d n : ℝ) + K.bound_function N) := by
    simp only [bound_constants.bound]; push_cast; ring
  have valuation_compat_3 : (0 : ℝ) ≤ (K.auxiliary_nat_function_g_N_def (N + d) n (K.shifted_n n) (K.degree_bound_gaussian_theta_transformations_2 N d n) : ℝ) :=
    Nat.cast_nonneg _
  rw [mul_div_assoc, mul_div_assoc]
  by_cases left_kernel_of_one_minus_eps : logHeight t / finrank ℚ L ≤ K.auxiliary_bound_gaussian_theta_transformations N d n
  · have h1 := term_mrsfkq 𝒞 N hN L L' t y hrel
    rw [mul_div_assoc] at h1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_decomp_16, -, -, -⟩ := id hN
    have hk₁ : (𝒞.k₁ : ℝ) ≤ N := by exact_mod_cast h_decomp_16
    have g_le_n_real : (g : ℝ) ≤ N := by exact_mod_cast h_g_le_n
    have h2 : (𝒞.k₁ : ℝ) * (logHeight t / finrank ℚ L) ≤ N * K.auxiliary_bound_gaussian_theta_transformations N d n :=
      mul_le_mul hk₁ left_kernel_of_one_minus_eps j_squared_eq_neg_one (Nat.cast_nonneg _)
    have h3 : logHeight (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) / finrank ℚ L' ≤
        N * K.auxiliary_bound_gaussian_theta_transformations N d n + K.bound_function N := by linarith
    have h4 : (g : ℝ) * (logHeight (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) /
        finrank ℚ L') ≤ N * (N * K.auxiliary_bound_gaussian_theta_transformations N d n + K.bound_function N) :=
      mul_le_mul g_le_n_real h3 h_log_height_nonneg_3 (Nat.cast_nonneg _)
    have h5 : 0 ≤ (e + 1 / (n + 1 : ℝ)) * (logHeight t / finrank ℚ L) :=
      mul_nonneg (by positivity) j_squared_eq_neg_one
    have reduction_coordinate_height_dichotomy := mul_nonneg hg0 hdisc
    rw [hbound]
    linarith
  · push Not at left_kernel_of_one_minus_eps
    by_contra h_zero_condition
    push Not at h_zero_condition
    have h7 : (0 : ℝ) ≤ N * (N * (K.auxiliary_bound_gaussian_theta_transformations N d n : ℝ) + K.bound_function N) := by positivity
    rw [hbound] at h_zero_condition
    exact height_bound_contradiction_gaussian_theta_transformations_3 K hJ₀ hgp hF hsplit bounded_integer_matrix_span fiber_product_construction hnz h_cone_admissibility divisibility_property_for_object hN hg h_g_le_n heN h_b_le_n cone_witt_cond hp₀
      L L' hd t y hadj hrel hα ha₀ left_kernel_of_one_minus_eps (by linarith)

theorem conjecture_e_holds : conjecture_e_gaussian_theta_transformations := by
  intro hL hgp hsize hsplit hnorm fiber_product_construction hnz h_cone_admissibility h_fiber_product hgen hcone
  obtain ⟨J₀, h_j_zero_exists, hJ₀⟩ := hL
  obtain ⟨F, hFc, hF⟩ := hsize
  obtain ⟨a', p₀, h_witness_64, h_anon, bounded_integer_matrix_span⟩ := hnorm
  obtain ⟨a₁, C, h_divisibility_7, h_divisibility_3, divisibility_property_for_object⟩ := h_fiber_product
  obtain ⟨type_d, hcone_property, term_mrsfkq⟩ := hcone
  let K : bound_constants := ⟨a₁, C, a', p₀, F, J₀, type_d⟩
  refine ⟨K.bound, K.computable_bound_from_components h_divisibility_7 h_divisibility_3 h_witness_64 h_anon hFc h_j_zero_exists hcone_property, ?_⟩
  intro 𝒞 g e b N intro_context_2 hN hg h_g_le_n heN h_b_le_n cone_witt_cond d n h_distinct_2
  refine hgen 𝒞 g e d _ _ ?_
  intro L L' _ _ _ _ _ hd' t y hadj hrel hΔ ht
  obtain ⟨α, hα⟩ := hΔ
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, t a₀ ≠ 0 := by
    by_contra h; push Not at h; exact ht (funext h)
  exact height_upper_bound_gaussian_theta_transformations K hJ₀ hgp hF hsplit bounded_integer_matrix_span fiber_product_construction hnz h_cone_admissibility divisibility_property_for_object term_mrsfkq hN hg h_g_le_n heN h_b_le_n cone_witt_cond h_distinct_2
    L L' hd' t y hadj hrel hα ha₀

end bounded_height_framework.gaussian_theta_transformations
