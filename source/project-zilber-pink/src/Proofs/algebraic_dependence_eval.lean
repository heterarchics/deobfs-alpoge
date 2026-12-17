import Proofs.linear_form_homogeneity

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.algebraic_dependence_evaluation
open MvPolynomial Matrix W W.weighted_homogeneous_constructions smoothness_elimination_density.A Filter Topology

variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}
variable (Y z) in
def unit_coefficient_in_valuation_ring (a : Option τ × κ → ℂ) : Prop := ∀ i, ∃ g h : MvPolynomial (Option τ) ℂ, ¬respects_quadratic_scaling Y z a g ∧
  ∀ x ∈ polynomial_closure Y 1 z, eval (linear_map_lift a x) g * x i = eval (linear_map_lift a x) h
def ev (p : σ → ℂ) : MvPolynomial σ ℂ →ₗ[ℂ] ℂ := (aeval p).toLinearMap
def finset_product_norm_ratio (p : Option τ → ℂ) : MvPolynomial (Option τ) ℂ →ₗ[ℂ] ℂ := (ev p).comp (pderiv none).toLinearMap
theorem eval_linear_map_equals_eval (p : σ → ℂ) (F : MvPolynomial σ ℂ) : ev p F = eval p F := by
  rfl
theorem finset_product_norm_ratio_alt_form (p : Option τ → ℂ) (F : MvPolynomial (Option τ) ℂ) : finset_product_norm_ratio p F = eval p (pderiv none F) := by
  rfl
attribute [irreducible] ev finset_product_norm_ratio

theorem algebraic_fixed_point [Fintype τ] [DecidableEq τ] (v : (Option τ × κ → ℂ) → decision_tree_structure (Option τ) d → ℂ) (boolean_component_weight : ∀ μ, Differentiable ℂ (v · μ))
    (h : ∀ a, respects_quadratic_scaling Y z a (G (v a))) (a) (ha : ¬respects_quadratic_scaling Y z a (pderiv none (G (v a)))) : unit_coefficient_in_valuation_ring Y z a := by
  classical
  intro i
  let b : ℂ → Option τ × κ → ℂ := fun t => rho_of_Dw a ((fun i => a (none, i)) + t • Pi.single i 1)
  have index_three : b 0 = a := by simp only [b, zero_smul, add_zero, recombine_none_recovers_original]
  have bound_iterated : Differentiable ℂ b := (recombine_differentiable a).comp (by fun_prop)
  refine ⟨_, -G fun μ => deriv (fun t => v (b t) μ) 0, ha, fun x hx => ?_⟩
  have d1 : ∀ F, HasDerivAt (fun t => eval (linear_map_lift (b t) x) F) (finset_product_norm_ratio (linear_map_lift a x) F * x i) 0 := fun F => by
    have e : ∀ t, linear_map_lift (b t) x none = linear_map_lift a x none + t * x i := fun t => by
      simp [linear_map_lift, b, rho_of_Dw, add_mul, Finset.sum_add_distrib, Pi.single_apply]
    have := ((closure_transfer_across_spans F (linear_map_lift a x ∘ some)).hasDerivAt (linear_map_lift a x none)).comp_of_eq 0
      ((hasDerivAt_mul_const (x := (0 : ℂ)) (x i)).const_add (linear_map_lift a x none)) (by simp)
    rw [← deoption_commutes_with_derivative_algebraic_dependence_evaluation, mv_to_univariate_eval_pointwise, ← finset_product_norm_ratio_alt_form] at this
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => (mv_to_univariate_eval_pointwise F (linear_map_lift (b t) x)).symm.trans ?_)
    rw [e]
    rfl
  have d2 := HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => (d1 (monomial_to_poly μ)).fun_mul (((boolean_component_weight μ).comp bound_iterated) 0).hasDerivAt
  have d3 := d2.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun t =>
    (eval_applied_to_homogeneous_combination (linear_map_lift (b t) x) (v (b t))).symm.trans (h (b t) x hx)))
  rw [map_neg, ← finset_product_norm_ratio_alt_form, linear_map_applied_to_homogeneous_combination, eval_applied_to_homogeneous_combination, eq_neg_iff_add_eq_zero, dotProduct, dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun μ _ => ?_) d3
  simp only [Function.comp_def, index_three]
  ring

theorem index_type_constructor {e Δ N : ℕ} [IsDomain (PerfectoidData Y 1 z)] (hd : filtered_ring_structure_witt_verschiebung_filtration Y 1 z e Δ) {Φ : (Fin (e + 1) → ℂ) → κ → ℂ} (h1 : AnalyticAt ℂ Φ 0)
    (h2 : Function.Injective (fderiv ℂ Φ 0)) (h3 : map Φ (𝓝 0) = 𝓝[polynomial_closure Y 1 z] (Φ 0)) (h0 : Φ 0 ≠ 0) (hx : Φ 0 ∈ polynomial_closure Y 1 z)
    (hδ : (e + 1) * (Δ * (e + 1) ^ e) = d) (hN : Fintype.card (decision_tree_structure (Option (Fin (e + 1))) d) = N) :
    ∃ M : Option (Fin (e + 1)) × κ → ℕ, (∀ i, M i ≤ N * d + (d + N * d)) ∧ topologically_generates Y z (M ·) ∧ AlgebraicIndependent ℂ (e2_matrix_product Y z (M ·)) ∧
      unit_coefficient_in_valuation_ring Y z (M ·) ∧ ∃ v : decision_tree_structure _ d → ℂ, respects_quadratic_scaling Y z (M ·) (G v) ∧ finset_product_norm_ratio (linear_map_lift (M ·) (Φ 0)) (G v) ≠ 0 := by
  classical
  obtain ⟨p, v, p1, ⟨a₀, p0⟩, v1, v2, v3⟩ := polynomial_matrix_decomposition_algebraic_dependence_evaluation (α := Option (Fin (e + 1)) × κ) (ι := polynomial_closure Y 1 z) (κ := decision_tree_structure _ d)
    (fun a x μ => eval (linear_map_lift a x.1) (monomial_to_poly μ)) d fun x μ => by exact homogeneous_composition_is_homogeneous (monomial_poly_is_homogeneous μ) x.1
  rw [hN] at p1 v1
  have r1 : ∀ k a, respects_quadratic_scaling Y z a (G (v k a)) := fun k a x hx => (eval_applied_to_homogeneous_combination _ _).trans (v2 k a ⟨x, hx⟩)
  have key : ∀ a, p a ≠ 0 → ∀ F : MvPolynomial _ ℂ, F.IsHomogeneous d → respects_quadratic_scaling Y z a F → ∀ φ : _ →ₗ[ℂ] ℂ, φ F ≠ 0 →
      ∃ k, φ (G (v k a)) ≠ 0 := fun a ha F f1 f2 φ l_fixes_vector_c => by
    obtain ⟨w, rfl⟩ := homogeneous_poly_is_linear_combination f1
    simp only [linear_map_applied_to_homogeneous_combination] at l_fixes_vector_c ⊢
    exact v3 a ha w (fun x => (eval_applied_to_homogeneous_combination (linear_map_lift a x.1) w).symm.trans (f2 x x.2)) _ l_fixes_vector_c
  obtain ⟨F, f_i_nonzero, f1, -, f2⟩ := floor_log_theta_inverse_over_f hd 1 (L a₀) fun o => by cases o <;> exact linear_form_is_homogeneous_one_algebraic_dependence_evaluation a₀ _
  rw [mul_one, hδ, show (fun o : Option (Fin (e + 1)) => o.elim 1 fun _ => 1) = 1 from option_tau_card_one] at f1
  let sh : (Option (Fin (e + 1)) → ℂ) → Option (Fin (e + 1)) × κ → ℂ := fun c q =>
    q.1.elim (a₀ q) fun j => c none * a₀ q - c (some j) * a₀ (none, q.2)
  have s1 : Continuous sh := continuous_pi fun ⟨o, i⟩ => by cases o <;> simp only [sh, Option.elim] <;> fun_prop
  obtain ⟨c, c1, c2⟩ := (eval_is_polynomial_function F f_i_nonzero).1.both (y := Pi.single none 1) (eval_is_polynomial_function F f_i_nonzero).2.choose_spec (p1.matrix_content.comp s1) (by
    rwa [Function.comp, show sh _ = a₀ from funext fun ⟨o, i⟩ => by cases o <;> simp [sh]])
  obtain ⟨k₁, matrix_right_inverse⟩ := key _ c2 (aeval (fun o => C (c o) * X none + o.elim 0 fun j => X (some j)) F)
    (scaled_power_adjoin_integral.aeval_preserves_weighted_homogeneity_homogeneous_scaling_and_integral_coefficients (w := 1) (w' := 1) (fun o => ((isHomogeneous_X _ _).C_mul _).add (by
      cases o; exacts [isHomogeneous_zero _ _ _, isHomogeneous_X _ _])) f1) (fun x hx => by
      rw [aeval_evaluation_formula]
      refine Eq.trans (congrArg (eval · F) (funext fun o => ?_)) (vanishing_iff_conditions.1 (height_ratio_of_proportional.2 f2) _ (int_matrix_to_R_smul x hx (c none)))
      cases o <;> simp [linear_map_lift, sh, sub_mul, Finset.mul_sum, mul_assoc, mul_left_comm]) (ev (Pi.single none 1)) (by
      rw [eval_linear_map_equals_eval, aeval_evaluation_formula]
      exact (congrArg (eval · F) (funext fun o => by cases o <;> simp)).trans_ne c1)
  have l1 : polynomial_function_family (N * d) fun a => ev (Pi.single none 1) (G (v k₁ a)) := by
    simp only [linear_map_applied_to_homogeneous_combination]
    exact polynomial_function_family.height_sum_le_bounded_arithmetic_instances_3 _ fun μ => ((polynomial_function_family.const (n := 0) _).mul (v1 k₁ μ)).mono (by simp)
  have nn := nonvanishing_implies_generation _ l1.matrix_content fun a ha => ⟨_, linear_combination_is_homogeneous _, eval_linear_map_equals_eval _ _ ▸ ha, r1 k₁ a⟩
  obtain ⟨a₁, a1, a2⟩ := unit_avoidance_subset h1 h2 h3 (p1.mul l1) (mul_ne_zero c2 matrix_right_inverse)
  have n1 := nn _ (right_ne_zero_of_mul a1)
  generalize Φ 0 = x₀ at *
  obtain ⟨q_bracket_bound, b₀, pm_identity⟩ := eval_is_polynomial_function (∏ x ∈ (n1.box_sum_over_finite_set (linear_map_lift a₁ x₀ ∘ some)).toFinset.erase x₀, ∑ i, C (x i - x₀ i) * X i)
    (Finset.prod_ne_zero_iff.2 fun x hx e0 => Finset.ne_of_mem_erase hx (funext fun i => by
      simpa [Pi.single_apply, sub_eq_zero] using congrArg (eval (Pi.single i 1)) e0))
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := q_bracket_bound.both (y := fun i => a₁ (none, i)) pm_identity (p1.matrix_content.comp (recombine_differentiable a₁).continuous) (by
    rw [Function.comp, recombine_none_recovers_original]; exact left_ne_zero_of_mul a1)
  have shift_two : topologically_generates Y z (rho_of_Dw a₁ b) := n1
  obtain ⟨n, m1, H, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩ := invariant_submodule_trivial hd shift_two (x₀ := x₀) a2 fun x hx e0 => by_contra fun hn => by
    rw [map_prod] at bound_iterated
    refine Finset.prod_ne_zero_iff.1 bound_iterated x (Finset.mem_erase.2 ⟨hn, (Set.Finite.mem_toFinset _).2
      ⟨hx, funext fun j => congrFun e0 (some j)⟩⟩) ?_
    simpa [linear_map_lift, rho_of_Dw, mul_sub, mul_comm, sub_eq_zero] using congrFun e0 none
  obtain ⟨o, ho⟩ := Function.ne_iff.1 fun e0 => h0 (shift_two.integrable_zero_2 _ hx e0)
  have d0 : n ≤ d := m1.trans (hδ ▸ Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨k₂, matrix_left_inverse⟩ := key _ k_leq_R_bound (H * X o ^ (d - n)) (by
      simpa only [one_mul, Nat.add_sub_cancel' d0] using double_poly_map.mul ((isHomogeneous_X ℂ o).pow (d - n)))
    (fun x hx => by rw [map_mul, ad_J_is_idempotent_cubed x hx, zero_mul]) (finset_product_norm_ratio (linear_map_lift (rho_of_Dw a₁ b) x₀)) (by
      rw [finset_product_norm_ratio_alt_form, pderiv_mul, map_add, map_mul, map_mul, ad_J_is_idempotent_cubed _ hx, zero_mul, add_zero, map_pow, eval_X]
      exact mul_ne_zero galois_division_valuation (pow_ne_zero _ ho))
  have choice_q_H_pi_bound : polynomial_function_family (d + N * d) fun a => finset_product_norm_ratio (linear_map_lift a x₀) (G (v k₂ a)) := by
    simp only [linear_map_applied_to_homogeneous_combination]
    simp only [finset_product_norm_ratio_alt_form]
    exact polynomial_function_family.height_sum_le_bounded_arithmetic_instances_3 _ fun μ => ((homogeneous_composition_is_homogeneous (monomial_poly_is_homogeneous μ).pderiv x₀).mono (Nat.sub_le _ _)).mul (v1 k₂ μ)
  obtain ⟨a, a3, a_le_t_minus_invR_times_J_with_Q⟩ := l1.both matrix_right_inverse choice_q_H_pi_bound.matrix_content matrix_left_inverse
  obtain ⟨M, transfer_integral_closure, galois_analytic_div⟩ := (l1.mul choice_q_H_pi_bound).lift_compat_map_eq (mul_ne_zero a3 a_le_t_minus_invR_times_J_with_Q)
  have degree_triple := nn _ (left_ne_zero_of_mul galois_analytic_div)
  exact ⟨M, transfer_integral_closure, degree_triple, (hom_zero_case _ _ a2.lift_equiv degree_triple 0).1, algebraic_fixed_point (v k₂) (fun μ x => ((v1 k₂ μ).analytic x trivial).differentiableAt) (r1 k₂) _
    fun h => right_ne_zero_of_mul galois_analytic_div ((finset_product_norm_ratio_alt_form _ _).trans (h _ hx)), _, r1 k₂ _, right_ne_zero_of_mul galois_analytic_div⟩

theorem bound_sum_fintype {R : Type} [CommRing R] (c : ℕ → R) (f q : R) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), c m * (f * q) ^ m * q ^ (n - m) = q ^ n * ∑ m ∈ Finset.range (n + 1), c m * f ^ m := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
  rw [Nat.add_sub_cancel_left]
  ring
theorem partial_derivative_divisibility [IsDomain (PerfectoidData Y 1 z)] [Fintype τ] {a : Option τ × κ → ℂ} (nn : topologically_generates Y z a) (ind : AlgebraicIndependent ℂ (e2_matrix_product Y z a))
    (pr : unit_coefficient_in_valuation_ring Y z a) {F : MvPolynomial (Option τ) ℂ} (f1 : F.IsHomogeneous d) (f2 : respects_quadratic_scaling Y z a F) (k : ℕ) (f : A → ℂ) (i : ℕ)
    (P Q : MvPolynomial κ ℂ) (hi : Int Y Set.univ k f z) (hP : P.IsHomogeneous (i + k)) (hQ : Q.IsHomogeneous i)
    (q0 : ∃ y ∈ Y, eval (z y) Q ≠ 0) (h : ∀ y ∈ Y, f y * eval (z y) Q = eval (z y) P) : ∃ R : MvPolynomial κ ℂ,
      R.IsHomogeneous (d - 1 + k) ∧ ∀ y ∈ Y, eval (z y) Q ≠ 0 → f y * eval (z y) (aeval (L a) (pderiv none F)) = eval (z y) R := by
  let _ := (aeval (e2_matrix_product Y z a) : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial τ ℂ) (PerfectoidData Y 1 z) := IsScalarTower.of_algebraMap_eq fun r => ((aeval _).commutes r).symm
  have : FaithfulSMul (MvPolynomial τ ℂ) (PerfectoidData Y 1 z) := (faithfulSMul_iff_algebraMap_injective _ _).2 ind
  have : Algebra.IsIntegral (MvPolynomial τ ℂ) (PerfectoidData Y 1 z) := ⟨nn.int⟩
  have tr : ∀ H, (optionEquivLeft ℂ τ H).aeval (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z (L a none)) = approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z (aeval (L a) H) := fun H => by
    refine (opt _ _ H).trans ?_
    rw [comp_aeval_apply]
    exact congrArg (aeval · H) (funext fun o => by cases o <;> rfl)
  have q_bracket_bound : approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z Q ≠ 0 := fun e0 => by
    obtain ⟨y, hy, e⟩ := q0
    exact e ((weighted_homogeneous_kernel_iff_vanishes_on_u hQ).1 e0 y hy)
  obtain ⟨r, hr⟩ := computable_cond (P := MvPolynomial τ ℂ) (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z (L a none)) (fun i => approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z (X i)) (fun T hT => gen (T.restrictScalars ℂ) hT) (fun i => by
    obtain ⟨g, h, g_at_base, e⟩ := pr i
    refine ⟨optionEquivLeft ℂ τ g, optionEquivLeft ℂ τ h, by rw [tr]; exact mt vanishing_iff_conditions.1 g_at_base, ?_⟩
    rw [tr, tr, ← map_mul, ← sub_eq_zero, ← map_sub, vanishing_iff_on_variety]
    intro x hx
    rw [map_sub, map_mul, aeval_linear_form_commutes, aeval_linear_form_commutes, eval_X, e x hx, sub_self]) _ ((tr F).trans (vanishing_iff_conditions.2 f2)) (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z P) _ q_bracket_bound (by
    obtain ⟨H, h1, h2, h3⟩ := hi
    refine ⟨H.map (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z).toRingHom, h1.map _, ?_⟩
    have h4 : approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z (∑ m ∈ Finset.range (H.natDegree + 1), H.coeff m * P ^ m * Q ^ (H.natDegree - m)) = 0 := by
      refine (weighted_homogeneous_kernel_iff_vanishes_on_u (j := H.natDegree * (i + k)) (IsHomogeneous.sum _ _ _ fun m hm => ?_)).2 fun y hy => ?_
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
        convert ((h2 m).1.mul (hP.pow m)).mul (hQ.pow (H.natDegree - m)) using 1
        rw [hj, Nat.add_sub_cancel_left]
        ring
      · simp only [map_sum, map_mul, map_pow, ← h y hy]
        rw [bound_sum_fintype, ← Polynomial.eval₂_eq_sum_range, h3 y hy, mul_zero]
    have h5 := congrArg (algebraMap _ (FractionRing (PerfectoidData Y 1 z))) h4
    have pm_identity := (map_ne_zero_iff _ (IsFractionRing.injective _ (FractionRing (PerfectoidData Y 1 z)))).2 q_bracket_bound
    simp only [map_sum, map_mul, map_pow, map_zero] at h5
    rw [← div_mul_cancel₀ (algebraMap _ _ (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Y 1 z P)) pm_identity, bound_sum_fintype] at h5
    rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
    exact (mul_eq_zero.1 h5).resolve_left (pow_ne_zero _ pm_identity))
  obtain ⟨r, rfl⟩ := weighted_eval_alg_hom_surjective r
  rw [← option_equiv_commutes_with_pderiv_none, tr, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, height_ratio_of_proportional, map_sub, sub_eq_zero] at hr
  refine ⟨_, homogeneousComponent_isHomogeneous _ r, fun y hy e => mul_right_cancel₀ e ?_⟩
  have h1 := congrArg (fun p => (p ⟨y, hy⟩).coeff (d - 1 + k + i)) hr
  rw [aeval_homogeneous_X_substitution Y 1 z ((aeval_preserves_homogeneity_algebraic_dependence_evaluation a f1.pderiv).mul hP), map_mul (span_membership_set Y 1 z), Pi.mul_apply, aeval_homogeneous_X_substitution Y 1 z hQ, ← mul_assoc,
    Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow, co_set_is_cone, Polynomial.coeff_X_pow,
    ite_eq_left (by omega), one_mul, map_mul, ← h y hy] at h1
  exact Eq.trans (by ring) h1

theorem coeff_natural_bound [Fintype τ] [DecidableEq τ] (M : Option τ × κ → ℕ) (D : ℕ) (hM : ∀ i, M i ≤ D) (μ : decision_tree_structure (Option τ) d) (ν : κ →₀ ℕ) :
    ∃ c ≤ d * (Fintype.card κ * D + 1) ^ d, (aeval (L (M ·)) (pderiv none (monomial_to_poly μ))).coeff ν = (c : ℕ) := by
  let E : MvPolynomial κ ℕ := C (μ.1 none) * ∏ o, (∑ i, C (M (o, i)) * X i) ^ (μ.1 - Finsupp.single none 1 : _ →₀ ℕ) o
  refine ⟨E.coeff ν, le_trans (b := eval 1 E) ?_ ?_, ?_⟩
  · by_cases h : ν ∈ E.support
    · rw [eval_eq]
      simpa using Finset.single_le_sum (f := E.coeff) (fun _ _ => Nat.zero_le _) h
    · rw [notMem_support_iff.1 h]; exact Nat.zero_le _
  · simp only [E, map_mul, map_prod, map_pow, map_sum, eval_C, eval_X, Pi.one_apply, mul_one]
    refine Nat.mul_le_mul ((Finset.single_le_sum (f := μ.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans (monomial_sum_finsupp_to_prod μ).le) ?_
    conv_rhs => rw [← monomial_sum_finsupp_to_prod μ, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod' fun o _ => (Nat.pow_le_pow_left (Nat.le_succ_of_le ?_) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le _ _))
    simpa using Finset.sum_le_card_nsmul Finset.univ _ D fun i _ => hM (o, i)
  · refine Eq.trans (congrArg (fun p : MvPolynomial κ ℂ => p.coeff ν) ?_) (coeff_map (Nat.castRingHom ℂ) E ν)
    rw [monomial_to_poly, pderiv_monomial, aeval_monomial, Finsupp.prod_pow]
    simp [E, L]

theorem coeff_complex_height_bound [Fintype τ] [DecidableEq τ] (M : Option τ × κ → ℕ) (D : ℕ) (hM : ∀ i, M i ≤ D) (w : decision_tree_structure (Option τ) d → ℂ) {B : ℝ}
    (hw : ∀ μ, bounded_integral_element_conjecture_hypothesis_coercions B (w μ)) (ν : κ →₀ ℕ) : bounded_integral_element_conjecture_hypothesis_coercions (Fintype.card (decision_tree_structure (Option τ) d) + (d + d * (Fintype.card κ * D)) + B)
      ((aeval (L (M ·)) (pderiv none (G w))).coeff ν) := by
  choose c c1 c2 using fun μ : decision_tree_structure _ d => coeff_natural_bound M D hM μ ν
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (Option τ) ℂ →ₗ[ℂ] ℂ, ∀ F, φ F = (aeval (L (M ·)) (pderiv none F)).coeff ν :=
    ⟨lcoeff ℂ ν ∘ₗ (aeval (L (M ·))).toLinearMap ∘ₗ (pderiv none).toLinearMap, fun _ => rfl⟩
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have := matrix_determinant_and_nullspace.linear_combination_of_evaluations (B' := Fintype.card (decision_tree_structure (Option τ) d) + (d + d * (Fintype.card κ * D))) Finset.univ (fun μ => c μ) w
    (fun μ _ => hw μ) ((Finset.sum_le_card_nsmul _ _ (d * (Fintype.card κ * D + 1) ^ d : ℝ) fun μ _ => by
      rw [Int.cast_natCast, Nat.abs_cast]; exact_mod_cast c1 μ).trans (by
      rw [Finset.card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_add, Real.exp_nat_mul]
      gcongr
      exacts [ex _, ex _, Real.add_one_le_exp _]))
  rw [← hφ, linear_map_applied_to_homogeneous_combination]
  simpa only [hφ, c2, Int.cast_natCast, dotProduct] using this
theorem one_point_case_split_teichmuller_lift_aggregation {S : Set (κ → ℂ)} {x w : κ → ℂ} (h : x ∈ Submodule.span ℂ S) (h0 : w ⬝ᵥ x ≠ 0) : ∃ v ∈ S, w ⬝ᵥ v ≠ 0 := by
  by_contra hn
  push Not at hn
  refine h0 (Submodule.span_induction (p := fun v _ => w ⬝ᵥ v = 0) hn ?_ ?_ ?_ h) <;> simp +contextual
theorem property_R_monotone [Fintype τ] [DecidableEq τ] {e Δ Q N : ℕ} {B : ℝ} (h : theta_function_properties_trace_identities_and_valuation_bounds Y 1 z e Δ Q B) (hB : 0 ≤ B) (hQ : d ≤ Q) (M : Option τ × κ → ℕ)
    (D : ℕ) (hM : ∀ i, M i ≤ D) (hN : Fintype.card (decision_tree_structure (Option τ) d) = N) (v : decision_tree_structure _ d → ℂ) (boolean_component_weight : respects_quadratic_scaling Y z (M ·) (G v))
    (φ : _ →ₗ[ℂ] ℂ) (h0 : φ (G v) ≠ 0) : ∃ v : decision_tree_structure _ d → ℂ, respects_quadratic_scaling Y z (M ·) (G v) ∧ φ (G v) ≠ 0 ∧ ∀ ν,
      bounded_integral_element_conjecture_hypothesis_coercions (N + (d + d * (Fintype.card κ * D)) + N * (d * (Fintype.card κ * D + B) + N)) ((aeval (L (M ·)) (pderiv none (G v))).coeff ν) := by
  obtain ⟨S, sY, s1, s2⟩ := h.special_mu_set
  choose! l p_adic_prime_nonzero l1 using s1
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have zc : ∀ y ∈ S, l y • z y ∈ polynomial_closure Y 1 z := fun y hy P hP => hP _ ⟨y, sY hy, l y, by simp [_root_.funext_iff]⟩
  have sp := matrix_determinant_and_nullspace.null_space_span_bound_bounded_integral_element S _ (fun y (μ : decision_tree_structure _ d) => eval (linear_map_lift (M ·) (l y • z y)) (monomial_to_poly μ)) (d * (Fintype.card κ * D + B)) N
    (by positivity) (fun y μ => by
      rw [monomial_to_poly, eval_monomial, one_mul, Finsupp.prod_pow]
      refine matrix_determinant_and_nullspace.mono (matrix_determinant_and_nullspace.height_prod_le _ _ (fun o => μ.1 o * (Fintype.card κ * D + B)) fun o _ => matrix_determinant_and_nullspace.pow ?_ _) ?_
      · simpa [linear_map_lift] using matrix_determinant_and_nullspace.linear_combination_of_evaluations Finset.univ (fun i => M (o, i)) _ (fun i _ => l1 y y.2 i) (le_trans (by
          simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (M (o, i) : ℝ)) D fun i _ => Nat.cast_le.2 (hM _))
          (ex (Fintype.card κ * D)))
      · rw [← Finset.sum_mul, ← Nat.cast_sum, monomial_sum_finsupp_to_prod])
    ((Submodule.finrank_le _).trans (by simpa using hN.le)) v fun y => (eval_applied_to_homogeneous_combination _ v).symm.trans (boolean_component_weight _ (zc y y.2))
  rw [linear_map_applied_to_homogeneous_combination] at h0
  obtain ⟨w, ⟨w_of_EE_identity, w_of_WEx_identity⟩, w_is_grade_zero⟩ := one_point_case_split_teichmuller_lift_aggregation sp h0
  rw [← linear_map_applied_to_homogeneous_combination] at w_is_grade_zero
  refine ⟨w, vanishing_iff_conditions.1 ((weighted_homogeneous_kernel_iff_vanishes_on_u (aeval_preserves_homogeneity_algebraic_dependence_evaluation _ (linear_combination_is_homogeneous w))).2 (s2 d hQ _ (aeval_preserves_homogeneity_algebraic_dependence_evaluation _ (linear_combination_is_homogeneous w)) fun y hy => ?_)), w_is_grade_zero, fun ν => ?_⟩
  · have := (eval_applied_to_homogeneous_combination _ w).trans (w_of_EE_identity ⟨y, hy⟩)
    rw [linear_form_scaling, homogeneous_eval_scalar_mul (linear_combination_is_homogeneous w)] at this
    rw [aeval_linear_form_commutes]
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (p_adic_prime_nonzero y hy))
  · have := coeff_complex_height_bound M D hM w w_of_WEx_identity ν
    rwa [hN] at this

theorem rational_num_bound (N d k B W : ℝ) (n0 : 0 ≤ N) (d0 : 0 ≤ d) (kappa_injective : 0 ≤ k) (index_three : 0 ≤ B) (a1 : N ≤ W) (a2 : d ≤ W) (a3 : k ≤ W) (a_le_t_minus_invR_times_J_with_Q : B ≤ W)
    (ackermann_bound_by_A : 2 ≤ W) : N + (d + d * (k * (N * d + (d + N * d)))) + N * (d * (k * (N * d + (d + N * d)) + B) + N) ≤ W ^ 9 := by
  have up : ∀ i ≤ 5, W ^ i ≤ W ^ 5 := fun i hi => pow_le_pow_right₀ (by linarith) hi
  have w_is_grade_zero : 0 ≤ W := by linarith
  calc _ ≤ W + (W + W * (W * (W * W + (W + W * W)))) + W * (W * (W * (W * W + (W + W * W)) + W) + W) := by gcongr
    _ = 2 * W ^ 1 + W ^ 2 + 2 * W ^ 3 + 3 * W ^ 4 + 2 * W ^ 5 := by ring
    _ ≤ 2 ^ 4 * W ^ 5 := by linarith [pow_nonneg w_is_grade_zero 5, up 1 (by omega), up 2 (by omega), up 3 (by omega), up 4 (by omega)]
    _ ≤ W ^ 4 * W ^ 5 := by gcongr
    _ = _ := by ring

theorem homogeneous_polynomial_division_exists : homogeneous_polynomial_division := by
  classical
  refine fun e => ⟨((e + 1) ^ (e + 1) + 1) * (e + 2) * 9, fun A κ _ Y z Δ B hB h hs => ?_⟩
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  obtain ⟨d, hδ⟩ : ∃ d, (e + 1) * (Δ * (e + 1) ^ e) = d := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (decision_tree_structure (Option (Fin (e + 1))) d) = N := ⟨_, rfl⟩
  have d1 : d + 1 ≤ (Δ + 2) ^ (E + 1) := by
    have : E < (Δ + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : ∀ j ≤ e + 2, (d + 1) ^ j ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := fun j hj =>
    (Nat.pow_le_pow_right (by omega) hj).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left d1 _)
  have d3 := (hN ▸ card_degree_d_monomials_le _ d).trans (d2 _ (by simp))
  have D4_vec_mul_injective := d2 1 (by omega)
  have complex_sum_bounded_by := (Nat.pow_le_pow_left (by omega : d - 1 + 1 ≤ d + 1) e).trans (d2 e (by omega))
  have derivation_six_is_zero : Δ + 2 ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := Nat.le_self_pow (by positivity) _
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have zero_pos_def : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have w_of_EE_identity : (Δ + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) :=
    le_self_pow₀ (by linarith) (by positivity)
  have w_of_WEx_identity : (((Δ + 2) ^ ((E + 1) * (e + 2)) : ℕ) : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [pow_mul] at h
  rw [pow_mul, pow_mul (_ : ℝ)]
  generalize (Δ + 2) ^ ((E + 1) * (e + 2)) = U at *
  generalize (Δ + Fintype.card κ + B + 2 : ℝ) ^ ((E + 1) * (e + 2)) = W at *
  have triple_product_of_t_minus_one_is_zero : U + U * U ≤ U ^ 9 := le_trans (by nlinarith [Nat.mul_le_mul_right (U * U) (show 2 ≤ U by omega)])
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 9))
  rw [pow_one] at D4_vec_mul_injective
  have hW := rational_num_bound N d _ B W (Nat.cast_nonneg _) (Nat.cast_nonneg _) c0 hB (le_trans (Nat.cast_le.2 d3) w_of_WEx_identity)
    (le_trans (Nat.cast_le.2 (by omega : d ≤ U)) w_of_WEx_identity) (by linarith) (by linarith) (by linarith)
  choose 𝒟 e1 e2 using fun y : Y => show ∃ 𝒟 : MvPolynomial κ ℂ, eval (z y) 𝒟 ≠ 0 ∧ 𝒟.IsHomogeneous (d - 1) ∧
      (∀ μ, bounded_integral_element_conjecture_hypothesis_coercions (W ^ 9) (𝒟.coeff μ)) ∧ ∀ k f i (P Q : MvPolynomial κ ℂ), Int Y Set.univ k f z → P.IsHomogeneous (i + k) →
      Q.IsHomogeneous i → (∃ y ∈ Y, eval (z y) Q ≠ 0) → (∀ y ∈ Y, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ,
      R.IsHomogeneous (d - 1 + k) ∧ ∀ y ∈ Y, eval (z y) Q ≠ 0 → f y * eval (z y) 𝒟 = eval (z y) R by
    obtain ⟨Φ, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := hs y y.2
    have : IsDomain (PerfectoidData Y 1 z) := weighted_eval_range_is_domain h.divisor_x_is_variable ⟨y, y.2⟩
    rw [← variety_as_common_zeros, ← p2] at ad_H_is_diagonalizable
    obtain ⟨M, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, v, transfer_integral_closure, galois_analytic_div⟩ := index_type_constructor h.deg p1 pow_four_le_two_pow ad_H_is_diagonalizable (p2 ▸ two_pow_le_ack_three) (fun P hP => hP _ ⟨y, y.2, 1, by simp [p2]⟩) hδ hN
    obtain ⟨w, t1, t2, sum_bounded_by_next_growth⟩ := property_R_monotone h hB (by omega) M _ m1 hN v transfer_integral_closure _ galois_analytic_div
    exact ⟨_, by rw [aeval_linear_form_commutes, ← p2, ← finset_product_norm_ratio_alt_form]; exact t2, aeval_preserves_homogeneity_algebraic_dependence_evaluation _ (linear_combination_is_homogeneous w).pderiv, fun μ => matrix_determinant_and_nullspace.mono (sum_bounded_by_next_growth μ) (by push_cast; exact hW),
      partial_derivative_divisibility double_poly_map ad_J_is_idempotent_cubed galois_division_valuation (linear_combination_is_homogeneous w) t1⟩
  obtain ⟨m, m1, I, ⟨J, delta_x_expansion_sum⟩, delta_eq_difference⟩ := bounded_independent_columns_decomposition (fun y q : Y => eval (z y) (𝒟 q)) (Δ * (d - 1 + 1) ^ e) fun r J left_kernel_of_one_minus_eps =>
    h.deg (d - 1) r (fun i => 𝒟 (J i)) (fun i => (e2 (J i)).1) left_kernel_of_one_minus_eps
  refine ⟨d - 1, m, 𝒟 ∘ J, le_trans (add_le_add (by omega) (m1.trans (Nat.mul_le_mul (by omega) complex_sum_bounded_by))) triple_product_of_t_minus_one_is_zero, fun y hy => ?_,
    fun j => e2 (J j)⟩
  obtain ⟨c, hc⟩ := delta_eq_difference J delta_x_expansion_sum ⟨y, hy⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hc ⟨y, hy⟩).symm.trans_ne (e1 ⟨y, hy⟩))
  exact ⟨j, right_ne_zero_of_mul hj⟩

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.algebraic_dependence_evaluation
