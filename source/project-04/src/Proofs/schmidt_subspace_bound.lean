import Proofs.cone_existence_chain
import Proofs.homogenize_eval_independence

noncomputable section

open MvPolynomial bounded_height_framework.main_multivariable_approximation.schmidt_subspace_valuation

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.schmidt_subspace_valuation

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K}
  {t : K} {Δ : MvPolynomial (Fin n) k} {Z : implicit_function_data_main_multivariable_approximation n}

theorem schmidt_subspace_bound_schmidt_subspace_valuation {M : ℕ} {x : Fin (M + 1) → K} {C : Pair (M + 1) n}
    {u : cone_comparison_data C Z} (h_intro_var2 : linear_independence_from_norm_bound) (hL : solution_pair_condition x ξ t Δ u) {m : ℕ}
    (c : Fin m → ℂ) (hc : LinearIndependent k c)
    (F : Fin m → Polynomial (MvPolynomial (Fin n) k)) (E j : ℕ) (B : ℝ)
    (hb : ∀ p ∈ Z.cone_set,
      ‖∑ a, c a * point_map_additive p (F a)‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (Z.ratio_def u.num 1 p) ^ E ≤ B * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j)
    (a : Fin m) : bounded_degree_polynomial_family k x ξ E j (eval_poly_at_point_lift_preservation_main_theorems ξ t (F a)) := by
  obtain ⟨morphism_evaluation_at_points, hX⟩ := hL
  choose X h_x_prop x_eq_inverse_transpose using hX
  intro b
  have gaussian_summability_bound := h_intro_var2 k K (Fin (n + 1)) (Fin m) n ξ t Δ Z c (fun a => F a * X b ^ E)
    (fun l => Polynomial.C (Δ ^ E * homogenizing_vars l ^ j)) (B * ((n : ℝ) + 1) ^ j) morphism_evaluation_at_points hc ?_ a
  · refine algebraic_dependence_scaling_eval_linear_map_and_independence (pow_ne_zero E (aeval_delta_nonzero_eval_linear_map_and_independence morphism_evaluation_at_points)) ?_
    have hg : (fun l => eval_poly_at_point_lift_preservation_main_theorems ξ t (Polynomial.C (Δ ^ E * homogenizing_vars l ^ j))) =
        fun l => aeval ξ Δ ^ E * (Fin.cons 1 ξ : Fin (n + 1) → K) l ^ j := by
      funext l
      rw [eval_poly_over_mv_poly_on_C, map_mul, map_pow, map_pow, aeval_homogenizing_vars]
    have hf : eval_poly_at_point_lift_preservation_main_theorems ξ t (F a * X b ^ E) = eval_poly_at_point_lift_preservation_main_theorems ξ t (F a) * x b ^ E * aeval ξ Δ ^ E := by
      rw [← eval_poly_over_mv_poly_eq_alt, map_mul, map_pow, eval_poly_over_mv_poly_eq_alt, eval_poly_over_mv_poly_eq_alt, x_eq_inverse_transpose b]
      ring
    rw [hg, hf] at gaussian_summability_bound
    exact gaussian_summability_bound
  · intro p hp
    set D := eval p.1 Z.discriminant_bound_polynomial_coefficient_height_bounds
    have hD : D ≠ 0 := hp.2
    have h_pow_bound_8 : point_map_additive p (X b) = Z.ratio_def u.num 1 p b * D := by
      rw [complex_eval_eq_map_then_eval, ← h_x_prop b]
      simp only [implicit_function_data_main_multivariable_approximation.ratio_def, pow_one, D]
      exact (div_mul_cancel₀ _ hD).symm
    have hsum : ∑ a, c a * ring_hom_from_pq (map_polynomial_to_complex (F a * X b ^ E)) p =
        (∑ a, c a * point_map_additive p (F a)) * (Z.ratio_def u.num 1 p b * D) ^ E := by
      simp only [← complex_eval_eq_map_then_eval, map_mul, map_pow, h_pow_bound_8, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have hG : (fun l => ring_hom_from_pq (map_polynomial_to_complex (Polynomial.C (Δ ^ E * homogenizing_vars l ^ j))) p) =
        fun l => D ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l ^ j := by
      funext l
      rw [← complex_eval_eq_map_then_eval, complex_eval_on_C_eq_eval_map, map_mul, map_pow, map_pow, ← morphism_evaluation_at_points.1, map_mul, map_pow,
        map_pow, eval_homogenizing_vars_complex]
    rw [hsum, hG]
    set σ := ∑ a, c a * point_map_additive p (F a)
    set Y := Z.ratio_def u.num 1 p
    have hn : squared_norm_sum_main_multivariable_approximation (fun l => D ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l ^ j) =
        (‖D‖ ^ 2) ^ E * ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j := by
      simp only [squared_norm_sum_main_multivariable_approximation, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [norm_mul, norm_pow, norm_pow]
      ring
    have hl : ‖σ * (Y b * D) ^ E‖ ^ 2 = ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E * (‖D‖ ^ 2) ^ E := by
      rw [norm_mul, norm_pow, norm_mul]
      ring
    rw [hn, hl]
    have h_kappa_prop : ‖Y b‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation Y :=
      Finset.single_le_sum (f := fun i => ‖Y i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)
    have hpos : 0 < (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j := by
      have : 0 ≤ squared_norm_sum_main_multivariable_approximation p.1 := Finset.sum_nonneg fun _ _ => by positivity
      positivity
    have hB : 0 ≤ B := by
      by_contra hneg
      have : B * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hpos
      have : 0 ≤ ‖σ‖ ^ 2 * squared_norm_sum_main_multivariable_approximation Y ^ E := by
        have : 0 ≤ squared_norm_sum_main_multivariable_approximation Y := Finset.sum_nonneg fun _ _ => by positivity
        positivity
      linarith [hb p hp]
    have h1 : ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E ≤ B * (((n : ℝ) + 1) ^ j *
        ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j) :=
      calc ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E ≤ ‖σ‖ ^ 2 * squared_norm_sum_main_multivariable_approximation Y ^ E :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h_kappa_prop E) (by positivity)
        _ ≤ B * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j := hb p hp
        _ ≤ _ := mul_le_mul_of_nonneg_left (one_plus_weight_bound p.1 j) hB
    calc ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E * (‖D‖ ^ 2) ^ E
        ≤ B * (((n : ℝ) + 1) ^ j * ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j) *
            (‖D‖ ^ 2) ^ E :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.schmidt_subspace_valuation

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

open schmidt_subspace_valuation in
theorem opaque_prop_chain_3_instance : nonvanishing_implies_normalized := by
  intro h_intro_var2 k K _ _ _ _ n M x C ξ t Δ Z u E j r S hL hS hbound
  obtain ⟨m, c, F, hc, h_finite_dim_field, hFc⟩ := exists_linear_indep_decomposition k S
  have morphism_evaluation_at_points := hL.1
  set d := Z.eqn.natDegree
  have total_coeff_degree : ∀ i a, F i a ∈ Polynomial.degreeLT (MvPolynomial (Fin n) k) d := by
    intro i a
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro N hN
    exact hFc i a N (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hbound i).1 hN))
  let A : Set (Polynomial (MvPolynomial (Fin n) k)) :=
    Set.range fun ia : Fin r × Fin m => F ia.1 ia.2
  have hinj : ∀ Q ∈ Submodule.span k A, eval_poly_at_point_lift_preservation_main_theorems ξ t Q = 0 → Q = 0 := by
    intro Q hQ h0
    have hQ' : Q ∈ (Polynomial.degreeLT (MvPolynomial (Fin n) k) d).restrictScalars k := by
      refine Submodule.span_le.2 ?_ hQ
      rintro _ ⟨⟨i, a⟩, rfl⟩
      exact total_coeff_degree i a
    by_contra kernel_nonzero
    have hlt : Q.natDegree < d :=
      (Polynomial.natDegree_lt_iff_degree_lt kernel_nonzero).2 (Polynomial.mem_degreeLT.1 hQ')
    exact kernel_nonzero (low_degree_eval_zero_implies_zero morphism_evaluation_at_points hlt h0)
  have h_deformation : ∀ i, S i ∈ Submodule.span ℂ (map_polynomial_to_complex '' A) := by
    intro i
    rw [h_finite_dim_field i]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [C_mul_eq_smul_2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F i a, ⟨(i, a), rfl⟩, rfl⟩)
  obtain ⟨w, hw, h_w_ne_zero⟩ := swap_zero_eval ξ t A (Set.finite_range _) hinj S hS h_deformation
  refine ⟨w, hw, fun a => ?_⟩
  obtain ⟨_, ⟨⟨i, a'⟩, rfl⟩, hwa⟩ := h_w_ne_zero a
  rw [hwa]
  obtain ⟨-, B, hB⟩ := hbound i
  refine schmidt_subspace_bound_schmidt_subspace_valuation h_intro_var2 hL c hc (F i) E j B (fun p hp => ?_) a'
  have := hB p hp
  rwa [h_finite_dim_field i, linear_combination_eval_distributes_eval_linear_map_and_independence] at this

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain
