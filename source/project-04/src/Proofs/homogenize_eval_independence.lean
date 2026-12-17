import Proofs.ideal_sheaf_implication_chain
import Proofs.poly_evaluation_maps
import Proofs.coeff_map_poly_decomposition
import Proofs.eval_linear_map_transfer

noncomputable section

open MvPolynomial

namespace bounded_height_framework.main_multivariable_approximation.schmidt_subspace_valuation

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K}
  {t : K} {Δ : MvPolynomial (Fin n) k} {Z : implicit_function_data_main_multivariable_approximation n}

omit [Field K] [Algebra k K] in
theorem homogenize_preserves_nat_degree (P : Polynomial (MvPolynomial (Fin n) k)) :
    (map_polynomial_to_complex P).natDegree = P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective
    (MvPolynomial.map_injective _ (algebraMap k ℂ).injective) P

theorem low_degree_eval_zero_implies_zero (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) {Q : Polynomial (MvPolynomial (Fin n) k)}
    (hQ : Q.natDegree < Z.eqn.natDegree) (h0 : eval_poly_at_point_lift_preservation_main_theorems ξ t Q = 0) : Q = 0 := by
  obtain ⟨-, ⟨P, hP, -, hdvd⟩, -⟩ := morphism_evaluation_at_points
  rw [hP, homogenize_preserves_nat_degree] at hQ
  exact Polynomial.eq_zero_of_dvd_of_natDegree_lt ((hdvd Q).1 h0) hQ

theorem aeval_delta_nonzero_eval_linear_map_and_independence (morphism_evaluation_at_points : complex_analytic_data_condition ξ t Δ Z) : aeval ξ Δ ≠ 0 := by
  intro h
  have hC : Polynomial.C Δ = 0 :=
    low_degree_eval_zero_implies_zero morphism_evaluation_at_points (by rw [Polynomial.natDegree_C]; exact Z.degree_pos)
      (by rw [eval_poly_over_mv_poly_on_C]; exact h)
  apply Z.period_pair_discriminant_nonzero
  rw [morphism_evaluation_at_points.1, Polynomial.C_eq_zero.1 hC, map_zero]

omit [Algebra k ℂ] in
theorem algebraic_dependence_scaling_eval_linear_map_and_independence {κ : Type} {g : κ → K} {f D : K} (hD : D ≠ 0)
    (h : valuation_dominance_condition_main_multivariable_approximation k (fun l => D * g l) (f * D)) : valuation_dominance_condition_main_multivariable_approximation k g f := by
  intro O hO
  obtain ⟨l, hl⟩ := h O hO
  refine ⟨l, ?_⟩
  simp only [map_mul] at hl
  have fatou_component : O.valuation D ≠ 0 := by simpa using hD
  rw [mul_comm (O.valuation D)] at hl
  exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 fatou_component)).1 hl

omit [Algebra k ℂ] [Field K] [Algebra k K] in
theorem one_plus_weight_bound (y : complex_vector_main_multivariable_approximation n) (j : ℕ) :
    (1 + squared_norm_sum_main_multivariable_approximation y) ^ j ≤ ((n : ℝ) + 1) ^ j * ∑ l, (‖(Fin.cons 1 y : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j := by
  set a : Fin (n + 1) → ℝ := fun l => ‖(Fin.cons 1 y : Fin (n + 1) → ℂ) l‖ ^ 2 with ha
  have hsum : 1 + squared_norm_sum_main_multivariable_approximation y = ∑ l, a l := by
    simp [ha, Fin.sum_univ_succ, squared_norm_sum_main_multivariable_approximation]
  obtain ⟨l₀, -, hl₀⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have h1 : ∑ l, a l ≤ ((n : ℝ) + 1) * a l₀ := by
    have := Finset.sum_le_card_nsmul Finset.univ a (a l₀) fun l _ => hl₀ l (Finset.mem_univ l)
    simpa [nsmul_eq_mul] using this
  have h0 : 0 ≤ ∑ l, a l := Finset.sum_nonneg fun l _ => by positivity
  have h2 : a l₀ ^ j ≤ ∑ l, a l ^ j :=
    Finset.single_le_sum (f := fun l => a l ^ j) (fun l _ => by positivity) (Finset.mem_univ l₀)
  rw [hsum]
  calc (∑ l, a l) ^ j ≤ (((n : ℝ) + 1) * a l₀) ^ j := pow_le_pow_left₀ h0 h1 j
    _ = ((n : ℝ) + 1) ^ j * a l₀ ^ j := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

def homogenizing_vars : Fin (n + 1) → MvPolynomial (Fin n) k := Fin.cons 1 MvPolynomial.X

omit [Algebra k ℂ] in
theorem aeval_homogenizing_vars (ξ : Fin n → K) (l : Fin (n + 1)) :
    aeval ξ (homogenizing_vars (k := k) l) = (Fin.cons 1 ξ : Fin (n + 1) → K) l := by
  refine Fin.cases ?_ (fun i => ?_) l <;> simp [homogenizing_vars]

omit [Field K] [Algebra k K] in
theorem eval_homogenizing_vars_complex (y : complex_vector_main_multivariable_approximation n) (l : Fin (n + 1)) :
    eval y (map (algebraMap k ℂ) (homogenizing_vars (k := k) l)) =
      (Fin.cons 1 y : Fin (n + 1) → ℂ) l := by
  refine Fin.cases ?_ (fun i => ?_) l <;> simp [homogenizing_vars]

omit [Field K] [Algebra k K] in
theorem linear_combination_eval_distributes_eval_linear_map_and_independence {m : ℕ} (c : Fin m → ℂ) (F : Fin m → Polynomial (MvPolynomial (Fin n) k))
    (p : complex_vector_main_multivariable_approximation n × ℂ) :
    ring_hom_from_pq (∑ a, Polynomial.C (MvPolynomial.C (c a)) * map_polynomial_to_complex (F a)) p =
      ∑ a, c a * point_map_additive p (F a) := by
  simp [ring_hom_from_pq, Polynomial.eval₂_finsetSum, complex_eval_eq_map_then_eval]

theorem main_inequality_with_linear_independent_coeffs {M : ℕ} {x : Fin (M + 1) → K} {C : Cone (M + 1) n} {u : cone_comparison_data C Z}
    (h_intro_var2 : linear_independence_from_norm_bound) (hL : solution_pair_condition x ξ t Δ u) {m : ℕ} (c : Fin m → ℂ)
    (hc : LinearIndependent k c)
    (F : Fin m → Polynomial (MvPolynomial (Fin n) k)) (E j : ℕ) (B : ℝ)
    (hb : ∀ p ∈ Z.cone_set,
      ‖∑ a, c a * point_map_additive p (F a)‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (u.evaluation_2 p) ^ E ≤ B * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j)
    (a : Fin m) : bounded_degree_polynomial_family k x ξ E j (eval_poly_at_point_lift_preservation_main_theorems ξ t (F a)) := by
  obtain ⟨morphism_evaluation_at_points, he, hX⟩ := hL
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
    have h_pow_bound_8 : point_map_additive p (X b) = u.evaluation_2 p b * D := by
      rw [complex_eval_eq_map_then_eval, ← h_x_prop b]
      simp only [cone_comparison_data.evaluation_2, implicit_function_data_main_multivariable_approximation.ratio_def, he, pow_one, D]
      exact (div_mul_cancel₀ _ hD).symm
    have hsum : ∑ a, c a * ring_hom_from_pq (map_polynomial_to_complex (F a * X b ^ E)) p =
        (∑ a, c a * point_map_additive p (F a)) * (u.evaluation_2 p b * D) ^ E := by
      simp only [← complex_eval_eq_map_then_eval, map_mul, map_pow, h_pow_bound_8, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have hG : (fun l => ring_hom_from_pq (map_polynomial_to_complex (Polynomial.C (Δ ^ E * homogenizing_vars l ^ j))) p) =
        fun l => D ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l ^ j := by
      funext l
      rw [← complex_eval_eq_map_then_eval, complex_eval_on_C_eq_eval_map, map_mul, map_pow, map_pow, ← morphism_evaluation_at_points.1, map_mul, map_pow,
        map_pow,
        eval_homogenizing_vars_complex]
    rw [hsum, hG]
    set σ := ∑ a, c a * point_map_additive p (F a)
    set Y := u.evaluation_2 p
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
    have uniform_height_bound_for_large_k := hb p hp
    have hpos : 0 < (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j := by
      have : 0 ≤ squared_norm_sum_main_multivariable_approximation p.1 := Finset.sum_nonneg fun _ _ => by positivity
      positivity
    have hB : 0 ≤ B := by
      by_contra hneg
      have : B * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hpos
      have : 0 ≤ ‖σ‖ ^ 2 * squared_norm_sum_main_multivariable_approximation Y ^ E := by
        have : 0 ≤ squared_norm_sum_main_multivariable_approximation Y := Finset.sum_nonneg fun _ _ => by positivity
        positivity
      linarith
    have h1 : ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E ≤ B * (((n : ℝ) + 1) ^ j *
        ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j) :=
      calc ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E ≤ ‖σ‖ ^ 2 * squared_norm_sum_main_multivariable_approximation Y ^ E :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h_kappa_prop E) (by positivity)
        _ ≤ B * (1 + squared_norm_sum_main_multivariable_approximation p.1) ^ j := uniform_height_bound_for_large_k
        _ ≤ _ := mul_le_mul_of_nonneg_left (one_plus_weight_bound p.1 j) hB
    calc ‖σ‖ ^ 2 * (‖Y b‖ ^ 2) ^ E * (‖D‖ ^ 2) ^ E
        ≤ B * (((n : ℝ) + 1) ^ j * ∑ l, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) l‖ ^ 2) ^ j) *
            (‖D‖ ^ 2) ^ E :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring

end bounded_height_framework.main_multivariable_approximation.schmidt_subspace_valuation

namespace bounded_height_framework.main_multivariable_approximation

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
  obtain ⟨s, hs, hsA⟩ := swap_zero_eval ξ t A (Set.finite_range _) hinj S hS h_deformation
  refine ⟨s, hs, fun a => ?_⟩
  obtain ⟨_, ⟨⟨i, a'⟩, rfl⟩, hsa⟩ := hsA a
  rw [hsa]
  obtain ⟨-, B, hB⟩ := hbound i
  refine main_inequality_with_linear_independent_coeffs h_intro_var2 hL c hc (F i) E j B (fun p hp => ?_) a'
  have := hB p hp
  rwa [h_finite_dim_field i, linear_combination_eval_distributes_eval_linear_map_and_independence] at this

end bounded_height_framework.main_multivariable_approximation
