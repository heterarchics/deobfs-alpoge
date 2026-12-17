module
public import Proofs.vanishing_lift_ideals

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation Fintype
open scoped Nat

variable {g M : ℕ}

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (hab : a ≤ b) (hp : main_estimates_and_descent a p) :
    main_estimates_and_descent b p :=
  ⟨hp.1.trans hab, hp.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem weighted_homogeneous_component_preserves_degree_bound {σ : Type} (w : σ → ℕ) {b : ℕ} {p : MvPolynomial σ ℤ}
    (hp : main_estimates_and_descent b p) (d : ℕ) : main_estimates_and_descent b (weightedHomogeneousComponent w d p) := by
  have hsub : (weightedHomogeneousComponent w d p).support ⊆ p.support := by
    intro a ha
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at ha
    rw [mem_support_iff]
    split_ifs at ha
    · exact ha
    · exact absurd rfl ha
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hp.1, le_trans ?_ hp.2⟩
  calc ∑ a ∈ (weightedHomogeneousComponent w d p).support, ((weightedHomogeneousComponent w d p).coeff a).natAbs
      = ∑ a ∈ (weightedHomogeneousComponent w d p).support, (p.coeff a).natAbs := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [mem_support_iff, coeff_weightedHomogeneousComponent] at ha
        rw [coeff_weightedHomogeneousComponent]
        split_ifs at ha ⊢ <;> simp_all
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

private theorem weighted_homogeneous_component_in_span {σ ι : Type} (w : σ → ℕ) (e : ι → MvPolynomial σ ℤ)
    (he : ∀ i, ∃ n, (e i).IsWeightedHomogeneous w n) {F : MvPolynomial σ ℤ}
    (hF : F ∈ Ideal.span (Set.range e)) (n : ℕ) :
    weightedHomogeneousComponent w n F ∈ Ideal.span (Set.range e) := by
  let _ := weightedGradedAlgebra ℤ w
  have hI : (Ideal.span (Set.range e)).IsHomogeneous (weightedHomogeneousSubmodule ℤ w) := by
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨m, hm⟩ := he i
    exact ⟨m, hm⟩
  have key : (DirectSum.decompose (weightedHomogeneousSubmodule ℤ w) F n : MvPolynomial σ ℤ) =
      weightedHomogeneousComponent w n F := decompose'_apply ℤ w F n
  rw [← key]
  exact hI.mem_iff.1 hF n

private theorem weighted_component_mul_homogeneous {σ : Type} (w : σ → ℕ) (p : MvPolynomial σ ℤ)
    {q : MvPolynomial σ ℤ} {e : ℕ} (hq : q.IsWeightedHomogeneous w e) (n : ℕ) :
    weightedHomogeneousComponent w (n + e) (p * q) = weightedHomogeneousComponent w n p * q := by
  let _ := weightedGradedAlgebra ℤ w
  have key : ∀ (u : MvPolynomial σ ℤ) (m : ℕ),
      (DirectSum.decompose (weightedHomogeneousSubmodule ℤ w) u m : MvPolynomial σ ℤ) =
        weightedHomogeneousComponent w m u := fun u m => decompose'_apply ℤ w u m
  have h := DirectSum.coe_decompose_mul_add_of_right_mem (weightedHomogeneousSubmodule ℤ w) (a := p) (i := n)
    (show q ∈ weightedHomogeneousSubmodule ℤ w e from hq)
  rwa [key, key] at h

theorem hilbert_nullstellensatz_style_nonvanishing {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : group_hypotheses_conjunction G) {P : structure_weighted_generators g M}
    {s B : ℕ} (hP : problem_structure P s) (hsB : s ≤ B) (cone_satisfaction_2 : valid_params_simultaneous_vanishing_lift g M)
    (f : Fin B → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (hf : ∀ j, f j ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ∧ main_estimates_and_descent B (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.action_2 e)
    (h_t_mem_invariant : ∀ F ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms, ∃ a : ℕ, B ! ^ a • F ∈ Ideal.span (Set.range f))
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (hW : ∀ f, aeval P.eval_map_cyclotomic_quotient_ring_construction (W f) = c * algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (frame_polynomial_gaussian_theta_transformations M f))
    (h_bound_91 : ∀ f, main_estimates_and_descent B (W f)) (D : (Fin g → derivation_rank_kernel_structure g M) → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (hD : ∀ E, aeval P.eval_map_cyclotomic_quotient_ring_construction (D E) = c * algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (frame_determinant_element M E))
    (h_param_power_bound : ∀ E, main_estimates_and_descent B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.witt_polynomial_data_index_type ℤ)
    (hch : ∀ k, ∃ n : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ, (∀ σ, n σ ≠ 0 → parity_preserving_map σ) ∧
      aeval P.eval_map_cyclotomic_quotient_ring_construction (ch k) = algebraMap (mv_polynomial_over_mv g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n))
    (h_linear_le_tower : ∀ k, main_estimates_and_descent B (ch k))
    (h_scaled_weight : ∀ f, (W f).IsWeightedHomogeneous P.action_2 (dimension_formula_g g))
    (h_derivative_extension : ∀ E, (D E).IsWeightedHomogeneous P.action_2 (g + 2))
    (obtain_cover_2 : ∀ k, (ch k).IsWeightedHomogeneous P.action_2 (4 ^ g))
    (x : P.witt_polynomial_data_index_type → ℂ) (hx : ∀ F ∈ P.homogeneous_vanishing_ideal_matrix_quadratic_forms, aeval x F = 0) {k : Fin r} {fr : Frame g M}
    {E : Fin g → derivation_rank_kernel_structure g M} (kernel_nonzero : aeval x (ch k * D E * W fr) ≠ 0) :
    ∃ (k' : Fin r) (fr' : Frame g M) (E' : Fin g → derivation_rank_kernel_structure g M) (if_then_pick : complement_of_frame_image P fr' → Fin B)
      (h : MvPolynomial P.witt_polynomial_data_index_type ℤ), W fr' ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ∧ D E' ∉ P.homogeneous_vanishing_ideal_matrix_quadratic_forms ∧ aeval x (ch k' * D E' * W fr') ≠ 0 ∧
      main_estimates_and_descent (G^[2] B) h ∧ (∃ e, h.IsWeightedHomogeneous P.action_2 e) ∧
      (∀ F ∈ Ideal.span (Set.range f), h * F ∈ Ideal.span (Set.range (f ∘ if_then_pick))) ∧
      aeval x (h * (Matrix.of fun i j : complement_of_frame_image P fr' => pderiv (j : P.witt_polynomial_data_index_type) (f (if_then_pick i))).det) ≠ 0 := by
  obtain ⟨-, -, -, hfin, pred_trace, -, -, delta_bound_hypothesis, -⟩ := cone_satisfaction_2
  obtain ⟨a, m, adjoin_subalgebra, eqn, Δ, ha, h_separation_5, -, homomorphism_prop, h_deformation, hdvd, not_lt_hyp, -⟩ :=
    P.proper_morphism_finite_affine_cover hfin pred_trace delta_bound_hypothesis hc W h_scaled_weight hW D h_derivative_extension hD ch obtain_cover_2 hch
  obtain ⟨α, hα⟩ : ∃ α, aeval x (Δ α) ≠ 0 := by
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    have hle : P.homogeneous_vanishing_ideal_matrix_quadratic_forms ⊔ Ideal.span (Set.range Δ) ≤ RingHom.ker (aeval x : MvPolynomial P.witt_polynomial_data_index_type ℤ →ₐ[ℤ] ℂ) := by
      refine sup_le (fun F hF => RingHom.mem_ker.2 (hx F hF)) ?_
      rw [Ideal.span_le]
      rintro _ ⟨β, rfl⟩
      exact RingHom.mem_ker.2 (cubic_diophantine_bound_for_helper_fn β)
    have hmem := Ideal.radical_mono hle (not_lt_hyp k fr E)
    rw [(RingHom.ker_isPrime _).radical] at hmem
    have h0 := RingHom.mem_ker.1 hmem
    rw [map_mul, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact ha (by simpa using h0)
    · exact kernel_nonzero h0
  change ∀ α, (Matrix.of fun i j : complement_of_frame_image P (adjoin_subalgebra α).2.1 =>
    pderiv (j : P.witt_polynomial_data_index_type) (eqn α i)).det ∣ Δ α at homomorphism_prop
  obtain ⟨h_dvd_factor_2, adjoin_decomp_result, h_dvd_factor⟩ := hdvd α
  have H_product_rule : aeval x (ch (adjoin_subalgebra α).1 * D (adjoin_subalgebra α).2.2 * W (adjoin_subalgebra α).2.1) ≠ 0 := by
    intro h0
    apply hα
    have := map_dvd (aeval x) h_dvd_factor
    rw [map_mul, h0, mul_zero, zero_dvd_iff] at this
    exact this
  have h_scalar_det_zero : aeval x (Matrix.of fun i j : complement_of_frame_image P (adjoin_subalgebra α).2.1 =>
      pderiv (j : P.witt_polynomial_data_index_type) (eqn α i)).det ≠ 0 := by
    intro h0
    apply hα
    have := map_dvd (aeval x) (homomorphism_prop α)
    rw [h0, zero_dvd_iff] at this
    exact this
  choose independent_2 hai using fun i : complement_of_frame_image P (adjoin_subalgebra α).2.1 => h_t_mem_invariant (eqn α i) (h_separation_5 α i)
  set A := ∑ i, independent_2 i with ha_def_2
  set K : MvPolynomial P.witt_polynomial_data_index_type ℤ := ((B ! ^ A : ℕ) : MvPolynomial P.witt_polynomial_data_index_type ℤ) with h_k_def_2
  have hKx : aeval x K ≠ 0 := by
    simp only [K, map_natCast]
    exact_mod_cast (pow_pos (Nat.factorial_pos B) A).ne'
  let e : complement_of_frame_image P (adjoin_subalgebra α).2.1 → MvPolynomial P.witt_polynomial_data_index_type ℤ := fun i => K * eqn α i
  have he : ∀ i, e i ∈ Ideal.span (Set.range f) := by
    intro i
    have hsplit : B ! ^ A = B ! ^ (A - independent_2 i) * B ! ^ independent_2 i := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))]
    have : (B ! ^ A) • eqn α i ∈ Ideal.span (Set.range f) := by
      rw [hsplit, mul_smul]
      exact nsmul_mem (hai i) _
    simpa only [e, K, nsmul_eq_mul] using this
  have hfI : Ideal.span (Set.range f) ≤ P.homogeneous_vanishing_ideal_matrix_quadratic_forms := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact (hf j).1
  have h_span_subset : ∀ F ∈ Ideal.span (Set.range f), K * Δ α * F ∈ Ideal.span (Set.range e) := by
    intro F hF
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (h_deformation α F (hfI hF))
    refine Ideal.mem_span_range_iff_exists_fun.2 ⟨c, ?_⟩
    rw [mul_assoc, ← hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [e]
    ring
  have hpd : ∀ (j : P.witt_polynomial_data_index_type) (p : MvPolynomial P.witt_polynomial_data_index_type ℤ), pderiv j (K * p) = K * pderiv j p := by
    intro j p
    simp [K, Derivation.leibniz]
  have det_ne_zero_6 : (Matrix.of fun i j : complement_of_frame_image P (adjoin_subalgebra α).2.1 => pderiv (j : P.witt_polynomial_data_index_type) (e i)).det =
      K ^ card (complement_of_frame_image P (adjoin_subalgebra α).2.1) *
        (Matrix.of fun i j : complement_of_frame_image P (adjoin_subalgebra α).2.1 => pderiv (j : P.witt_polynomial_data_index_type) (eqn α i)).det := by
    have : (Matrix.of fun i j : complement_of_frame_image P (adjoin_subalgebra α).2.1 => pderiv (j : P.witt_polynomial_data_index_type) (e i)) =
        Matrix.of fun i j => (fun _ => K) i *
          (Matrix.of fun i j : complement_of_frame_image P (adjoin_subalgebra α).2.1 => pderiv (j : P.witt_polynomial_data_index_type) (eqn α i)) i j := by
      ext i j
      simp only [Matrix.of_apply, e, hpd]
    rw [this, Matrix.det_mul_column, Finset.prod_const, Finset.card_univ]
  have eventually_near_zero : jacobian_nonvanishing_condition_bounded_integral_presentation (Ideal.span (Set.range f)) (complement_of_frame_image P (adjoin_subalgebra α).2.1) e (K * Δ α) x := by
    refine ⟨he, h_span_subset, ?_⟩
    rw [det_ne_zero_6, map_mul, map_mul, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero hKx hα) (mul_ne_zero (pow_ne_zero _ hKx) h_scalar_det_zero)
  have h_bound_property : card P.witt_polynomial_data_index_type ≤ B := by
    obtain ⟨τ, _, y, hy, weighted_monomial_function⟩ := hP.sized
    have := weighted_monomial_function.2.1
    rw [Fintype.card_sum] at this
    omega
  have hgB : card P.witt_polynomial_data_index_type + B ≤ G B := by
    have h1 : (B + 2) ^ 2 ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 B
    nlinarith
  obtain ⟨if_then_pick, h, h_bounded_poly_2, -, matrix_single_bound, h_last_component_20⟩ := hT.2.1.2.2.2.2.2.2.2.2 (card P.witt_polynomial_data_index_type + B) P.witt_polynomial_data_index_type (Fin B) f
    (complement_of_frame_image P (adjoin_subalgebra α).2.1) x (by simp) (fun j => poly_degree_monotone_algebraic_independence_bounding (by omega) (hf j).2.1)
    (fun j => hx _ (hf j).1) ⟨e, K * Δ α, eventually_near_zero⟩
  have card_bound_8 : main_estimates_and_descent (G^[2] B) h := poly_degree_monotone_algebraic_independence_bounding (hG.1 hgB) h_bounded_poly_2
  rw [map_mul] at h_last_component_20
  have hhx : aeval x h ≠ 0 := left_ne_zero_of_mul h_last_component_20
  have hdx := right_ne_zero_of_mul h_last_component_20
  obtain ⟨d, hd⟩ : ∃ d, aeval x (weightedHomogeneousComponent P.action_2 d h) ≠ 0 := by
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    apply hhx
    rw [← sum_weightedHomogeneousComponent P.action_2 h, finsum_eq_sum _ (weightedHomogeneousComponent_finsupp h),
      map_sum]
    exact Finset.sum_eq_zero fun d _ => cubic_diophantine_bound_for_helper_fn d
  have hfh : ∀ i, ∃ n, ((f ∘ if_then_pick) i).IsWeightedHomogeneous P.action_2 n := fun i => (hf (if_then_pick i)).2.2
  refine ⟨(adjoin_subalgebra α).1, (adjoin_subalgebra α).2.1, (adjoin_subalgebra α).2.2, if_then_pick, weightedHomogeneousComponent P.action_2 d h, h_dvd_factor_2, adjoin_decomp_result,
    H_product_rule, weighted_homogeneous_component_preserves_degree_bound _ card_bound_8 d,
    ⟨d, weightedHomogeneousComponent_isWeightedHomogeneous d h⟩, ?_, ?_⟩
  · intro F hF
    have hsum := sum_weightedHomogeneousComponent P.action_2 F
    rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp F)] at hsum
    rw [← hsum, Finset.mul_sum]
    refine Ideal.sum_mem _ fun n _ => ?_
    have hFn := weighted_homogeneous_component_in_span P.action_2 f (fun j => (hf j).2.2) hF n
    have hmem := weighted_homogeneous_component_in_span P.action_2 (f ∘ if_then_pick) hfh (matrix_single_bound _ hFn) (d + n)
    rwa [weighted_component_mul_homogeneous P.action_2 h
      (weightedHomogeneousComponent_isWeightedHomogeneous n F) d] at hmem
  · rw [map_mul]
    exact mul_ne_zero hd hdx

end bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift
