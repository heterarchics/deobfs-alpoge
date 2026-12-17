module
public import Proofs.modular_invariant_axioms

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma homogeneous_mvpoly_eval_scaling_valuation_height_bounds_5 {φ : MvPolynomial (Fin 2) ℂ} {n : ℕ}
    (hφ : φ.IsHomogeneous n) (t : ℂ) (x : Fin 2 → ℂ) :
    MvPolynomial.eval (t • x) φ = t ^ n * MvPolynomial.eval x φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hn : n = d 0 + d 1 := by
    rw [hφ.degree_eq_sum_deg_support hd, ← Finsupp.degree_apply, Finsupp.degree_eq_sum,
      Fin.sum_univ_two]
  simp only [Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul, mul_pow, hn, pow_add]
  ring

private lemma polynomial_vanishing_low_order_coeffs (q : Polynomial ℂ) (C r : ℝ) (μ : ℕ) (hr : 0 < r)
    (h : ∀ t : ℂ, ‖t‖ ≤ r → ‖q.eval t‖ ≤ C * ‖t‖ ^ μ) : ∀ n < μ, q.coeff n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  obtain ⟨q₁, rfl⟩ : Polynomial.X ^ n ∣ q :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => ih d hd (hd.trans hn)
  simp only [Polynomial.coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self]
  rw [Polynomial.coeff_zero_eq_eval_zero]
  have hlim : Filter.Tendsto (fun t : ℝ => ‖q₁.eval (t : ℂ)‖) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ‖q₁.eval 0‖) := by
    have hc : Continuous fun t : ℝ => ‖q₁.eval (t : ℂ)‖ :=
      (q₁.continuous.comp Complex.continuous_ofReal).norm
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h_conv_2 : Filter.Tendsto (fun t : ℝ => |C| * t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have : Filter.Tendsto (fun t : ℝ => |C| * t) (nhds 0) (nhds (|C| * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ‖q₁.eval (t : ℂ)‖ ≤ |C| * t := by
    have hmem : Set.Ioo (0 : ℝ) (min r 1) ∈ nhdsWithin 0 (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (lt_min hr one_pos)
    filter_upwards [hmem] with t ht
    have height_of_finite_family_nonneg : 0 < t := ht.1
    have pred_trace : t ≤ r := ht.2.le.trans (min_le_left _ _)
    have height_eq_one_when_in_ring : t ≤ 1 := ht.2.le.trans (min_le_right _ _)
    have hnorm : ‖(t : ℂ)‖ = t := by simp [abs_of_pos height_of_finite_family_nonneg]
    have hb := h t (by rw [hnorm]; exact pred_trace)
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_pow, hnorm]
      at hb
    have hμ : t ^ μ ≤ t ^ n * t := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one height_of_finite_family_nonneg.le height_eq_one_when_in_ring hn
    have alternative_bound_from_bundle_holds : 0 < t ^ n := pow_pos height_of_finite_family_nonneg n
    have hC : C * t ^ μ ≤ |C| * (t ^ n * t) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg height_of_finite_family_nonneg.le μ)).trans
        (mul_le_mul_of_nonneg_left hμ (abs_nonneg C))
    nlinarith [norm_nonneg (q₁.eval (t : ℂ))]
  have hle : ‖q₁.eval 0‖ ≤ 0 := le_of_tendsto_of_tendsto hlim h_conv_2 homogeneous_form_eval_diophantine_approximation_main_2
  exact norm_le_zero_iff.1 hle

private lemma mvpoly_vanishing_low_degree_coeffs (G : MvPolynomial (Fin 2) ℂ) (C r : ℝ) (μ : ℕ)
    (hr : 0 < r) (h : ∀ x : Fin 2 → ℂ, ‖x‖ ≤ r → ‖MvPolynomial.eval x G‖ ≤ C * ‖x‖ ^ μ)
    (s : Fin 2 →₀ ℕ) (hs : s.degree < μ) : G.coeff s = 0 := by
  have hcomp : MvPolynomial.homogeneousComponent s.degree G = 0 := by
    set n := s.degree with hn
    by_cases hN : G.totalDegree < n
    · exact MvPolynomial.homogeneousComponent_eq_zero _ _ hN
    refine (MvPolynomial.homogeneousComponent_isHomogeneous n G).eq_zero_of_forall_eval_eq_zero
      fun x => ?_
    set q : Polynomial ℂ := ∑ k ∈ Finset.range (G.totalDegree + 1),
      Polynomial.monomial k (MvPolynomial.eval x (MvPolynomial.homogeneousComponent k G)) with hq
    have h_eval_zero_5 : ∀ t : ℂ, q.eval t = MvPolynomial.eval (t • x) G := by
      intro t
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent G]
      rw [hq, Polynomial.eval_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.eval_monomial,
        homogeneous_mvpoly_eval_scaling_valuation_height_bounds_5 (MvPolynomial.homogeneousComponent_isHomogeneous k G), mul_comm]
    have coeff_characterization : q.coeff n = MvPolynomial.eval x (MvPolynomial.homogeneousComponent n G) := by
      rw [hq, Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
      · simp
      · intro k _ hk
        simp [Polynomial.coeff_monomial, hk]
      · intro hn'
        exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (not_lt.1 hN))) hn'
    rw [← coeff_characterization]
    have hx1 : 0 < ‖x‖ + 1 := by positivity
    refine polynomial_vanishing_low_order_coeffs q (|C| * (‖x‖ + 1) ^ μ) (r / (‖x‖ + 1)) μ
      (div_pos hr hx1) (fun t ht => ?_) n hs
    rw [h_eval_zero_5]
    have htx : ‖t • x‖ ≤ ‖t‖ * (‖x‖ + 1) := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg t)
    have pred_trace : ‖t • x‖ ≤ r := by
      refine htx.trans ?_
      rwa [le_div_iff₀ hx1] at ht
    refine (h _ pred_trace).trans ?_
    have house_pow_le_pow_house : ‖t • x‖ ^ μ ≤ (‖t‖ * (‖x‖ + 1)) ^ μ :=
      pow_le_pow_left₀ (norm_nonneg _) htx μ
    calc C * ‖t • x‖ ^ μ ≤ |C| * ‖t • x‖ ^ μ :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (‖t‖ * (‖x‖ + 1)) ^ μ := mul_le_mul_of_nonneg_left house_pow_le_pow_house (abs_nonneg C)
      _ = |C| * (‖x‖ + 1) ^ μ * ‖t‖ ^ μ := by rw [mul_pow]; ring
  have := congrArg (fun p : MvPolynomial (Fin 2) ℂ => p.coeff s) hcomp
  simpa [MvPolynomial.coeff_homogeneousComponent] using this

private lemma j_invariant_local_inverse (hO : j_invariant_ramification_order_valuation_height_bounds_5_2) (τ : ℍ) (h0 : modular_j_invariant_ratio τ ≠ 0)
    (h1 : modular_j_invariant_ratio τ ≠ 1728) : ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧
      ∀ w : ℂ, ‖w‖ < r → ∃ z : ℍ, modular_j_invariant_ratio z = modular_j_invariant_ratio τ + w ∧ dist z τ ≤ K * ‖w‖ := by
  set F : ℂ → ℂ := fun z => modular_j_invariant_ratio (ofComplex z) with hF
  have add_order_eq_n : analyticOrderAt (fun z => F z - modular_j_invariant_ratio τ) (τ : ℂ) = (1 : ℕ) := by
    have := hO τ
    simpa [h0, h1] using this
  have han : AnalyticAt ℂ (fun z => F z - modular_j_invariant_ratio τ) τ := by
    by_contra hna
    rw [analyticOrderAt_of_not_analyticAt hna] at add_order_eq_n
    simp at add_order_eq_n
  obtain ⟨g, hg, hg0, hfg⟩ := han.analyticOrderAt_eq_natCast.1 add_order_eq_n
  have h_analytic_nearby : AnalyticAt ℂ F τ := by
    simpa using han.fun_add (analyticAt_const (v := modular_j_invariant_ratio τ))
  have hderiv : HasDerivAt (fun z => F z - modular_j_invariant_ratio τ) (g τ) τ := by
    have h2 : HasDerivAt (fun z => ((z : ℂ) - τ) ^ 1 • g z) (g τ) τ := by
      have := ((hasDerivAt_id (τ : ℂ)).sub_const (τ : ℂ)).fun_mul hg.differentiableAt.hasDerivAt
      simpa using this
    exact h2.congr_of_eventuallyEq hfg
  have h_exists_f : deriv F τ ≠ 0 := by
    have : HasDerivAt F (g τ) τ := by simpa using hderiv.add_const (modular_j_invariant_ratio τ)
    rw [this.deriv]
    exact hg0
  set φ := h_analytic_nearby.hasStrictDerivAt.localInverse _ _ _ h_exists_f with phi_def
  have hφ : HasStrictDerivAt φ (deriv F τ)⁻¹ (F τ) := HasStrictDerivAt.to_localInverse ..
  have h_phi_eq_tau_pow : φ (F τ) = τ := HasStrictFDerivAt.localInverse_apply_image ..
  have hright : ∀ᶠ y in nhds (F τ), F (φ y) = y := HasStrictDerivAt.eventually_right_inverse ..
  have pow_ne_zero_2 : F τ = modular_j_invariant_ratio τ := by simp [hF, ofComplex_apply]
  obtain ⟨c, hc⟩ := hφ.hasDerivAt.isBigO_sub.bound
  have hasFDeriv_im_of_hasDerivAt : ∀ᶠ y in nhds (F τ), τ.im / 2 < (φ y).im := by
    have ht : Filter.Tendsto (fun y => (φ y).im) (nhds (F τ)) (nhds τ.im) := by
      have := (Complex.continuous_im.tendsto _).comp hφ.hasDerivAt.continuousAt.tendsto
      rw [h_phi_eq_tau_pow] at this
      exact this
    exact ht.eventually (lt_mem_nhds (by linarith [τ.im_pos]))
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ y in nhds (modular_j_invariant_ratio τ), ∃ z : ℍ, modular_j_invariant_ratio z = y ∧
      dist z τ ≤ 2 * |c| / τ.im * ‖y - modular_j_invariant_ratio τ‖ := by
    rw [← pow_ne_zero_2]
    filter_upwards [hright, hc, hasFDeriv_im_of_hasDerivAt] with y hy h_smul_eq integral_in_alg_closure
    have hpos : 0 < (φ y).im := lt_trans (by linarith [τ.im_pos]) integral_in_alg_closure
    refine ⟨ofComplex (φ y), ?_, ?_⟩
    · exact hy
    · have hcoe : ((ofComplex (φ y) : ℍ) : ℂ) = φ y := by
        rw [ofComplex_apply_of_im_pos hpos]
      have im_of_complex : (ofComplex (φ y)).im = (φ y).im := by
        rw [UpperHalfPlane.im, hcoe]
      refine (dist_le_dist_coe_div_sqrt _ _).trans ?_
      rw [hcoe, im_of_complex]
      have hτ := τ.im_pos
      have hsq : τ.im / 2 ≤ √((φ y).im * τ.im) := by
        apply Real.le_sqrt_of_sq_le
        nlinarith
      have hd : dist (φ y) (τ : ℂ) ≤ |c| * ‖y - F τ‖ := by
        rw [dist_eq_norm]
        rw [h_phi_eq_tau_pow] at h_smul_eq
        exact h_smul_eq.trans (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _))
      calc dist (φ y) (τ : ℂ) / √((φ y).im * τ.im) ≤ dist (φ y) (τ : ℂ) / (τ.im / 2) :=
            div_le_div_of_nonneg_left dist_nonneg (by positivity) hsq
        _ ≤ |c| * ‖y - F τ‖ / (τ.im / 2) := by gcongr
        _ = 2 * |c| / τ.im * ‖y - F τ‖ := by field_simp
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 homogeneous_form_eval_diophantine_approximation_main_2
  refine ⟨r, 2 * |c| / τ.im, hr, by have := τ.im_pos; positivity, fun w hw => ?_⟩
  obtain ⟨z, hz, h_extra_36⟩ := hball (y := modular_j_invariant_ratio τ + w) (by rwa [dist_eq_norm, add_sub_cancel_left])
  exact ⟨z, hz, by rwa [add_sub_cancel_left] at h_extra_36⟩

theorem aeval_shift_vanishing_coeffs (hT : axiom_bundle_for_modular_invariant_program) (P : MvPolynomial (Fin 2) ℂ) (τ₀ : Fin 2 → ℍ)
    (h_tau0_nonneg : ∀ i, modular_j_invariant_ratio (τ₀ i) ≠ 0 ∧ modular_j_invariant_ratio (τ₀ i) ≠ 1728) (μ : ℕ)
    (hP : ∃ C δ : ℝ, 0 < δ ∧ ∀ (z₁ z₂ : ℍ) (ε : ℝ), ε < δ → dist z₁ (τ₀ 0) ≤ ε →
      dist z₂ (τ₀ 1) ≤ ε → ‖MvPolynomial.eval ![modular_j_invariant_ratio z₁, modular_j_invariant_ratio z₂] P‖ ≤ C * ε ^ μ)
    (s : Fin 2 →₀ ℕ) (hs : s 0 + s 1 < μ) :
    (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (modular_j_invariant_ratio (τ₀ i))) P).coeff s = 0 := by
  obtain ⟨C, δ, hδ, hPb⟩ := hP
  choose r K hr hK hpre using fun i => j_invariant_local_inverse hT.index_indicator (τ₀ i) (h_tau0_nonneg i).1 (h_tau0_nonneg i).2
  set G := MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (modular_j_invariant_ratio (τ₀ i))) P with h_zero
  have hG : ∀ x : Fin 2 → ℂ,
      MvPolynomial.eval x G = MvPolynomial.eval (fun i => modular_j_invariant_ratio (τ₀ i) + x i) P := by
    intro x
    change MvPolynomial.aeval x G = MvPolynomial.aeval (fun i => modular_j_invariant_ratio (τ₀ i) + x i) P
    rw [h_zero, MvPolynomial.aeval_eq_bind₁, MvPolynomial.aeval_bind₁]
    congr 2
    funext i
    simp [add_comm]
  set K' := K 0 + K 1 with hK'
  have k_prime_nonneg : 0 ≤ K' := add_nonneg (hK 0) (hK 1)
  have mem_range_fn : ∀ i, K i ≤ K' := by
    intro i
    fin_cases i
    · exact le_add_of_nonneg_right (hK 1)
    · exact le_add_of_nonneg_left (hK 0)
  set ρ := min (min (r 0) (r 1) / 2) (δ / (2 * (K' + 1))) with hρ
  have h_delta_bound_3 : 0 < ρ := lt_min (by have := hr 0; have := hr 1; positivity) (by positivity)
  have hb : ∀ x : Fin 2 → ℂ, ‖x‖ ≤ ρ → ‖MvPolynomial.eval x G‖ ≤ C * K' ^ μ * ‖x‖ ^ μ := by
    intro x hx
    have hxi : ∀ i, ‖x i‖ < r i := by
      intro i
      have exists_orthogonal_nilpotent_element : min (r 0) (r 1) ≤ r i := by
        fin_cases i
        · exact min_le_left _ _
        · exact min_le_right _ _
      have hri := hr i
      have : ρ ≤ min (r 0) (r 1) / 2 := min_le_left _ _
      have : 0 < min (r 0) (r 1) := lt_min (hr 0) (hr 1)
      calc ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
        _ < r i := by linarith
    choose z hz h_extra_36 using fun i => hpre i (x i) (hxi i)
    have hdist : ∀ i, dist (z i) (τ₀ i) ≤ K' * ‖x‖ := fun i =>
      (h_extra_36 i).trans (mul_le_mul (mem_range_fn i) (norm_le_pi_norm x i) (norm_nonneg _) k_prime_nonneg)
    have hε : K' * ‖x‖ < δ := by
      have h1 : ρ ≤ δ / (2 * (K' + 1)) := min_le_right _ _
      have h2 : K' * ‖x‖ ≤ (K' + 1) * ρ :=
        mul_le_mul (by linarith) hx (norm_nonneg _) (by linarith)
      have h3 : (K' + 1) * ρ ≤ (K' + 1) * (δ / (2 * (K' + 1))) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h4 : (K' + 1) * (δ / (2 * (K' + 1))) = δ / 2 := by field_simp
      linarith
    have hbound := hPb (z 0) (z 1) (K' * ‖x‖) hε (hdist 0) (hdist 1)
    have heq : ![modular_j_invariant_ratio (z 0), modular_j_invariant_ratio (z 1)] = fun i => modular_j_invariant_ratio (τ₀ i) + x i := by
      funext i
      fin_cases i <;> simp [hz]
    rw [hG, ← heq]
    calc _ ≤ C * (K' * ‖x‖) ^ μ := hbound
      _ = C * K' ^ μ * ‖x‖ ^ μ := by rw [mul_pow, mul_assoc]
  exact mvpoly_vanishing_low_degree_coeffs G (C * K' ^ μ) ρ μ h_delta_bound_3 hb s
    (by rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two])

end valuation_height_bounds_4
