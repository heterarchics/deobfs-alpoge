import Proofs.local_divisibility_contour_integral

namespace group_action_lifting.T

open Filter Topology Metric Complex Polynomial

noncomputable def contour_integral_moment_map (φ : ℂ → ℂ) (r : ℝ) : ℂ[X] →ₗ[ℂ] ℂ :=
  lsum fun k => LinearMap.id.smulRight (∮ ζ in C(0, r), ζ ^ k * φ ζ)

def annihilated_by_all_contour_integrals (φ : ℂ → ℂ) (r : ℝ) (S : ℂ[X]) : Prop := ∀ T, contour_integral_moment_map φ r (S * T) = 0

variable {φ P B : ℂ → ℂ} {r : ℝ} {S : ℂ[X]} {w : ℂ}

theorem contour_integral_moment_map_eval_formula (hr : 0 < r) (h : ContinuousOn φ (sphere 0 r)) (S : ℂ[X]) :
    contour_integral_moment_map φ r S = ∮ ζ in C(0, r), S.eval ζ * φ ζ := by
  induction S using Polynomial.induction_on' with
  | add S T a b =>
    simp only [map_add, a, b, eval_add, add_mul]
    exact (circleIntegral.integral_add
      ((S.continuous.continuousOn.mul h).circleIntegrable hr.le)
      ((T.continuous.continuousOn.mul h).circleIntegrable hr.le)).symm
  | monomial k a => simp [contour_integral_moment_map, mul_assoc, circleIntegral.integral_const_mul]

theorem contour_integral_factor_through_annihilated (h : ContinuousOn φ (sphere 0 r)) (hS : annihilated_by_all_contour_integrals φ r S) (hw : w ∈ ball 0 r) (T : ℂ[X]) :
    ∮ ζ in C(0, r), (ζ - w)⁻¹ * (T.eval ζ * (S.eval ζ * φ ζ)) =
      T.eval w * ∮ ζ in C(0, r), (ζ - w)⁻¹ * (S.eval ζ * φ ζ) := by
  have hr := pos_of_mem_ball hw
  have ne : ∀ ζ ∈ sphere (0 : ℂ) r, ζ - w ≠ 0 := fun ζ k => sub_ne_zero.2 fun e =>
    (mem_ball.1 hw).ne (e ▸ k)
  obtain ⟨T', e⟩ := X_sub_C_dvd_sub_C_eval (a := w) (p := T)
  have a := circleIntegral.integral_add (f := fun ζ => (S * T').eval ζ * φ ζ)
    (g := fun ζ => T.eval w * ((ζ - w)⁻¹ * (S.eval ζ * φ ζ)))
    ((((S * T').continuous.continuousOn).mul h).circleIntegrable hr.le)
      ((continuousOn_const.mul ((ContinuousOn.inv₀ (by fun_prop) ne).mul
        (S.continuous.continuousOn.mul h))).circleIntegrable hr.le)
  rw [← contour_integral_moment_map_eval_formula hr h, hS, zero_add, circleIntegral.integral_const_mul] at a
  rw [← a]
  refine circleIntegral.integral_congr hr.le fun ζ k => ?_
  have := congrArg (eval ζ) e
  simp only [eval_sub, eval_mul, eval_C, eval_X] at this ⊢
  rw [eq_add_of_sub_eq this]
  field_simp [ne ζ k]

theorem analytic_factorization_on_compact_theta_function_analytic_lattice {K : Set ℂ} (hK : IsCompact K) (hK' : IsConnected K) (hB : AnalyticOnNhd ℂ B K)
    (hw : w ∈ K) (h : B w ≠ 0) : ∃ (Q : ℂ[X]) (u : ℂ → ℂ), Q ≠ 0 ∧ (∀ z, Q.eval z = 0 → z ∈ K) ∧
      AnalyticOnNhd ℂ u K ∧ ∀ z ∈ K, u z ≠ 0 ∧ B z = Q.eval z * u z := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset ℂ, ∀ z ∈ K, B z = 0 → z ∈ s :=
    ⟨(hK.finite_sdiff_of_mem_codiscreteWithin (hB.preimage_zero_mem_codiscreteWithin h hw hK')
      ).toFinset, fun z a b => by simp [a, b]⟩
  induction s using Finset.induction_on generalizing B with
  | empty => exact ⟨1, B, one_ne_zero, by simp, hB, fun z a => ⟨fun b => by simpa using hs z a b,
      by simp⟩⟩
  | insert a s _ ih =>
    by_cases c : a ∈ K ∧ B a = 0
    swap
    · exact ih hB h fun z k k' => (Finset.mem_insert.1 (hs z k k')).resolve_left
        fun e => c (e ▸ ⟨k, k'⟩)
    obtain ⟨n, g, g1, g2, eta2_over_eta3_cubed⟩ := (hB a c.1).exists_eventuallyEq_pow_smul_nonzero_iff.2
      fun e => h (hB.eqOn_zero_of_preconnected_of_eventuallyEq_zero hK'.2 c.1 e hw)
    have e : ∀ z, B z = (z - a) ^ n * Function.update (fun z => B z / (z - a) ^ n) a (g a) z :=
      fun z => by
        rcases eq_or_ne z a with rfl | k
        · simpa using eta2_over_eta3_cubed.self_of_nhds
        · rw [Function.update_of_ne k, mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.2 k))]
    obtain ⟨Q, u, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, existence_of_z_v_t_pi⟩ := ih (B := Function.update (fun z => B z / (z - a) ^ n) a (g a))
      (fun z k => by
        rcases eq_or_ne z a with rfl | k'
        · refine g1.congr (eta2_over_eta3_cubed.mono fun y hy => ?_)
          rcases eq_or_ne y z with rfl | k'
          · simp
          · rw [Function.update_of_ne k', hy, smul_eq_mul,
              mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.2 k'))]
        · exact ((hB z k).fun_div (g := fun z => (z - a) ^ n) (by fun_prop) (pow_ne_zero n (sub_ne_zero.2 k'))).congr
            ((eventually_ne_nhds k').mono fun y hy => by rw [Function.update_of_ne hy]))
      (right_ne_zero_of_mul (e w ▸ h)) fun z k k' =>
        (Finset.mem_insert.1 (hs z k (by rw [e, k', mul_zero]))).resolve_left
          fun t => g2 (by simpa [t] using k')
    refine ⟨(X - C a) ^ n * Q, u, mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) field_extension_valuation_closure, fun z k => ?_,
      ev_negation_identity, fun z k => ⟨(existence_of_z_v_t_pi z k).1, by simp [e z, (existence_of_z_v_t_pi z k).2, mul_assoc]⟩⟩
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero] at k
    exact k.elim (fun t => sub_eq_zero.1 (pow_eq_zero_iff'.1 t).1 ▸ c.1) (existence_of_t_and_pi z)

theorem rational_function_contour_integral_main (hr : 0 < r) (hP : AnalyticOnNhd ℂ P (closedBall 0 r))
    (hB : AnalyticOnNhd ℂ B (closedBall 0 r)) (h : ∀ ζ ∈ sphere (0 : ℂ) r, B ζ ≠ 0) :
    (∃ Q ≠ 0, annihilated_by_all_contour_integrals (P / B) r Q) ∧ ∀ S, annihilated_by_all_contour_integrals (P / B) r S → P 0 * S.eval 0 =
      (2 * Real.pi * I)⁻¹ * (∮ ζ in C(0, r), (ζ - 0)⁻¹ * (S.eval ζ * P ζ / B ζ)) * B 0 ∧
      (S.Monic → (∀ S' : ℂ[X], S'.degree < S.degree → annihilated_by_all_contour_integrals (P / B) r S' → S' = 0) →
        (∀ ζ, S.eval ζ = 0 → ‖ζ‖ ≤ r ∧ B ζ = 0) ∧ ∀ s ≤ r, ∀ a a' : ℂ → ℂ,
          DifferentiableOn ℂ a (ball 0 s) → DifferentiableOn ℂ a' (ball 0 s) →
          (∀ ζ ∈ ball (0 : ℂ) s, P ζ * a ζ = a' ζ * B ζ) →
          ∃ c, DifferentiableOn ℂ c (ball 0 s) ∧ ∀ ζ ∈ ball (0 : ℂ) s, a ζ = c ζ * S.eval ζ) := by
  have sp := sphere_subset_closedBall (x := (0 : ℂ)) (ε := r)
  have m : (r : ℂ) ∈ sphere (0 : ℂ) r := by simp [hr.le]
  obtain ⟨Q, u, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, existence_of_z_v_t_pi⟩ := analytic_factorization_on_compact_theta_function_analytic_lattice (isCompact_closedBall 0 r)
    ((convex_closedBall 0 r).isConnected ⟨_, sp m⟩) hB (sp m) (h _ m)
  have c := (hP.continuousOn.mono sp).div (hB.continuousOn.mono sp) h
  have d : ∀ T : ℂ[X], DifferentiableOn ℂ (fun ζ => T.eval ζ * P ζ / u ζ) (closedBall 0 r) :=
    fun T => (T.differentiableOn.mul hP.differentiableOn).div ev_negation_identity.differentiableOn fun z k => (existence_of_z_v_t_pi z k).1
  have e : ∀ T : ℂ[X], ∀ ζ ∈ sphere (0 : ℂ) r, Q.eval ζ * (T.eval ζ * (P / B) ζ) =
      T.eval ζ * P ζ / u ζ := fun T ζ k => by
    have := h ζ k
    rw [Pi.div_apply, (existence_of_z_v_t_pi ζ (sp k)).2] at *
    field_simp [left_ne_zero_of_mul this, right_ne_zero_of_mul this]
  have hQ : annihilated_by_all_contour_integrals (P / B) r Q := fun T => by
    rw [contour_integral_moment_map_eval_formula hr c, circleIntegral.integral_congr hr.le (g := fun ζ => T.eval ζ * P ζ / u ζ)
      fun ζ k => by simp only [← e T ζ k, eval_mul, mul_assoc]]
    exact (DifferentiableOn.diffContOnCl (by rw [closure_ball _ hr.ne']; exact d T)
      ).circleIntegral_eq_zero hr.le
  refine ⟨⟨Q, field_extension_valuation_closure, hQ⟩, fun S hS => ?_⟩
  let H := fun w => (2 * Real.pi * I)⁻¹ * ∮ ζ in C(0, r), (ζ - w)⁻¹ * (S.eval ζ * (P / B) ζ)
  have k : ∀ w ∈ ball (0 : ℂ) r, S.eval w * P w = H w * B w := fun w hw => by
    have := contour_integral_factor_through_annihilated c hS hw Q
    rw [circleIntegral.integral_congr hr.le (g := fun ζ => (ζ - w)⁻¹ • (S.eval ζ * P ζ / u ζ))
      fun ζ k => by simp only [← e S ζ k, smul_eq_mul], (d S).circleIntegral_sub_inv_smul hw, smul_eq_mul,
      ← eq_inv_mul_iff_mul_eq₀ two_pi_I_ne_zero, div_eq_iff (existence_of_z_v_t_pi w (ball_subset_closedBall hw)).1] at this
    rw [this, (existence_of_z_v_t_pi w (ball_subset_closedBall hw)).2]
    ring
  refine ⟨by simpa only [mul_comm (P 0), mul_div_assoc, H, Pi.div_apply] using k 0 (mem_ball_self hr), fun S1 min => ?_⟩
  have adjugate_times_eval : S ∣ Q := (modByMonic_eq_zero_iff_dvd S1).1 (min _ (degree_modByMonic_lt _ S1) fun T => by
    rw [modByMonic_eq_sub_mul_div, sub_mul, map_sub, hQ, mul_assoc, hS, sub_zero])
  have root_of_mapped_polynomial : ∀ ζ, S.eval ζ = 0 → Q.eval ζ = 0 := fun ζ t => eval_eq_zero_of_dvd_of_eval_eq_zero adjugate_times_eval t
  refine ⟨fun ζ t => ⟨mem_closedBall_zero_iff.1 (existence_of_t_and_pi _ (root_of_mapped_polynomial ζ t)),
    by rw [(existence_of_z_v_t_pi _ (existence_of_t_and_pi _ (root_of_mapped_polynomial ζ t))).2, root_of_mapped_polynomial ζ t, zero_mul]⟩, fun s sr a a' ha ha' a_prime_decomposition => ?_⟩
  have fr : ∀ T : ℂ[X], T ≠ 0 → ∀ w, ∀ᶠ z in 𝓝[≠] w, T.eval z ≠ 0 := fun T t w =>
    mem_of_superset (nhdsNE_le_cofinite w (finite_setOfPred_isRoot t).compl_mem_cofinite) fun _ k => k
  refine global_divisibility_from_local_theta_function_analytic_lattice isOpen_ball (fun w _ => (fr S S1.ne_zero w).frequently.filter_mono
    nhdsWithin_le_nhds) fun w hw => ?_
  have o := isOpen_ball.mem_nhds hw
  have hw' := ball_subset_ball sr hw
  by_cases t : S.eval w = 0
  swap
  · refine ⟨fun z => a z / S.eval z, ?_⟩
    filter_upwards [ha.eventually_differentiableAt o, S.continuous.continuousAt.eventually_ne t]
      with z term_one_x total_scale
    exact ⟨term_one_x.div S.differentiableAt total_scale, (div_mul_cancel₀ _ total_scale).symm⟩
  have H0 : H w ≠ 0 := fun z => by
    have e := mul_divByMonic_eq_iff_isRoot.2 t
    refine S1.ne_zero (e.symm.trans (mul_eq_zero_of_right _
      (min _ (degree_divByMonic_lt S (X - C w) S1.ne_zero (by simp)) fun T => ?_)))
    have := contour_integral_factor_through_annihilated c hS hw' T
    rw [(mul_eq_zero.1 z).resolve_left (inv_ne_zero two_pi_I_ne_zero), mul_zero] at this
    rw [contour_integral_moment_map_eval_formula hr c]
    refine (circleIntegral.integral_congr hr.le fun ζ k => ?_).trans this
    have ne : ζ - w ≠ 0 := sub_ne_zero.2 fun e => (mem_ball.1 hw').ne (e ▸ k)
    have := congrArg (eval ζ) e
    simp only [eval_sub, eval_mul, eval_C, eval_X] at this ⊢
    rw [← this]
    field_simp
  have hom_exists : DifferentiableOn ℂ H (ball 0 r) := by
    lift r to NNReal using hr.le
    simpa only [eball_coe, smul_eq_mul, Pi.mul_apply] using (hasFPowerSeriesOn_cauchy_integral
      ((S.continuous.continuousOn.mul c).circleIntegrable hr.le) hr).differentiableOn
  have o' := isOpen_ball.mem_nhds hw'
  have h1 := (hom_exists.continuousOn.continuousAt o').eventually_ne H0
  have h2 : ∀ᶠ z in 𝓝[≠] w, a z = a' z / H z * S.eval z := by
    filter_upwards [fr Q field_extension_valuation_closure w, nhdsWithin_le_nhds (h1.and o)] with z term_one_x total_scale
    have power_p_minus_one_in_closure := ball_subset_ball sr total_scale.2
    have four_vector_interleave := existence_of_z_v_t_pi z (ball_subset_closedBall power_p_minus_one_in_closure)
    rw [div_mul_eq_mul_div, eq_div_iff total_scale.1]
    refine mul_right_cancel₀ (four_vector_interleave.2 ▸ mul_ne_zero term_one_x four_vector_interleave.1 : B z ≠ 0) ?_
    linear_combination S.eval z * a_prime_decomposition z total_scale.2 - a z * k z power_p_minus_one_in_closure
  have h3 : ∀ᶠ z in 𝓝 w, DifferentiableAt ℂ (fun z => a' z / H z) z := by
    filter_upwards [ha'.eventually_differentiableAt o, hom_exists.eventually_differentiableAt o', h1]
      with z term_one_x total_scale power_p_minus_one_in_closure using term_one_x.div total_scale power_p_minus_one_in_closure
  refine ⟨_, h3.and ?_⟩
  rw [← nhdsNE_sup_pure, eventually_sup]
  exact ⟨h2, continuous_at_agree_on_frequent_set (ha.continuousOn.continuousAt o) (h3.self_of_nhds.continuousAt.mul
    S.continuous.continuousAt) (h2.frequently.filter_mono nhdsWithin_le_nhds)⟩

theorem moment_map_linear_in_polynomial {d : ℕ} (c : Fin d → ℂ) (T : ℂ[X]) :
    contour_integral_moment_map φ r ((∑ i, C (c i) * X ^ i.1) * T) = ∑ i, contour_integral_moment_map φ r (X ^ i.1 * T) * c i := by
  simp only [Finset.sum_mul, map_sum, mul_assoc, ← smul_eq_C_mul, smul_mul_assoc, map_smul,
    smul_eq_mul, mul_comm (c _)]

theorem polynomial_degree_bound_expansion {d : ℕ} (h : S.degree < d) : S = ∑ i : Fin d, C (S.coeff i) * X ^ i.1 :=
  S.sum_C_mul_X_pow_eq.symm.trans (sum_fin (fun i a => C a * X ^ i) (by simp) h).symm

theorem nonvanishing_determinant_from_trivial_annihilator {d : ℕ} (h : ∀ S : ℂ[X], S.degree < d → annihilated_by_all_contour_integrals φ r S → S = 0) : ∃ T : Fin d → ℂ[X],
    (Matrix.of fun a (i : Fin d) => contour_integral_moment_map φ r (X ^ i.1 * T a)).det ≠ 0 := by
  let L : ℂ[X] →ₗ[ℂ] Fin d → ℂ := .pi fun i => contour_integral_moment_map φ r ∘ₗ LinearMap.mulLeft ℂ (X ^ i.1)
  have : Function.Surjective L := LinearMap.range_eq_top.1 (by_contra fun k => by
    obtain ⟨f, pair_zero_eq_eq, f1⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 k)
    have := h _ (degree_sum_fin_lt fun i => f fun j => if i = j then 1 else 0) fun T =>
      (moment_map_linear_in_polynomial _ T).trans ((f.pi_apply_eq_sum_univ (L T)).symm.trans (f1 ⟨T, rfl⟩))
    refine pair_zero_eq_eq (LinearMap.ext fun v => (f.pi_apply_eq_sum_univ v).trans
      (Finset.sum_eq_zero fun i _ => smul_eq_zero_of_right _ ?_))
    simpa [coeff_X_pow, Fin.val_inj] using congrArg (coeff · i) this)
  choose T hT using fun a => this ((1 : Matrix (Fin d) (Fin d) ℂ) a)
  exact ⟨T, (congrArg Matrix.det (funext hT)).trans_ne (by simp)⟩

theorem annihilated_polynomial_zero_via_nondegenerate_matrix {d : ℕ} {T : Fin d → ℂ[X]}
    (h : (Matrix.of fun a (i : Fin d) => contour_integral_moment_map φ r (X ^ i.1 * T a)).det ≠ 0) (S : ℂ[X])
    (h₁ : S.degree < d) (h₂ : annihilated_by_all_contour_integrals φ r S) : S = 0 := by
  have := Matrix.eq_zero_of_mulVec_eq_zero h (v := fun i => S.coeff i)
    (funext fun a => (moment_map_linear_in_polynomial _ _).symm.trans (polynomial_degree_bound_expansion h₁ ▸ h₂ _))
  rw [polynomial_degree_bound_expansion h₁]
  exact Finset.sum_eq_zero fun i _ => by rw [congrFun this i]; simp

theorem existence_of_annihilated_polynomial_via_cramer {d : ℕ} {T : Fin d → ℂ[X]}
    (h : (Matrix.of fun a (i : Fin d) => contour_integral_moment_map φ r (X ^ i.1 * T a)).det ≠ 0) (h₀ : S ≠ 0)
    (h₁ : S.degree < (d + 1 : ℕ)) (h₂ : annihilated_by_all_contour_integrals φ r S) {c : Fin d → ℂ}
    (hc : ∀ i, (Matrix.of fun a (i : Fin d) => contour_integral_moment_map φ r (X ^ i.1 * T a)).cramer
      (fun a => -contour_integral_moment_map φ r (X ^ d * T a)) i =
        c i * (Matrix.of fun a (i : Fin d) => contour_integral_moment_map φ r (X ^ i.1 * T a)).det) :
    annihilated_by_all_contour_integrals φ r (X ^ d + ∑ i, C (c i) * X ^ i.1) := by
  have e := polynomial_degree_bound_expansion h₁
  rw [Fin.sum_univ_castSucc] at e
  simp only [Fin.val_castSucc, Fin.val_last] at e
  have l : S.coeff d ≠ 0 := fun z => h₀ (annihilated_polynomial_zero_via_nondegenerate_matrix h S
    (by rw [e, z, C_0, zero_mul, add_zero]; exact degree_sum_fin_lt _) h₂)
  have m := Matrix.mulVec_cramer (Matrix.of fun a (i : Fin d) => contour_integral_moment_map φ r (X ^ i.1 * T a))
    fun a => -contour_integral_moment_map φ r (X ^ d * T a)
  have := Matrix.eq_zero_of_mulVec_eq_zero h (v := fun i => S.coeff i - S.coeff d * c i)
    (funext fun a => mul_left_cancel₀ h (by
      have k := h₂ (T a)
      have m := congrFun m a
      rw [e, add_mul, map_add, moment_map_linear_in_polynomial, mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul] at k
      simp only [Matrix.mulVec, dotProduct, hc, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        ← mul_assoc, ← Finset.sum_mul, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib,
        mul_right_comm _ (S.coeff d)] at m ⊢
      linear_combination (Matrix.of fun a (i : Fin d) => contour_integral_moment_map φ r (X ^ i.1 * T a)).det * k -
        S.coeff d * m))
  intro U
  refine mul_left_cancel₀ l ?_
  rw [mul_zero, ← h₂ U, ← smul_eq_mul, ← map_smul, ← smul_mul_assoc, smul_eq_C_mul, mul_add,
    add_comm, Finset.mul_sum]
  conv_rhs => rw [e]
  simp only [← mul_assoc, ← C_mul, fun i => sub_eq_zero.1 (congrFun this i)]

end group_action_lifting.T
