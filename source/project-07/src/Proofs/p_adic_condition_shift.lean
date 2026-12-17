module
public import Proofs.elliptic_invariants_lattice

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups

private lemma qparam_surjective_onto_unit_disk {p : ℕ} [NeZero p] {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) :
    ∃ τ : ℍ, qParam p τ = w := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hasFDeriv_im_of_hasDerivAt : 0 < (invQParam p w).im := by
    rw [im_invQParam]
    have nonvanishing_log_representation : Real.log ‖w‖ < 0 := Real.log_neg (norm_pos_iff.2 hw0) hw1
    have h2π : 0 < 2 * π := by positivity
    exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos hp) h2π) nonvanishing_log_representation
  exact ⟨⟨invQParam p w, hasFDeriv_im_of_hasDerivAt⟩, qParam_right_inv hp.ne' hw0⟩

private lemma qparam_expansion_property.qseries_summable {p A : ℕ} [NeZero p] {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (h : qparam_expansion_property p A f φ) {z : ℂ} (hz : ‖z‖ < 1) : Summable fun n => ‖φ n * z ^ n‖ := by
  set w : ℂ := (((‖z‖ + 1) / 2 : ℝ) : ℂ) with h_w_def_2
  have hw : ‖w‖ = (‖z‖ + 1) / 2 := by
    rw [h_w_def_2, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (by positivity)
  have h_ne_zero_4 : 0 < ‖w‖ := by rw [hw]; positivity
  obtain ⟨τ, hτ⟩ := qparam_surjective_onto_unit_disk (p := p) (norm_pos_iff.1 h_ne_zero_4) (by rw [hw]; linarith)
  have hs : Summable fun n => φ n * w ^ n := by
    have := (h.2 τ).summable
    rwa [hτ] at this
  obtain ⟨C, hC⟩ := hs.tendsto_atTop_zero.norm.bddAbove_range
  have hzw : ‖z‖ / ‖w‖ < 1 := by rw [div_lt_one h_ne_zero_4, hw]; linarith
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (by positivity) hzw).mul_left C)
  have hn : ‖φ n * w ^ n‖ ≤ C := hC ⟨n, rfl⟩
  rw [norm_mul, norm_pow] at hn
  rw [norm_mul, norm_pow, div_pow]
  calc ‖φ n‖ * ‖z‖ ^ n = ‖φ n‖ * ‖w‖ ^ n * (‖z‖ ^ n / ‖w‖ ^ n) := by
        field_simp
    _ ≤ C * (‖z‖ ^ n / ‖w‖ ^ n) := by gcongr

theorem qparam_expansion_property.unique_2 {p A : ℕ} [NeZero p] {f : ℍ → ℂ} {φ φ' : ℕ → ℂ}
    (h : qparam_expansion_property p A f φ) (h' : qparam_expansion_property p A f φ') : φ = φ' := by
  set ψ := φ - φ' with hψ
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 → ∑' n, ψ n * w ^ n = 0 := by
    intro w hw0 hw1
    obtain ⟨τ, rfl⟩ := qparam_surjective_onto_unit_disk (p := p) hw0 hw1
    have := ((h.2 τ).sub (h'.2 τ)).tsum_eq
    simpa [hψ, sub_mul] using this
  have hsum : ∀ w : ℂ, ‖w‖ < 1 → Summable fun n => ‖ψ n * w ^ n‖ := fun w hw =>
    ((h.qseries_summable hw).add (h'.qseries_summable hw)).of_nonneg_of_le (fun _ => norm_nonneg _)
      fun n => by simpa [hψ, sub_mul] using norm_sub_le (φ n * w ^ n) (φ' n * w ^ n)
  let P := FormalMultilinearSeries.ofScalars ℂ ψ
  have delta_bound_hypothesis : (1 : ENNReal) ≤ P.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr => P.le_radius_of_summable ?_
    have hr1 : ‖((r : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq]
      exact_mod_cast hr
    refine (hsum _ hr1).congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, NNReal.abs_eq]
  have hP := (P.hasFPowerSeriesOnBall (zero_lt_one.trans_le delta_bound_hypothesis)).hasFPowerSeriesAt
  have hF : ∀ w : ℂ, P.sum w = ∑' n, ψ n * w ^ n := fun w => by
    simp only [FormalMultilinearSeries.sum, P, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 → P.sum w = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw hw0
    rw [hF]
    exact house_zero_eq_zero_house_function_and_theta_polynomials w hw0 (mem_ball_zero_iff.1 hw)
  have h0 : P.sum 0 = 0 := by
    have ht : Tendsto P.sum (𝓝[≠] 0) (𝓝 (P.sum 0)) :=
      hP.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht' : Tendsto P.sum (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (eventually_nhdsWithin_iff.2 (homogeneous_form_eval_diophantine_approximation_main_2.mono fun w hw hw0 => (hw hw0).symm))
    exact tendsto_nhds_unique ht ht'
  have cubic_diophantine_bound_for_helper_fn : P.sum =ᶠ[𝓝 0] 0 := homogeneous_form_eval_diophantine_approximation_main_2.mono fun w hw => by
    by_cases hw0 : w = 0
    · rw [hw0, h0]; rfl
    · exact hw hw0
  have hP0 : P = 0 := hP.eq_zero_of_eventually cubic_diophantine_bound_for_helper_fn
  exact sub_eq_zero.1 ((FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).1 hP0)

theorem qparam_expansion_property.mul {p A B : ℕ} [NeZero p] {f g : ℍ → ℂ} {φ γ : ℕ → ℂ}
    (hf : qparam_expansion_property p A f φ) (hg : qparam_expansion_property p B g γ) :
    qparam_expansion_property p (A + B) (f * g) fun n =>
      ∑ i ∈ Finset.range (n + 1), φ i * γ (n - i) := by
  refine ⟨hf.1.mul hg.1, fun τ => ?_⟩
  set q := qParam p τ
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_qParam_lt_one p τ
  have h1 := hf.qseries_summable hq
  have h2 := hg.qseries_summable hq
  have hs := summable_norm_sum_mul_range_of_summable_norm h1 h2
  have heq := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm h1 h2
  have log_height_bound_2 : ∀ n, ∑ k ∈ Finset.range (n + 1), φ k * q ^ k * (γ (n - k) * q ^ (n - k)) =
      (∑ i ∈ Finset.range (n + 1), φ i * γ (n - i)) * q ^ n := by
    intro n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have opaque_X_property_from_group_data : i + (n - i) = n := Nat.add_sub_cancel' (Finset.mem_range_succ_iff.1 hi)
    calc φ i * q ^ i * (γ (n - i) * q ^ (n - i)) = φ i * γ (n - i) * q ^ (i + (n - i)) := by
          rw [pow_add]; ring
      _ = _ := by rw [opaque_X_property_from_group_data]
  simp_rw [log_height_bound_2] at hs heq
  rw [(hf.2 τ).tsum_eq, (hg.2 τ).tsum_eq] at heq
  have hsum := (Summable.of_norm hs).hasSum
  rw [← heq] at hsum
  convert hsum using 1
  simp only [Pi.mul_apply, pow_add]
  ring

theorem qparam_expansion_property.add {p A : ℕ} {f g : ℍ → ℂ} {φ γ : ℕ → ℂ}
    (hf : qparam_expansion_property p A f φ) (hg : qparam_expansion_property p A g γ) :
    qparam_expansion_property p A (f + g) (φ + γ) :=
  ⟨hf.1.add hg.1, fun τ => by simpa [add_mul, mul_add] using (hf.2 τ).add (hg.2 τ)⟩

private lemma hasSum_shift_equiv {φ : ℕ → ℂ} {q s : ℂ} (hq : q ≠ 0) (B : ℕ) :
    HasSum (fun n => (if B ≤ n then φ (n - B) else 0) * q ^ n) (q ^ B * s) ↔
      HasSum (fun n => φ n * q ^ n) s := by
  rw [← hasSum_nat_add_iff' B]
  have h0 : ∑ i ∈ Finset.range B, (if B ≤ i then φ (i - B) else 0) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [not_le.2 (Finset.mem_range.1 hi)]
  have h_sum_elim_eq : (fun n => (if B ≤ n + B then φ (n + B - B) else 0) * q ^ (n + B)) =
      fun n => q ^ B * (φ n * q ^ n) := funext fun n => by
    simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel, pow_add]
    ring
  rw [h0, sub_zero, h_sum_elim_eq, hasSum_mul_left_iff (pow_ne_zero B hq)]

theorem qparam_expansion_property.shift {p A : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : qparam_expansion_property p A f φ) (B : ℕ) :
    qparam_expansion_property p (A + B) f fun n => if B ≤ n then φ (n - B) else 0 := by
  refine ⟨hf.1, fun τ => ?_⟩
  have h := (hasSum_shift_equiv (φ := φ) (qParam_ne_zero (h := (p : ℝ)) (τ : ℂ)) B).2 (hf.2 τ)
  rwa [pow_add, mul_comm (qParam p τ ^ A), mul_assoc]

private lemma qparam_expansion_property.shift_unshift_p_adic_condition {p A B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (h : qparam_expansion_property p (A + B) f fun n => if B ≤ n then φ (n - B) else 0) :
    qparam_expansion_property p A f φ := by
  refine ⟨h.1, fun τ => ?_⟩
  refine (hasSum_shift_equiv (φ := φ) (qParam_ne_zero (h := (p : ℝ)) (τ : ℂ)) B).1 ?_
  rw [← mul_assoc, mul_comm (qParam p τ ^ B), ← pow_add]
  exact h.2 τ

private lemma constant_function_growth {p : ℕ} (z : ℂ) :
    qparam_expansion_property p 0 (fun _ => z) fun n => if n = 0 then z else 0 := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  have h := hasSum_single (f := fun n => (if n = 0 then z else 0) * qParam p τ ^ n) 0
    (fun n hn => by simp [hn])
  simpa using h

private lemma qparam_frobenius {p : ℕ} [NeZero p] (z : ℂ) : qParam 1 z = qParam p z ^ p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  simp only [qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma q_expansion_divisibility_lemma {p : ℕ} [Fact p.Prime] {f : ℍ → ℂ} {c : ℕ → ℤ}
    (hc : qparam_expansion_property 1 1 f fun n => (c n : ℂ)) :
    qparam_expansion_property p p f fun m =>
      ((if p ∣ m then (c (m / p) : cyclotomic_subring p) else 0 : cyclotomic_subring p) : ℂ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨hc.1, fun τ => ?_⟩
  have h := hc.2 τ
  simp only [Nat.cast_one, pow_one] at h
  rw [qparam_frobenius (p := p)] at h
  have hinj : Function.Injective (fun n : ℕ => p * n) := fun a b hab =>
    Nat.eq_of_mul_eq_mul_left (NeZero.pos p) hab
  rw [← hinj.hasSum_iff]
  · convert h using 1
    funext n
    simp [← pow_mul, NeZero.ne p]
  · rintro m hm
    have hm' : ¬ p ∣ m := fun ⟨k, hk⟩ => hm ⟨k, hk.symm⟩
    simp [hm']

private lemma galois_stable_coefficient_extraction {p K : ℕ} [Fact p.Prime] {e : ℕ → cyclotomic_subring p}
    (hj : qparam_expansion_property p K modular_j_invariant_ratio fun m => (e m : ℂ))
    (σ : cyclotomic_subring p →+* cyclotomic_subring p) (he : ∀ m, σ (e m) = e m)
    (Q : Polynomial (cyclotomic_subring p)) :
    ∃ (A : ℕ) (a : ℕ → cyclotomic_subring p),
      qparam_expansion_property p A (fun τ => Polynomial.aeval (modular_j_invariant_ratio τ) Q) (fun n => (a n : ℂ)) ∧
      qparam_expansion_property p A (fun τ => Polynomial.aeval (modular_j_invariant_ratio τ) (Q.map σ)) (fun n => (σ (a n) : ℂ)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  induction Q using Polynomial.induction_on with
  | C r =>
    refine ⟨0, fun n => if n = 0 then r else 0, ?_, ?_⟩
    · convert constant_function_growth (p := p) (r : ℂ) using 1
      · funext τ
        simp only [Polynomial.aeval_C]
        rfl
      · funext n
        by_cases hn : n = 0 <;> simp [hn]
    · convert constant_function_growth (p := p) (σ r : ℂ) using 1
      · funext τ
        simp only [Polynomial.map_C, Polynomial.aeval_C]
        rfl
      · funext n
        by_cases hn : n = 0 <;> simp [hn]
  | add Q₁ Q₂ h₁ h₂ =>
    obtain ⟨A₁, a₁, h₁, h_last_component_2⟩ := h₁
    obtain ⟨A₂, a₂, h₂, h_extra_witness⟩ := h₂
    refine ⟨A₁ + A₂, fun n =>
      (if A₂ ≤ n then a₁ (n - A₂) else 0) + (if A₁ ≤ n then a₂ (n - A₁) else 0), ?_, ?_⟩
    · have h₂' := h₂.shift A₁
      rw [Nat.add_comm A₂ A₁] at h₂'
      convert (h₁.shift A₂).add h₂' using 1
      · funext τ
        simp
      · funext n
        simp only [Pi.add_apply]
        split_ifs <;> simp
    · have h₂' := h_extra_witness.shift A₁
      rw [Nat.add_comm A₂ A₁] at h₂'
      convert (h_last_component_2.shift A₂).add h₂' using 1
      · funext τ
        simp
      · funext n
        simp only [Pi.add_apply]
        split_ifs <;> simp
  | monomial n r h =>
    obtain ⟨A, a, ha, h_mem_a_2⟩ := h
    refine ⟨A + K, fun k => ∑ i ∈ Finset.range (k + 1), a i * e (k - i), ?_, ?_⟩
    · convert ha.mul hj using 1
      · funext τ
        simp [pow_succ, mul_assoc]
      · funext k
        push_cast
        rfl
    · convert h_mem_a_2.mul hj using 1
      · funext τ
        simp [pow_succ, mul_assoc]
      · funext k
        simp [map_sum, he]

theorem q_expansion_ring_equivariance (scaled_lambda_bound_2 : j_invariant_approximation) {p : ℕ} [Fact p.Prime]
    (P : Polynomial (cyclotomic_subring p)) (M : ℕ) (c : ℕ → cyclotomic_subring p)
    (hP : qparam_expansion_property p M (fun τ => Polynomial.aeval (modular_j_invariant_ratio τ) P) fun k => (c k : ℂ))
    (σ : cyclotomic_subring p ≃+* cyclotomic_subring p) :
    qparam_expansion_property p M
      (fun τ => Polynomial.aeval (modular_j_invariant_ratio τ) (P.map (σ : cyclotomic_subring p →+* cyclotomic_subring p)))
      fun k => (σ (c k) : ℂ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨multilinear_expansion_multilinear_expansion_and_weighted_bounds_2, -, hcj⟩ := scaled_lambda_bound_2
  obtain ⟨A, a, ha, h_mem_a_2⟩ := galois_stable_coefficient_extraction (q_expansion_divisibility_lemma (p := p) hcj)
    (σ : cyclotomic_subring p →+* cyclotomic_subring p) (fun m => by split_ifs <;> simp) P
  have h₁ := hP.shift A
  have h₂ := ha.shift M
  rw [Nat.add_comm A M] at h₂
  have hu := h₁.unique_2 h₂
  have hu' : ∀ n, (if A ≤ n then c (n - A) else 0) = (if M ≤ n then a (n - M) else 0) := by
    intro n
    have hn := congrFun hu n
    apply Subtype.ext
    convert hn using 1 <;> split_ifs <;> rfl
  have h₃ := h_mem_a_2.shift M
  rw [Nat.add_comm A M] at h₃
  refine qparam_expansion_property.shift_unshift_p_adic_condition (B := A) ?_
  convert h₃ using 1
  funext n
  have hn := congrArg (fun x => ((σ x : cyclotomic_subring p) : ℂ)) (hu' n)
  convert hn using 1 <;> split_ifs <;> simp

end valuation_height_bounds_4
