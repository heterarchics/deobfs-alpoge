module

public import Proofs.ideal_norm_counting
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Basic
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.PSeries

@[expose] public section

namespace additive_combinatorics_sieve

open Filter Ideal NumberField

variable (K : Type*) [Field K] [NumberField K]

noncomputable def local_factor_correction (P : Ideal (𝓞 K)) (w : ℂ) : ℂ :=
  -Complex.log (1 - (absNorm P : ℂ) ^ (-w)) -
    if (absNorm P).Prime then (absNorm P : ℂ) ^ (-w) else 0

theorem height_one_norm_bound {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) : 2 ≤ absNorm P := by
  have h1 : absNorm P ≠ 0 := fun h ↦ h0 (absNorm_eq_zero_iff.mp h)
  have h2 : absNorm P ≠ 1 := absNorm_eq_one_iff.not.mpr hP.ne_top
  omega

omit [NumberField K] in
theorem under_prime_is_prime {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    (absNorm (under ℤ P)).Prime := by
  have : NeZero P := ⟨by rwa [Ideal.zero_eq_bot]⟩
  exact Nat.absNorm_under_prime P

theorem norm_inertia_degree_identity {P : Ideal (𝓞 K)} (hP : P.IsPrime) :
    absNorm (under ℤ P) ^ P.inertiaDeg ℤ = absNorm P :=
  absNorm_pow_inertiaDeg (under ℤ P) P

theorem prime_ideal_inertia_degree_nonzero {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    P.inertiaDeg ℤ ≠ 0 := by
  intro h
  have h1 := norm_inertia_degree_identity K hP
  rw [h, pow_zero] at h1
  have := height_one_norm_bound K hP h0
  omega

theorem abs_norm_under_le_abs_norm {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    absNorm (under ℤ P) ≤ absNorm P := by
  rw [← norm_inertia_degree_identity K hP]
  exact Nat.le_self_pow (prime_ideal_inertia_degree_nonzero K hP h0) _

theorem abs_norm_under_sq_le_when_not_prime {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥)
    (hN : ¬ (absNorm P).Prime) : absNorm (under ℤ P) ^ 2 ≤ absNorm P := by
  have rational_in_zmultiples_implies_zero := prime_ideal_inertia_degree_nonzero K hP h0
  have hf1 : P.inertiaDeg ℤ ≠ 1 := by
    intro h
    have h1 := norm_inertia_degree_identity K hP
    rw [h, pow_one] at h1
    exact hN (h1 ▸ under_prime_is_prime K hP h0)
  rw [← norm_inertia_degree_identity K hP]
  exact Nat.pow_le_pow_right (under_prime_is_prime K hP h0).pos (by omega)

theorem norm_complex_pow_neg_bound {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} {w : ℂ} (hw : σ ≤ w.re) :
    ‖(N : ℂ) ^ (-w)‖ ≤ (N : ℝ) ^ (-σ) := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)

theorem real_pow_neg_sigma_sq_bound {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    ((N : ℝ) ^ (-σ)) ^ 2 ≤ 1 / N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hN' (by push_cast; linarith)

theorem pow_neg_antitone {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 0 ≤ s) :
    b ^ (-s) ≤ a ^ (-s) :=
  Real.rpow_le_rpow_of_nonpos ha hab (by linarith)

theorem zeta_term_norm_bound_additive_combinatorics_sieve {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) {σ : ℝ}
    (hσ : 1 / 2 < σ) {w : ℂ} (hw : σ ≤ w.re) :
    ‖local_factor_correction K P w‖ ≤ 2 * (absNorm (under ℤ P) : ℝ) ^ (-(2 * σ)) := by
  have hN2 := height_one_norm_bound K hP h0
  have hℓ := under_prime_is_prime K hP h0
  have nonneg_l : (0 : ℝ) < absNorm (under ℤ P) := by exact_mod_cast hℓ.pos
  set z : ℂ := (absNorm P : ℂ) ^ (-w) with hz
  have h_separation_2 : ‖z‖ ≤ (absNorm P : ℝ) ^ (-σ) := norm_complex_pow_neg_bound (by omega) hw
  have h_scale_result : ((absNorm P : ℝ) ^ (-σ)) ^ 2 = (absNorm P : ℝ) ^ (-(2 * σ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    ring_nf
  have norm_nonneg_z := norm_nonneg z
  have hsq : ‖z‖ ^ 2 ≤ 1 / 2 := by
    have h1 := real_pow_neg_sigma_sq_bound (N := absNorm P) (by omega) hσ.le
    have h2 : (1 : ℝ) / absNorm P ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN2)
    have h3 : ‖z‖ ^ 2 ≤ ((absNorm P : ℝ) ^ (-σ)) ^ 2 := pow_le_pow_left₀ norm_nonneg_z h_separation_2 2
    linarith
  unfold local_factor_correction
  rw [← hz]
  split_ifs with hN
  · have coordinate_satisfies_H : ‖z‖ < 1 := by nlinarith
    have hb := Complex.norm_log_one_add_sub_self_le (z := -z) (by rwa [norm_neg])
    rw [norm_neg] at hb
    have he : -Complex.log (1     - z) - z = -(Complex.log (1 + -z) - -z) := by ring_nf
    rw [he, norm_neg]
    have im_lower_bound_relaxation : ‖z‖ ≤ 3 / 4 := by nlinarith
    have hinv : (1 - ‖z‖)⁻¹ ≤     4 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have log_bound_2 : ‖z‖ ^ 2 ≤ (absNorm (under ℤ P) : ℝ) ^ (-(2 * σ)) := by
      calc ‖z‖ ^ 2 ≤ ((absNorm    P : ℝ) ^ (-σ)) ^ 2 := pow_le_pow_left₀ norm_nonneg_z h_separation_2 2
        _ = (absNorm P : ℝ) ^     (-(2 * σ)) := h_scale_result
        _ ≤ _ := pow_neg_antitone          nonneg_l (by exact_mod_cast abs_norm_under_le_abs_norm K hP h0)
          (by linarith)
    calc ‖Complex.log (1 + -z)    - -z‖ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := hb
      _ ≤ ‖z‖ ^ 2 * 4 / 2 := by   gcongr
      _ ≤ _ := by linarith
  · have sqrt_card_ratio_le_two : ‖z‖ ^ 2 ≤ 1 / 4 := by
      have linear_le_tower := abs_norm_under_sq_le_when_not_prime K hP h0 hN
      have ideal_power_membership : 4 ≤ absNorm P := le_trans (by nlinarith [hℓ.two_le]) linear_le_tower
      have h1 := real_pow_neg_sigma_sq_bound (N := absNorm P) (by omega) hσ.le
      have h2 : (1 : ℝ) / absNorm P ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ideal_power_membership)
      have h3 : ‖z‖ ^ 2 ≤ ((absNorm P : ℝ) ^ (-σ)) ^ 2 := pow_le_pow_left₀ norm_nonneg_z h_separation_2 2
      linarith
    have exponent_bound_3 : ‖-z‖ ≤ 1 / 2 := by rw [norm_neg]; nlinarith
    have hb := Complex.norm_log_one_add_half_le_self exponent_bound_3
    rw [norm_neg] at hb
    have he : -Complex.log (1 - z) - 0 = -Complex.log (1 + -z) := by ring_nf
    rw [he, norm_neg]
    have log_bound_2 : ‖z‖ ≤ (absNorm (under ℤ P) : ℝ) ^ (-(2 * σ)) := by
      calc ‖z‖ ≤ (absNorm P : ℝ) ^ (-σ) := h_separation_2
        _ ≤ ((absNorm (under ℤ P) : ℝ) ^ 2) ^ (-σ) :=
          pow_neg_antitone (by positivity)
            (by exact_mod_cast abs_norm_under_sq_le_when_not_prime K hP h0 hN) (by linarith)
        _ = (absNorm (under ℤ P) : ℝ) ^ (-(2 * σ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul nonneg_l.le]
          ring_nf
    calc ‖Complex.log (1 + -z)‖ ≤ 3 / 2 * ‖z‖ := hb
      _ ≤ _ := by
        have := Real.rpow_nonneg nonneg_l.le (-(2 * σ))
        linarith

theorem zeta_term_differentiable {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥)
    {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ (local_factor_correction K P) w := by
  have hN2 := height_one_norm_bound K hP h0
  have valuation_bound_submodule_2 : (absNorm P : ℂ) ≠ 0 := by exact_mod_cast (show absNorm P ≠ 0 by omega)
  have hz : DifferentiableAt ℂ (fun w : ℂ ↦ (absNorm P : ℂ) ^ (-w)) w :=
    differentiableAt_id.neg.const_cpow (Or.inl valuation_bound_submodule_2)
  have hlt : ‖(absNorm P : ℂ) ^ (-w)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < absNorm P by omega))
      (by linarith)
  have h_swap_in_slit_plane : 1 - (absNorm P : ℂ) ^ (-w) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    rw [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm ((absNorm P : ℂ) ^ (-w))]
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - (absNorm P : ℂ) ^ (-w)) w :=
    (differentiableAt_const _).sub hz
  unfold local_factor_correction
  refine (DifferentiableAt.clog h1 h_swap_in_slit_plane).neg.sub ?_
  split_ifs
  · exact hz
  · exact differentiableAt_const _

theorem finitely_many_primes_with_given_norm (ℓ : ℕ) :
    Finite {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // absNorm (under ℤ P.1) = ℓ} ∧
    Nat.card {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // absNorm (under ℤ P.1) = ℓ} ≤
      Module.finrank ℚ K := by
  by_cases hℓ : ℓ.Prime
  · have h0 : Ideal.span {(ℓ : ℤ)} ≠ ⊥ := by simp [hℓ.ne_zero]
    have : (Ideal.span {(ℓ : ℤ)}).IsMaximal :=
      ((Ideal.span_singleton_prime (by exact_mod_cast hℓ.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hℓ)).isMaximal h0
    have hmem : ∀ P : {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} //
        absNorm (under ℤ P.1) = ℓ},
        P.1.1 ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(ℓ : ℤ)}) (𝓞 K) := fun P ↦ by
      rw [IsDedekindDomain.mem_primesOverFinset_iff h0]
      refine ⟨P.1.2.1, (liesOver_iff _ _).mpr ?_⟩
      have h1 := Int.ideal_span_absNorm_eq_self (under ℤ P.1.1)
      rw [P.2] at h1
      exact h1
    let f : {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // absNorm (under ℤ P.1) = ℓ} →
        IsDedekindDomain.primesOverFinset (Ideal.span {(ℓ : ℤ)}) (𝓞 K) := fun P ↦ ⟨P.1.1, hmem P⟩
    have hf : Function.Injective f := fun P Q h ↦ by
      have h1 := congrArg Subtype.val h
      simp only [f] at h1
      exact Subtype.ext (Subtype.ext h1)
    refine ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans ?_⟩
    rw [Nat.card_eq_finsetCard]
    exact Ideal.card_primesOverFinset_le_finrank (𝓞 K) ℚ K h0
  · have : IsEmpty {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // absNorm (under ℤ P.1) = ℓ} :=
      ⟨fun P ↦ hℓ (P.2 ▸ under_prime_is_prime K P.1.2.1 P.1.2.2)⟩
    exact ⟨inferInstance, by simp⟩

theorem zeta_summable_norm_pow {s : ℝ} (hs : 1 < s) :
    Summable fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (absNorm (under ℤ P.1) : ℝ) ^ (-s) := by
  rw [← (Equiv.sigmaFiberEquiv fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
    absNorm (under ℤ P.1)).summable_iff]
  have hfin := fun ℓ ↦ (finitely_many_primes_with_given_norm K ℓ).1
  refine (summable_sigma_of_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _).mpr
    ⟨fun ℓ ↦ by have := hfin ℓ; exact Summable.of_finite, ?_⟩
  have hsum : Summable fun ℓ : ℕ ↦ (Module.finrank ℚ K : ℝ) * (ℓ : ℝ) ^ (-s) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  refine hsum.of_nonneg_of_le (fun ℓ ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    fun ℓ ↦ ?_
  have hc : ∀ y : {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // absNorm (under ℤ P.1) = ℓ},
      (absNorm (under ℤ ((Equiv.sigmaFiberEquiv fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
        absNorm (under ℤ P.1)) ⟨ℓ, y⟩).1) : ℝ) ^ (-s) = (ℓ : ℝ) ^ (-s) := fun y ↦ by
    simp [Equiv.sigmaFiberEquiv, y.2]
  simp_rw [hc]
  rw [tsum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (finitely_many_primes_with_given_norm K ℓ).2)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem zeta_euler_product_summable {w : ℂ} (hw : 1 / 2 < w.re) :
    Summable fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦ local_factor_correction K P.1 w :=
  ((zeta_summable_norm_pow K (s := 2 * w.re) (by linarith)).mul_left 2).of_norm_bounded
    fun P ↦ zeta_term_norm_bound_additive_combinatorics_sieve K P.2.1 P.2.2 hw le_rfl

theorem zeta_euler_product_differentiable :
    DifferentiableOn ℂ (fun w ↦ ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      local_factor_correction K P.1 w) {w : ℂ | 1 / 2 < w.re} := by
  intro w₀ hw₀
  have h_im_lt_half_eps : 1 / 2 < w₀.re := hw₀
  set σ : ℝ := (1 / 2 + w₀.re) / 2 with hσ
  have hσ1 : 1 / 2 < σ := by rw [hσ]; linarith
  have hU : IsOpen {w : ℂ | σ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hD := Complex.differentiableOn_tsum_of_summable_norm
    ((zeta_summable_norm_pow K (s := 2 * σ) (by linarith)).mul_left 2)
    (fun P w hw ↦ (zeta_term_differentiable K P.2.1 P.2.2
      (show 0 < w.re by have : σ < w.re := hw; linarith)).differentiableWithinAt) hU
    (fun P w hw ↦ zeta_term_norm_bound_additive_combinatorics_sieve K P.2.1 P.2.2 hσ1 (le_of_lt hw))
  exact (hD.differentiableAt (hU.mem_nhds (show σ < w₀.re by rw [hσ]; linarith)))
    |>.differentiableWithinAt

end additive_combinatorics_sieve
