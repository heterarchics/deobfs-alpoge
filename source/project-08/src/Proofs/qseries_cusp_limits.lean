module

public import Proofs.eta_product_ratio
public import Proofs.qexp_modular_form

@[expose] public section

open UpperHalfPlane Polynomial ModularForm Filter Topology Function.Periodic

open scoped MatrixGroups

noncomputable section

namespace modular_forms_q_expansion

private lemma qseries_limit_at_cusp {c : ℕ → ℂ} {F : ℍ → ℂ}
    (h : ∀ τ : ℍ, HasSum (fun n ↦ c n * qParam 1 (τ : ℂ) ^ n) (F τ)) :
    Tendsto F atImInfty (𝓝 (c 0)) := by
  set r : ℝ := ‖qParam 1 ((UpperHalfPlane.I : ℍ) : ℂ)‖ with hr
  have hsum : Summable fun n ↦ ‖c n‖ * r ^ n := by
    simpa [norm_mul, norm_pow, hr] using summable_norm_iff.mpr (h UpperHalfPlane.I).summable
  have hlim : Tendsto (fun τ : ℍ ↦ ∑' n, c n * qParam 1 (τ : ℂ) ^ n) atImInfty
      (𝓝 (∑' n, c n * (0 : ℂ) ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence hsum
      (fun n ↦ tendsto_const_nhds.mul ((qParam_tendsto_atImInfty one_pos).pow n)) ?_
    rw [eventually_iff, atImInfty_mem]
    refine ⟨1, fun τ hτ n ↦ ?_⟩
    rw [norm_mul, norm_pow]
    gcongr
    rw [hr, norm_qParam, norm_qParam, UpperHalfPlane.coe_I, Complex.I_im, UpperHalfPlane.coe_im,
      div_one, div_one]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have h0 : ∑' n, c n * (0 : ℂ) ^ n = c 0 := by
    rw [tsum_eq_single 0 fun n hn ↦ by simp [hn]]
    simp
  rw [h0] at hlim
  exact hlim.congr fun τ ↦ (h τ).tsum_eq

private lemma qparam_times_inverse_tends_to_one :
    Tendsto (fun τ : ℍ ↦ qParam 1 (τ : ℂ) * e4_cubed_over_discriminant τ) atImInfty (𝓝 1) := by
  obtain ⟨c, hc0, -, hc⟩ := j_function_integer_coefficients
  simpa [hc0] using qseries_limit_at_cusp (c := fun n ↦ (c n : ℂ)) hc

private lemma qseries_polynomial_limit_coefficient {P : ℂ[X]} {m : ℕ} (hm : P.natDegree ≤ m) :
    Tendsto (fun τ : ℍ ↦ qParam 1 (τ : ℂ) ^ m * P.eval (e4_cubed_over_discriminant τ)) atImInfty
      (𝓝 (P.coeff m)) := by
  have key : ∀ τ : ℍ, qParam 1 (τ : ℂ) ^ m * P.eval (e4_cubed_over_discriminant τ) =
      ∑ k ∈ Finset.range (m + 1),
        P.coeff k * qParam 1 (τ : ℂ) ^ (m - k) * (qParam 1 (τ : ℂ) * e4_cubed_over_discriminant τ) ^ k := by
    intro τ
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hm), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have final_assembly_result : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← pow_sub_mul_pow (qParam 1 (τ : ℂ)) final_assembly_result, mul_pow]
    ring
  have hlim : Tendsto (fun τ : ℍ ↦ ∑ k ∈ Finset.range (m + 1),
      P.coeff k * qParam 1 (τ : ℂ) ^ (m - k) * (qParam 1 (τ : ℂ) * e4_cubed_over_discriminant τ) ^ k) atImInfty
      (𝓝 (∑ k ∈ Finset.range (m + 1), P.coeff k * (0 : ℂ) ^ (m - k) * 1 ^ k)) :=
    tendsto_finsetSum _ fun k _ ↦
      (tendsto_const_nhds.mul ((qParam_tendsto_atImInfty one_pos).pow _)).mul
        (qparam_times_inverse_tends_to_one.pow k)
  have complex_sign_to_zmod2 : ∑ k ∈ Finset.range (m + 1), P.coeff k * (0 : ℂ) ^ (m - k) * 1 ^ k = P.coeff m := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro k hk final_assembly_result
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [zero_pow (show m - k ≠ 0 by omega)]
    · simp
  rw [complex_sign_to_zmod2] at hlim
  exact hlim.congr fun τ ↦ (key τ).symm

theorem qseries_coefficient_bound {P : ℂ[X]} {a : ℕ} {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hP : ∀ τ, f τ = P.eval (e4_cubed_over_discriminant τ)) (he : hasSum_qexp_modular_form 1 a c f) :
    P.natDegree ≤ a ∧ P.coeff a = c 0 := by
  have hF : Tendsto (fun τ : ℍ ↦ qParam 1 (τ : ℂ) ^ a * P.eval (e4_cubed_over_discriminant τ)) atImInfty
      (𝓝 (c 0)) :=
    qseries_limit_at_cusp fun τ ↦ by simpa [hP] using he τ
  have total_coeff_degree : P.natDegree ≤ a := by
    by_contra hlt
    rw [not_le] at hlt
    have hP0 : P ≠ 0 := by
      rintro rfl
      simp at hlt
    have h3 := ((qParam_tendsto_atImInfty one_pos).pow (P.natDegree - a)).mul hF
    rw [zero_pow (by omega), zero_mul] at h3
    have h4 : (fun τ : ℍ ↦ qParam 1 (τ : ℂ) ^ (P.natDegree - a) *
        (qParam 1 (τ : ℂ) ^ a * P.eval (e4_cubed_over_discriminant τ))) =
        fun τ : ℍ ↦ qParam 1 (τ : ℂ) ^ P.natDegree * P.eval (e4_cubed_over_discriminant τ) := by
      funext τ
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le]
    rw [h4] at h3
    exact leadingCoeff_ne_zero.mpr hP0 (tendsto_nhds_unique (qseries_polynomial_limit_coefficient le_rfl) h3)
  exact ⟨total_coeff_degree, tendsto_nhds_unique (qseries_polynomial_limit_coefficient total_coeff_degree) hF⟩

end modular_forms_q_expansion
