module
public import Proofs.theta_function_bidegree_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private lemma eval_hom_eq_custom_eval {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (R : MvPolynomial (derivation_rank_kernel_structure g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c w => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ w (σ c)) R z = twisted_polynomial_eval s τ σ ε R z := by
  induction R using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C]; simp [twisted_polynomial_eval]
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq]; simp [twisted_polynomial_eval, eval₂_add]
  | mul_X p c hp =>
    rw [map_mul, Pi.mul_apply, hp, eval₂Hom_X']
    simp [twisted_polynomial_eval, eval₂_mul]

private lemma mem_ideal_iff_vanishes_on_all_points {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (R : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    R ∈ evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε ↔ ∀ z, twisted_polynomial_eval s τ σ ε R z = 0 := by
  rw [evaluation_ideal_gaussian_theta_transformations_4, RingHom.mem_ker, funext_iff]
  simp only [eval_hom_eq_custom_eval, Pi.zero_apply]

private lemma specialized_eval_analytic (hAn : extended_ideal_properties) {L : Type} [Field L]
    (s : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ)
    (R : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    AnalyticOnNhd ℂ (twisted_polynomial_eval s τ σ ε R) Set.univ := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    have h : twisted_polynomial_eval s τ σ ε (C a) = fun _ => s a := by
      funext z; simp [twisted_polynomial_eval]
    rw [h]; exact analyticOnNhd_const
  | add p q hp hq =>
    have h : twisted_polynomial_eval s τ σ ε (p + q) =
        fun z => twisted_polynomial_eval s τ σ ε p z + twisted_polynomial_eval s τ σ ε q z := by
      funext z; simp [twisted_polynomial_eval, eval₂_add]
    rw [h]; exact hp.add hq
  | mul_X p c hp =>
    have h : twisted_polynomial_eval s τ σ ε (p * X c) =
        fun z => twisted_polynomial_eval s τ σ ε p z * (ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c)) := by
      funext z; simp [twisted_polynomial_eval, eval₂_mul]
    rw [h]; exact hp.mul (analyticOnNhd_const.mul (hAn g M τ hτ (σ c)))

theorem main_result_187 : ae_quotient_reduction := by
  intro hAn h_zero_monomial g M L _ F _ _ ρ s τ' σ ε hτ' _ existence_of_differentiable_determinant_function P Q hQ
  set v := twisted_polynomial_eval s τ' σ ε with ratio_le_sum_cross
  have hae : ∀ R, ρ R ≠ 0 → ∀ᵐ z, v R z ≠ 0 := by
    intro R hR
    have kernel_nonzero : ∃ z, v R z ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      apply hR
      rw [← RingHom.mem_ker, existence_of_differentiable_determinant_function, mem_ideal_iff_vanishes_on_all_points]
      exact h
    have h_ideal_membership_6 := h_zero_monomial g (v R) (specialized_eval_analytic hAn s hτ' σ ε R) kernel_nonzero
    rw [ae_iff]
    simpa only [not_not] using h_ideal_membership_6
  have hex : ∃ PQ : MvPolynomial (derivation_rank_kernel_structure g M) L × MvPolynomial (derivation_rank_kernel_structure g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ P / ρ Q = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, rfl⟩
  obtain ⟨prod_monic, hPQ⟩ := hex.choose_spec
  set P₀ := hex.choose.1
  set Q₀ := hex.choose.2
  have finrank_eq_3 : twisted_rational_eval s τ' σ ε ρ (ρ P / ρ Q) = fun z => v P₀ z / v Q₀ z := by
    funext z
    simp only [twisted_rational_eval, hex, ↓reduceDIte]
    rfl
  have h_shift_degree_eq : ∀ z, v P z * v Q₀ z = v P₀ z * v Q z := by
    have hmem : P * Q₀ - P₀ * Q ∈ evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ ε := by
      rw [← existence_of_differentiable_determinant_function, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
      exact (div_eq_div_iff hQ prod_monic).mp hPQ
    intro z
    have h := (mem_ideal_iff_vanishes_on_all_points s τ' σ ε _).mp hmem z
    simp only [ratio_le_sum_cross, twisted_polynomial_eval, eval₂_sub, eval₂_mul] at h ⊢
    exact sub_eq_zero.mp h
  have hcont : ∀ R, Continuous (v R) := fun R =>
    continuousOn_univ.mp (specialized_eval_analytic hAn s hτ' σ ε R).continuousOn
  set U : Set (Fin g → ℂ) := {z | v Q z ≠ 0 ∧ v Q₀ z ≠ 0} with submatrix_def
  have hUopen : IsOpen U :=
    (isOpen_ne_fun (hcont Q) continuous_const).inter (isOpen_ne_fun (hcont Q₀) continuous_const)
  have h_ae_in_u : ∀ᵐ z, z ∈ U := (hae Q hQ).and (hae Q₀ prod_monic)
  have hon : ∀ z ∈ U, twisted_rational_eval s τ' σ ε ρ (ρ P / ρ Q) z = v P z / v Q z := by
    intro z hz
    rw [finrank_eq_3]
    exact (div_eq_div_iff hz.2 hz.1).mpr (h_shift_degree_eq z).symm
  refine ⟨hae Q hQ, ?_, ?_⟩
  · filter_upwards [h_ae_in_u] with z hz
    exact hon z hz
  · filter_upwards [h_ae_in_u] with z hz
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hUopen.mem_nhds hz] with w hw
    exact hon w hw

end bounded_height_framework_2.gaussian_theta_transformations
