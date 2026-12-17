module
public import Proofs.modular_invariant_axioms

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma period_pair_omega1_eq_one (τ : ℍ) : (period_pair_from_tau τ).ω₁ = 1 := rfl

private lemma period_pair_omega2_eq_tau (τ : ℍ) : (period_pair_from_tau τ).ω₂ = τ := rfl

private lemma lattice_closed_under_alpha {L : PeriodPair} {α : ℂ} (h₁ : α * L.ω₁ ∈ L.lattice)
    (h₂ : α * L.ω₂ ∈ L.lattice) {ω : ℂ} (hω : ω ∈ L.lattice) : α * ω ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
  have e : α * (m * L.ω₁ + n * L.ω₂) = m • (α * L.ω₁) + n • (α * L.ω₂) := by
    simp only [zsmul_eq_mul]; ring
  rw [e]
  exact add_mem (Submodule.smul_mem _ m h₁) (Submodule.smul_mem _ n h₂)

private lemma G_function_invariance_under_unit_scaling {L : PeriodPair} {α β : ℂ} (hαβ : α * β = 1)
    (hα : ∀ ω ∈ L.lattice, α * ω ∈ L.lattice) (hβ : ∀ ω ∈ L.lattice, β * ω ∈ L.lattice)
    (n : ℕ) : L.G n = (α ^ n)⁻¹ * L.G n := by
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨α * l, hα l l.2⟩
      invFun := fun l => ⟨β * l, hβ l l.2⟩
      left_inv := fun l => Subtype.ext (by
        change β * (α * l) = l
        rw [← mul_assoc, mul_comm β, hαβ, one_mul])
      right_inv := fun l => Subtype.ext (by
        change α * (β * l) = l
        rw [← mul_assoc, hαβ, one_mul]) }
  calc L.G n = ∑' l : L.lattice, (((e l : L.lattice) : ℂ) ^ n)⁻¹ :=
        (e.tsum_eq fun l : L.lattice => ((l : ℂ) ^ n)⁻¹).symm
    _ = ∑' l : L.lattice, (α ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹ := by
        refine tsum_congr fun l => ?_
        change ((α * l) ^ n)⁻¹ = _
        rw [mul_pow, mul_inv]
    _ = (α ^ n)⁻¹ * L.G n := tsum_mul_left

private noncomputable def omega_cubic_root_of_unity : ℍ :=
  ⟨⟨-1 / 2, Real.sqrt 3 / 2⟩, by
    change 0 < Real.sqrt 3 / 2
    positivity⟩

private lemma omega_cubic_root_complex_value : (omega_cubic_root_of_unity : ℂ) = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := rfl

private lemma omega_cubic_root_quadratic_relation : (omega_cubic_root_of_unity : ℂ) ^ 2 = -1 - omega_cubic_root_of_unity := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [omega_cubic_root_complex_value, pow_two]
    linear_combination (-1 / 4 : ℝ) * h3
  · simp [omega_cubic_root_complex_value, pow_two]
    ring

private lemma cubic_root_preserves_lattice :
    ∀ ω ∈ (period_pair_from_tau omega_cubic_root_of_unity).lattice,
      (omega_cubic_root_of_unity : ℂ) * ω ∈ (period_pair_from_tau omega_cubic_root_of_unity).lattice := fun _ hω =>
  lattice_closed_under_alpha
    (PeriodPair.mem_lattice.2 ⟨0, 1, by simp [period_pair_omega1_eq_one, period_pair_omega2_eq_tau]⟩)
    (PeriodPair.mem_lattice.2 ⟨-1, -1, by
      rw [period_pair_omega1_eq_one, period_pair_omega2_eq_tau]; push_cast
      linear_combination (-1 : ℂ) * omega_cubic_root_quadratic_relation⟩) hω

private lemma G4_vanishes_at_cubic_root : (period_pair_from_tau omega_cubic_root_of_unity).G 4 = 0 := by
  set ρ : ℂ := (omega_cubic_root_of_unity : ℂ) with h_rho_def_2
  have hρ : ρ ^ 2 = -1 - ρ := omega_cubic_root_quadratic_relation
  have hβ : ∀ ω ∈ (period_pair_from_tau omega_cubic_root_of_unity).lattice,
      (-1 - ρ) * ω ∈ (period_pair_from_tau omega_cubic_root_of_unity).lattice := fun _ hω =>
    lattice_closed_under_alpha
      (PeriodPair.mem_lattice.2 ⟨-1, -1, by rw [period_pair_omega1_eq_one, period_pair_omega2_eq_tau]; push_cast; ring⟩)
      (PeriodPair.mem_lattice.2 ⟨1, 0, by
        rw [period_pair_omega1_eq_one, period_pair_omega2_eq_tau]; push_cast
        linear_combination hρ⟩) hω
  have h := G_function_invariance_under_unit_scaling (α := ρ) (by linear_combination (-1 : ℂ) * hρ)
    cubic_root_preserves_lattice hβ 4
  rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ omega_cubic_root_of_unity.ne_zero)] at h
  have h1 : ρ - 1 ≠ 0 := by
    intro h0
    have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h0
    simp [h_rho_def_2, omega_cubic_root_complex_value] at hasFDeriv_im_of_hasDerivAt
  have h2 : (ρ - 1) * (period_pair_from_tau omega_cubic_root_of_unity).G 4 = 0 := by
    linear_combination h - (ρ ^ 2 - ρ) * (period_pair_from_tau omega_cubic_root_of_unity).G 4 * hρ
  exact (mul_eq_zero.1 h2).resolve_left h1

private lemma imaginary_unit_preserves_gaussian_lattice :
    ∀ ω ∈ (period_pair_from_tau UpperHalfPlane.I).lattice,
      Complex.I * ω ∈ (period_pair_from_tau UpperHalfPlane.I).lattice := fun _ hω =>
  lattice_closed_under_alpha
    (PeriodPair.mem_lattice.2 ⟨0, 1, by simp [period_pair_omega1_eq_one, period_pair_omega2_eq_tau]⟩)
    (PeriodPair.mem_lattice.2 ⟨-1, 0, by simp [period_pair_omega1_eq_one, period_pair_omega2_eq_tau]⟩) hω

private lemma G6_vanishes_at_i : (period_pair_from_tau UpperHalfPlane.I).G 6 = 0 := by
  have hβ : ∀ ω ∈ (period_pair_from_tau UpperHalfPlane.I).lattice,
      (-Complex.I) * ω ∈ (period_pair_from_tau UpperHalfPlane.I).lattice := fun _ hω =>
    lattice_closed_under_alpha
      (PeriodPair.mem_lattice.2 ⟨0, -1, by simp [period_pair_omega1_eq_one, period_pair_omega2_eq_tau]⟩)
      (PeriodPair.mem_lattice.2 ⟨1, 0, by simp [period_pair_omega1_eq_one, period_pair_omega2_eq_tau]⟩) hω
  have h := G_function_invariance_under_unit_scaling (α := Complex.I) (by simp) imaginary_unit_preserves_gaussian_lattice hβ 6
  rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ Complex.I_ne_zero)] at h
  linear_combination (-1 / 2 : ℂ) * h + (1 / 2 : ℂ) * (period_pair_from_tau UpperHalfPlane.I).G 6 *
    (Complex.I ^ 4 - Complex.I ^ 2 + 1) * Complex.I_sq

private lemma mobius_denominator_nonzero_valuation_height_bounds_5_3 (g : SL(2, ℤ)) (τ : ℍ) : (g 1 0 : ℂ) * τ + g 1 1 ≠ 0 := by
  have det_bound_divisibility : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  intro h0
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h0
  have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re h0
  simp [τ.im_ne_zero] at hasFDeriv_im_of_hasDerivAt hasFDeriv_re_of_hasDerivAt
  simp [hasFDeriv_im_of_hasDerivAt] at hasFDeriv_re_of_hasDerivAt
  rw [hasFDeriv_im_of_hasDerivAt, hasFDeriv_re_of_hasDerivAt] at det_bound_divisibility
  simp at det_bound_divisibility

private lemma sl2_action_as_mobius_transform (g : SL(2, ℤ)) (τ : ℍ) :
    ((g • τ : ℍ) : ℂ) = ((g 0 0 : ℂ) * τ + g 0 1) / ((g 1 0 : ℂ) * τ + g 1 1) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp

private lemma lattice_scaling_under_sl2_action (g : SL(2, ℤ)) (τ : ℍ) (x : ℂ) :
    x ∈ (period_pair_from_tau (g • τ)).lattice ↔
      ((g 1 0 : ℂ) * τ + g 1 1) * x ∈ (period_pair_from_tau τ).lattice := by
  have det_bound_divisibility : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact g.det_coe
    exact_mod_cast h
  have hμ := mobius_denominator_nonzero_valuation_height_bounds_5_3 g τ
  have h_mem_graded_ideal := sl2_action_as_mobius_transform g τ
  simp only [PeriodPair.mem_lattice, period_pair_omega1_eq_one, period_pair_omega2_eq_tau, h_mem_graded_ideal]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m * g 1 1 + n * g 0 1, m * g 1 0 + n * g 0 0, ?_⟩
    push_cast
    field_simp
    ring
  · rintro ⟨m, n, h⟩
    refine ⟨m * g 0 0 - n * g 0 1, n * g 1 1 - m * g 1 0, ?_⟩
    have hx : x = (m * 1 + n * (τ : ℂ)) / ((g 1 0 : ℂ) * τ + g 1 1) := by
      rw [h]; field_simp
    rw [hx]
    push_cast
    field_simp
    linear_combination (m + n * (τ : ℂ)) * det_bound_divisibility

private lemma orbit_of_tau_not_i (g : SL(2, ℤ)) : g • omega_cubic_root_of_unity ≠ UpperHalfPlane.I := by
  intro hg
  have det_bound_divisibility : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  have h := congrArg (fun z : ℍ => (z : ℂ)) hg
  simp only [sl2_action_as_mobius_transform, UpperHalfPlane.coe_I] at h
  rw [div_eq_iff (mobius_denominator_nonzero_valuation_height_bounds_5_3 g omega_cubic_root_of_unity)] at h
  have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re h
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h
  simp [omega_cubic_root_complex_value] at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
  have hirr := (irrational_iff_ne_rational _).1 (by simpa using Nat.prime_three.irrational_sqrt)
  have hc : g 1 0 = 0 := by
    by_contra hc
    apply hirr (g 0 0 - 2 * g 0 1) (g 1 0) hc
    field_simp
    push_cast
    linarith
  have ha : g 0 0 = 0 := by
    by_contra ha
    apply hirr (2 * g 1 1 - g 1 0) (g 0 0) ha
    field_simp
    push_cast
    linarith
  rw [ha, hc] at det_bound_divisibility
  simp at det_bound_divisibility

private lemma j_invariant_at_special_point_zero (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) : modular_j_invariant_ratio omega_cubic_root_of_unity = 0 := by
  rw [← left_kernel_of_one_minus_eps, j_invariant_ratio, eisenstein_g2_scaled, PeriodPair.g₂, G4_vanishes_at_cubic_root]
  simp

private lemma equals_1728 (hF : j_invariant_surjective_equiv) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) : modular_j_invariant_ratio UpperHalfPlane.I = 1728 := by
  have c6_ne_zero_2 : eisenstein_g3_scaled UpperHalfPlane.I = 0 := by
    rw [eisenstein_g3_scaled, PeriodPair.g₃, G6_vanishes_at_i]
    simp
  by_cases hc₄ : eisenstein_g2_scaled UpperHalfPlane.I = 0
  · exfalso
    have h0 : modular_j_invariant_ratio omega_cubic_root_of_unity = modular_j_invariant_ratio UpperHalfPlane.I := by
      rw [j_invariant_at_special_point_zero left_kernel_of_one_minus_eps, ← left_kernel_of_one_minus_eps, j_invariant_ratio, hc₄]
      simp
    obtain ⟨g, hg⟩ := (hF.2 omega_cubic_root_of_unity UpperHalfPlane.I).1 h0
    exact orbit_of_tau_not_i g hg
  · rw [← left_kernel_of_one_minus_eps, j_invariant_ratio, discriminant_j_invariant, c6_ne_zero_2]
    field_simp
    ring

theorem complex_multiplication_from_special_j (hF : j_invariant_surjective_equiv) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (τ : ℍ)
    (hj : modular_j_invariant_ratio τ = 0 ∨ modular_j_invariant_ratio τ = 1728) :
    ∃ α : ℂ, (∀ ω ∈ (period_pair_from_tau τ).lattice, α * ω ∈ (period_pair_from_tau τ).lattice) ∧ ∀ n : ℤ, α ≠ n := by
  obtain ⟨τ₀, α, h_tau0_nonneg, hα, alpha_n_bound⟩ : ∃ τ₀ : ℍ, ∃ α : ℂ, modular_j_invariant_ratio τ₀ = modular_j_invariant_ratio τ ∧
      (∀ ω ∈ (period_pair_from_tau τ₀).lattice, α * ω ∈ (period_pair_from_tau τ₀).lattice) ∧ ∀ n : ℤ, α ≠ n := by
    rcases hj with h | h
    · refine ⟨omega_cubic_root_of_unity, omega_cubic_root_of_unity, by rw [j_invariant_at_special_point_zero left_kernel_of_one_minus_eps, h],
        cubic_root_preserves_lattice, fun n hn => ?_⟩
      have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im hn
      simp [omega_cubic_root_complex_value] at hasFDeriv_im_of_hasDerivAt
    · refine ⟨UpperHalfPlane.I, Complex.I, by rw [equals_1728 hF left_kernel_of_one_minus_eps, h], imaginary_unit_preserves_gaussian_lattice, fun n hn => ?_⟩
      simpa using congrArg Complex.im hn
  obtain ⟨g, rfl⟩ := (hF.2 τ₀ τ).1 h_tau0_nonneg
  refine ⟨α, fun ω hω => ?_, alpha_n_bound⟩
  rw [lattice_scaling_under_sl2_action] at hω ⊢
  rw [mul_left_comm]
  exact hα _ hω

end valuation_height_bounds_4
