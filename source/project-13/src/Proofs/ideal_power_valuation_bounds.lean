import Proofs.bounded_element_witt

noncomputable section
namespace bounded_height_framework.independent_pair_structure
open NumberField Module

namespace ideal_power_valuation_bounds

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_value_from_ideal_power (w : FinitePlace F) (x : 𝓞 F) (k : ℕ)
    (h₁ : x ∈ w.maximalIdeal.asIdeal ^ k)
    (h₂ : x ∉ w.maximalIdeal.asIdeal ^ (k + 1)) :
    w (x : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ k)⁻¹ := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact h₂ (Ideal.zero_mem _)
  have hm : multiplicity w.maximalIdeal.asIdeal (Ideal.span {x}) = k := by
    apply multiplicity_eq_of_emultiplicity_eq_some
    rw [emultiplicity_eq_coe, Ideal.dvd_span_singleton, Ideal.dvd_span_singleton]
    exact ⟨h₁, h₂⟩
  have h := FinitePlace.apply_mul_absNorm_pow_eq_one w hx
  rw [hm] at h
  exact eq_inv_of_mul_eq_one_left h

theorem ideal_power_membership_modulo {R : Type} [CommRing R] (P : Ideal R) (k : ℕ) {a b : R} (ha : a ∈ P ^ k)
    (ha' : a ∉ P ^ (k + 1)) (hab : b - a ∈ P ^ (k + 1)) : b ∈ P ^ k ∧ b ∉ P ^ (k + 1) := by
  constructor
  · have h := Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ k) hab) ha
    rwa [sub_add_cancel] at h
  · intro hb
    apply ha'
    have h := Ideal.sub_mem _ hb hab
    rwa [sub_sub_cancel] at h

theorem exists_element_exact_ideal_power_ideal_power_valuation_bounds_3 (w : FinitePlace F) (k : ℕ) :
    ∃ a : 𝓞 F, a ∈ w.maximalIdeal.asIdeal ^ k ∧ a ∉ w.maximalIdeal.asIdeal ^ (k + 1) := by
  have hlt : w.maximalIdeal.asIdeal ^ (k + 1) < w.maximalIdeal.asIdeal ^ k :=
    Ideal.pow_right_strictAnti _ w.maximalIdeal.ne_bot w.maximalIdeal.isPrime.ne_top
        (Nat.lt_succ_self k)
  obtain ⟨a, ha, ha'⟩ := SetLike.exists_of_lt hlt
  exact ⟨a, ha, ha'⟩

theorem abs_norm_ge_two_ramification_finiteness (w : FinitePlace F) : 2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal :=
  NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal

theorem log_discriminant_nonneg_ideal_power_valuation_bounds_3 : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem log_abs_norm_maximal_ideal_pos (w : FinitePlace F) :
    0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
  apply Real.log_pos
  have h := abs_norm_ge_two_ramification_finiteness w
  exact_mod_cast (show 1 < Ideal.absNorm w.maximalIdeal.asIdeal by omega)

theorem ceil_mul_inequalities {x L : ℝ} {A : ℕ} (hA : 0 < A) (hx : 0 < x) (hL : 0 < L) :
    x ≤ A * (⌈x / (A * L)⌉₊ * L) ∧ (L ≤ x → (⌈x / (A * L)⌉₊ + 1) * L ≤ 3 * x) ∧
      (2 ≤ ⌈x / (A * L)⌉₊ → ⌈x / (A * L)⌉₊ * L ≤ 2 * x / A) := by
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have a_jl_decomposition : 0 < (A : ℝ) * L := by positivity
  have hle := Nat.le_ceil (x / (A * L))
  have hlt := Nat.ceil_lt_add_one (div_nonneg hx.le a_jl_decomposition.le)
  set k : ℕ := ⌈x / (A * L)⌉₊
  have hq : x / (A * L) * L = x / A := by field_simp
  refine ⟨?_, fun l_x_prime_eq => ?_, fun hk => ?_⟩
  · rw [div_le_iff₀ a_jl_decomposition] at hle
    nlinarith
  · have h1 : (k : ℝ) * L < x / A * 1 + L := by nlinarith
    have h2 : x / A ≤ x := div_le_self hx.le hA'
    nlinarith
  · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : (k : ℝ) ≤ 2 * (x / (A * L)) := by linarith
    have h2 : (k : ℝ) * L ≤ 2 * (x / (A * L)) * L := mul_le_mul_of_nonneg_right h1 hL.le
    rw [mul_assoc, hq] at h2
    rwa [mul_div_assoc]

end ideal_power_valuation_bounds

end bounded_height_framework.independent_pair_structure
