module
public import Proofs.derivation_power_series_valuation
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.Data.Int.WithZero
public import Mathlib.Data.Finsupp.Interval

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_power_series_derivations
open scoped WithZero

variable {L : Type} [Field L] {g : ℕ} (v : Valuation L ℤᵐ⁰) (q : ℤᵐ⁰)

def coeff_bounded_by_q_pow (F : MvPowerSeries (Fin g) L) : Prop := ∀ α, v (MvPowerSeries.coeff α F) ≤ q ^ α.degree

variable {v q}

theorem valuation_max_attained_valuation_power_series_derivations.unique_2 {F : MvPowerSeries (Fin g) L} {a b : ℤᵐ⁰} (ha : valuation_max_attained_valuation_power_series_derivations v F a)
    (hb : valuation_max_attained_valuation_power_series_derivations v F b) : a = b := by
  obtain ⟨α, hα⟩ := ha.2
  obtain ⟨β, hβ⟩ := hb.2
  exact le_antisymm (hα ▸ hb.1 α) (hβ ▸ ha.1 β)

theorem valuation_max_attained_valuation_power_series_derivations.lift_eq_zero_iff {F : MvPowerSeries (Fin g) L} {a : ℤᵐ⁰} (ha : valuation_max_attained_valuation_power_series_derivations v F a) :
    a = 0 ↔ F = 0 := by
  constructor
  · rintro rfl
    exact MvPowerSeries.ext fun n => by simpa using le_antisymm (ha.1 n) zero_le'
  · rintro rfl
    obtain ⟨α, hα⟩ := ha.2
    simpa using hα.symm

theorem valuation_zero_of_zero_valuation_power_series_derivations : valuation_max_attained_valuation_power_series_derivations v (0 : MvPowerSeries (Fin g) L) 0 :=
  ⟨fun β => by simp, 0, by simp⟩

theorem valuation_one_of_one : valuation_max_attained_valuation_power_series_derivations v (1 : MvPowerSeries (Fin g) L) 1 := by
  classical
  refine ⟨fun β => ?_, 0, by simp [MvPowerSeries.coeff_one]⟩
  rw [MvPowerSeries.coeff_one]
  split_ifs <;> simp

theorem valuation_mul_const {F : MvPowerSeries (Fin g) L} {a : ℤᵐ⁰} (ha : valuation_max_attained_valuation_power_series_derivations v F a) (c : L) :
    valuation_max_attained_valuation_power_series_derivations v (MvPowerSeries.C c * F) (v c * a) := by
  refine ⟨fun β => ?_, ?_⟩
  · rw [MvPowerSeries.coeff_C_mul, map_mul]
    exact mul_le_mul' le_rfl (ha.1 β)
  · obtain ⟨α, hα⟩ := ha.2
    exact ⟨α, by rw [MvPowerSeries.coeff_C_mul, map_mul, hα]⟩

theorem exists_valuation_exponent (hq : q < 1) {F : MvPowerSeries (Fin g) L} (hF : coeff_bounded_by_q_pow v q F) :
    ∃ a, valuation_max_attained_valuation_power_series_derivations v F a := by
  by_cases h0 : F = 0
  · exact ⟨0, h0 ▸ valuation_zero_of_zero_valuation_power_series_derivations⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α, MvPowerSeries.coeff α F ≠ 0 := by
    by_contra! h
    exact h0 (MvPowerSeries.ext fun n => by simp [h n])
  have hc : v (MvPowerSeries.coeff α₀ F) ≠ 0 := (Valuation.ne_zero_iff v).2 hα₀
  obtain ⟨N, hN⟩ := exists_pow_lt₀ hq (Units.mk0 _ hc)
  let S : Finset (Fin g →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N)
  have h_j_bound_4 : ∀ β ∉ S, v (MvPowerSeries.coeff β F) < v (MvPowerSeries.coeff α₀ F) := by
    intro β hβ
    have total_coeff_degree : N ≤ β.degree := by
      simp only [S, Finset.mem_Iic, Finsupp.le_def, not_forall, not_le] at hβ
      obtain ⟨j, hj⟩ := hβ
      rw [Finsupp.degree_eq_sum]
      exact (le_of_lt (by simpa using hj)).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j))
    calc v (MvPowerSeries.coeff β F) ≤ q ^ β.degree := hF β
      _ ≤ q ^ N := pow_le_pow_right_of_le_one' hq.le total_coeff_degree
      _ < _ := by simpa using hN
  have h_alpha_in_s : α₀ ∈ S := by
    by_contra h
    exact lt_irrefl _ (h_j_bound_4 α₀ h)
  obtain ⟨α₁, h_alpha_max, hmax⟩ := Finset.exists_max_image S (fun β => v (MvPowerSeries.coeff β F)) ⟨α₀, h_alpha_in_s⟩
  refine ⟨v (MvPowerSeries.coeff α₁ F), fun β => ?_, α₁, rfl⟩
  by_cases hβ : β ∈ S
  · exact hmax β hβ
  · exact (h_j_bound_4 β hβ).le.trans (hmax α₀ h_alpha_in_s)

open Classical in
variable (v) in
def holds_valuation_approximation_3 (F : MvPowerSeries (Fin g) L) : ℤᵐ⁰ :=
  if h : ∃ a, valuation_max_attained_valuation_power_series_derivations v F a then h.choose else 0

theorem valuation_max_attained_valuation_power_series_derivations.valuation_exponent_eq {F : MvPowerSeries (Fin g) L} {a : ℤᵐ⁰} (ha : valuation_max_attained_valuation_power_series_derivations v F a) :
    holds_valuation_approximation_3 v F = a := by
  have h : ∃ a, valuation_max_attained_valuation_power_series_derivations v F a := ⟨a, ha⟩
  rw [holds_valuation_approximation_3, dif_pos h]
  exact h.choose_spec.unique_2 ha

theorem valuation_exponent_valid (hq : q < 1) {F : MvPowerSeries (Fin g) L} (hF : coeff_bounded_by_q_pow v q F) :
    valuation_max_attained_valuation_power_series_derivations v F (holds_valuation_approximation_3 v F) := by
  obtain ⟨a, ha⟩ := exists_valuation_exponent hq hF
  rwa [ha.valuation_exponent_eq]

variable {A : Type} [CommRing A] (τ : A →+* MvPowerSeries (Fin g) L)

def valuation_from_power_series (hq : q < 1) (hτ : ∀ r, coeff_bounded_by_q_pow v q (τ r)) (hG : valuation_multiplicative_valuation_power_series_derivations) : Valuation A ℤᵐ⁰ where
  toFun r := holds_valuation_approximation_3 v (τ r)
  map_zero' := by rw [map_zero]; exact valuation_zero_of_zero_valuation_power_series_derivations.valuation_exponent_eq
  map_one' := by rw [map_one]; exact valuation_one_of_one.valuation_exponent_eq
  map_mul' r s := by
    rw [map_mul]
    exact (hG L ℤᵐ⁰ g v _ _ _ _ (valuation_exponent_valid hq (hτ r))
      (valuation_exponent_valid hq (hτ s))).valuation_exponent_eq
  map_add_le_max' r s := by
    obtain ⟨α, hα⟩ := (valuation_exponent_valid hq (hτ (r + s))).2
    show holds_valuation_approximation_3 v (τ (r + s)) ≤ max (holds_valuation_approximation_3 v (τ r)) (holds_valuation_approximation_3 v (τ s))
    rw [← hα, map_add, map_add]
    exact (v.map_add _ _).trans (max_le_max ((valuation_exponent_valid hq (hτ r)).1 α)
      ((valuation_exponent_valid hq (hτ s)).1 α))

theorem valuation_from_power_series_apply (hq : q < 1) (hτ : ∀ r, coeff_bounded_by_q_pow v q (τ r)) (hG : valuation_multiplicative_valuation_power_series_derivations) (r : A) :
    valuation_from_power_series τ hq hτ hG r = holds_valuation_approximation_3 v (τ r) := rfl

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_power_series_derivations
