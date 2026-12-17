import Proofs.hensel_dvr_implications

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.nonneg_hahn_subalgebra

variable {R : Type} [CommRing R]

def hahn_series_nonneg_subalgebra (R : Type) [CommRing R] : Subalgebra R R⸨X⸩ where
  toSubsemiring := (HahnSeries.ofPowerSeries ℤ R).rangeS
  algebraMap_mem' r := ⟨PowerSeries.C r, by
    rw [integral_covering_and_lifting.hahn_algebra_map_single_zero, HahnSeries.ofPowerSeries_C]; rfl⟩

theorem mem_hahn_nonneg_iff_coeff {y : R⸨X⸩} : y ∈ hahn_series_nonneg_subalgebra R ↔ ∀ n < 0, y.coeff n = 0 := by
  constructor
  · rintro ⟨p, rfl⟩ n hn
    simp [PowerSeries.coeff_coe, hn]
  · intro hy
    refine ⟨PowerSeries.mk fun m => y.coeff m, ?_⟩
    ext n
    rw [PowerSeries.coeff_coe]
    split_ifs with h
    · exact (hy n h).symm
    · rw [PowerSeries.coeff_mk]
      congr 1
      omega

private lemma coeff_zero_of_power_series_coe (p : PowerSeries R) : ((p : PowerSeries R) : R⸨X⸩).coeff 0 = PowerSeries.constantCoeff p := by
  simp [PowerSeries.coeff_coe]

private lemma exists_power_series_eq_of_mem {y : R⸨X⸩} (hy : y ∈ hahn_series_nonneg_subalgebra R) : ∃ p : PowerSeries R, (p : R⸨X⸩) = y := hy

theorem coeff_zero_mul_of_mem {x y : R⸨X⸩} (hx : x ∈ hahn_series_nonneg_subalgebra R) (hy : y ∈ hahn_series_nonneg_subalgebra R) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  obtain ⟨p, rfl⟩ := exists_power_series_eq_of_mem hx
  obtain ⟨q, rfl⟩ := exists_power_series_eq_of_mem hy
  rw [← PowerSeries.coe_mul, coeff_zero_of_power_series_coe, coeff_zero_of_power_series_coe, coeff_zero_of_power_series_coe, map_mul]

private lemma aeval_coe_power_series_comm {σ : Type} (P : MvPolynomial σ R) (p : σ → PowerSeries R) :
    aeval (fun i => ((p i : PowerSeries R) : R⸨X⸩)) P = ((aeval p P : PowerSeries R) : R⸨X⸩) := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left]
  rfl

private lemma exists_power_series_family_of_mem {σ : Type} {v : σ → R⸨X⸩} (frame_derivative_formula : ∀ i, v i ∈ hahn_series_nonneg_subalgebra R) :
    ∃ p : σ → PowerSeries R, (fun i => ((p i : PowerSeries R) : R⸨X⸩)) = v := by
  choose p hp using fun i => exists_power_series_eq_of_mem (frame_derivative_formula i)
  exact ⟨p, funext hp⟩

theorem aeval_mem_of_mem_nonneg_hahn_subalgebra {σ : Type} (P : MvPolynomial σ R) (v : σ → R⸨X⸩)
    (frame_derivative_formula : ∀ i, v i ∈ hahn_series_nonneg_subalgebra R) : aeval v P ∈ hahn_series_nonneg_subalgebra R := by
  obtain ⟨p, rfl⟩ := exists_power_series_family_of_mem frame_derivative_formula
  rw [aeval_coe_power_series_comm]
  exact ⟨_, rfl⟩

theorem coeff_zero_aeval_eq_eval_nonneg_hahn_subalgebra {σ : Type} (P : MvPolynomial σ R) (v : σ → R⸨X⸩)
    (frame_derivative_formula : ∀ i, v i ∈ hahn_series_nonneg_subalgebra R) : (aeval v P).coeff 0 = eval (fun i => (v i).coeff 0) P := by
  obtain ⟨p, rfl⟩ := exists_power_series_family_of_mem frame_derivative_formula
  simp only [aeval_coe_power_series_comm, coeff_zero_of_power_series_coe]
  rw [aeval_def, MvPolynomial.eval₂_comp_left, eval]
  have h : PowerSeries.constantCoeff.comp (algebraMap R (PowerSeries R)) = RingHom.id R :=
    RingHom.ext fun r => by simp
  rw [h]
  rfl

theorem is_unit_of_coeff_zero_unit {y : R⸨X⸩} (hy : y ∈ hahn_series_nonneg_subalgebra R)
    (h : IsUnit (y.coeff 0)) : ∃ z ∈ hahn_series_nonneg_subalgebra R, y * z = 1 := by
  obtain ⟨p, rfl⟩ := exists_power_series_eq_of_mem hy
  rw [coeff_zero_of_power_series_coe] at h
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr h
  refine ⟨((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R), ⟨_, rfl⟩, ?_⟩
  rw [← PowerSeries.coe_mul, ← hu, Units.mul_inv, map_one]

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.nonneg_hahn_subalgebra
