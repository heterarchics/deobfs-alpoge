import Proofs.hensel_dvr_implications
import Proofs.laurent_series_derivative_5
import Proofs.hensel_lemma_complete_ring

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.power_series_hahn_embedding
open integral_covering_and_lifting

variable {R : Type} [CommRing R]

private lemma hahn_series_aeval_commutes {σ : Type} (u : σ → PowerSeries R) (P : MvPolynomial σ R) :
    HahnSeries.ofPowerSeries ℤ R (aeval u P) = aeval (fun i => HahnSeries.ofPowerSeries ℤ R (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, hahn_algebra_map_single_zero, PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p n hp => simp [map_mul, hp]

private lemma constantCoeff_aeval_commutes {σ : Type} (u : σ → PowerSeries R) (P : MvPolynomial σ R) :
    PowerSeries.constantCoeff (aeval u P) = eval (fun i => PowerSeries.constantCoeff (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p n hp => simp [map_mul, hp]

private lemma hahn_series_of_power_series_neg_coeff_zero_hahn_series_laurent_diophantine_approximation (p : PowerSeries R) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ R p).coeff n = 0 := by
  have := PowerSeries.coeff_coe (f := p) n
  simpa [hn] using this

private lemma hahn_series_of_power_series_zero_coeff_hahn_series_laurent_diophantine_approximation (p : PowerSeries R) :
    (HahnSeries.ofPowerSeries ℤ R p).coeff 0 = PowerSeries.constantCoeff p := by
  have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) p 0
  simpa using this

theorem homogeneous_poly_puiseux_expansion (δ : ℕ) (G : quotient_etale_pderiv_vanishing R) (hG : G.IsHomogeneous δ) (h0 : eval ![0, 1, 0] G = 0)
    (hu : IsUnit (braid_vector G (![0, 1, 0] : Fin 3 → R) 2)) :
    ∃ X ρ, X 0 = HahnSeries.single 1 1 ∧ X 1 = 1 ∧ hensel_lift_data G ![0, 1, 0] X ρ := by
  classical
  set φ := HahnSeries.ofPowerSeries ℤ R with hφ
  let v : Fin 3 → PowerSeries R := ![PowerSeries.X, 1, 0]
  let f := MvPolynomial.aeval (fun j => if j = 2 then Polynomial.X else Polynomial.C (v j)) G
  have h_s_c_ne_zero : ∀ a : PowerSeries R, PowerSeries.constantCoeff a = 0 →
      (fun i => PowerSeries.constantCoeff (Function.update v 2 a i)) = ![0, 1, 0] := by
    intro a ha
    funext j; fin_cases j <;> simp [v, ha]
  have log_height_eq_2 : braid_vector G (![0, 1, 0] : Fin 3 → R) 2 = eval ![0, 1, 0] (pderiv 2 G) := by
    simp [braid_vector]
  have h₁ : f.eval 0 ∈ Ideal.span {(PowerSeries.X : PowerSeries R)} := by
    rw [smooth_approximation_tools_2.hensel_laurent_derivatives.hensel_lemma_complete_ring.aeval_eval_substitute_variable, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff,
      constantCoeff_aeval_commutes, h_s_c_ne_zero 0 (map_zero _), h0]
  have h₂ : IsUnit (f.derivative.eval 0) := by
    rw [smooth_approximation_tools_2.hensel_laurent_derivatives.hensel_lemma_complete_ring.aeval_pderiv_commute, smooth_approximation_tools_2.hensel_laurent_derivatives.hensel_lemma_complete_ring.aeval_eval_substitute_variable, PowerSeries.isUnit_iff_constantCoeff,
      constantCoeff_aeval_commutes, h_s_c_ne_zero 0 (map_zero _), ← log_height_eq_2]
    exact hu
  obtain ⟨a, ha, ha0⟩ := smooth_approximation_tools_2.hensel_laurent_derivatives.hensel_lemma_complete_ring.hensel_lemma_hensel_lemma_complete_ring _ f 0 h₁ h₂
  rw [sub_zero, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at ha0
  rw [Polynomial.IsRoot, smooth_approximation_tools_2.hensel_laurent_derivatives.hensel_lemma_complete_ring.aeval_eval_substitute_variable] at ha
  set u := Function.update v 2 a with hu'
  have hcu := h_s_c_ne_zero a ha0
  have hg2 : IsUnit (aeval u (pderiv 2 G)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_aeval_commutes, hcu, ← log_height_eq_2]
    exact hu
  set X : Fin 3 → R⸨X⸩ := fun i => φ (u i) with hX
  set w : R⸨X⸩ := φ ↑(hg2.unit⁻¹) with hw
  have h_log_height_nonneg_4 : X 0 = HahnSeries.single 1 1 := by
    simp [hX, u, v, hφ, HahnSeries.ofPowerSeries_X]
  have hX1 : X 1 = 1 := by simp [hX, u, v]
  have hGX : aeval X G = 0 := by
    rw [hX, ← hahn_series_aeval_commutes, ha, map_zero]
  have h_g_le_x : ∀ i, aeval X (pderiv i G) = φ (aeval u (pderiv i G)) := fun i => by
    rw [hX, hahn_series_aeval_commutes]
  have h_weight_eq : w * aeval X (pderiv 2 G) = 1 := by
    rw [h_g_le_x, hw, ← map_mul, IsUnit.val_inv_mul, map_one]
  have hD1 : LaurentSeries.hasseDeriv R 1 (HahnSeries.single (1 : ℤ) (1 : R)) = 1 := by
    rw [LaurentSeries.hasseDeriv_single]
    simp
  have hD0 : LaurentSeries.hasseDeriv R 1 (1 : R⸨X⸩) = 0 := by
    rw [← HahnSeries.single_zero_one, LaurentSeries.hasseDeriv_single]
    simp
  have hchain := smooth_approximation_tools_2.hensel_laurent_derivatives.laurent_series_derivative_properties.derivative_aeval_chain_rule X G
  simp only [hGX, map_zero, Fin.sum_univ_three, h_log_height_nonneg_4, hX1, LaurentSeries.derivative_apply, hD1, hD0,
    mul_one, mul_zero, add_zero] at hchain
  have h_congruence := congrArg (aeval X) hG.sum_X_mul_pderiv
  rw [map_nsmul, hGX, smul_zero, map_sum, Fin.sum_univ_three] at h_congruence
  simp only [map_mul, aeval_X, h_log_height_nonneg_4, hX1, one_mul] at h_congruence
  refine ⟨X, -w, h_log_height_nonneg_4, hX1, hGX, fun i => ⟨?_, fun n hn => hahn_series_of_power_series_neg_coeff_zero_hahn_series_laurent_diophantine_approximation _ hn⟩,
    fun n hn => ?_, ?_, ?_⟩
  · rw [hahn_series_of_power_series_zero_coeff_hahn_series_laurent_diophantine_approximation]
    exact congrFun hcu i
  · rw [HahnSeries.coeff_neg, hw, hahn_series_of_power_series_neg_coeff_zero_hahn_series_laurent_diophantine_approximation _ hn, neg_zero]
  · rw [HahnSeries.coeff_neg, hw, hahn_series_of_power_series_zero_coeff_hahn_series_laurent_diophantine_approximation]
    exact ((hg2.unit⁻¹).isUnit.map _).neg
  · funext j
    fin_cases j <;> simp [cross_apply, braid_vector, h_log_height_nonneg_4, hX1, hD0, hD1]
    · linear_combination (-(LaurentSeries.hasseDeriv R 1 (X 2))) * h_weight_eq + (-w) * hchain
    · linear_combination (-(X 2) + HahnSeries.single 1 1 * LaurentSeries.hasseDeriv R 1 (X 2)) * h_weight_eq +
        w * h_congruence + (HahnSeries.single 1 1 * w) * hchain
    · linear_combination (-1 : R⸨X⸩) * h_weight_eq

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.power_series_hahn_embedding
