import Proofs.seminorm_closure_implications
import Proofs.truncated_valuation_sum
import Proofs.exponential_growth_bounds_3
import Proofs.hahn_series_coefficient
import Proofs.power_series_valuation

noncomputable section

open scoped LaurentSeries
open PowerSeries Finset
open HahnSeries (single)

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds

open truncated_valuation_estimates exponential_growth_bounds hahn_series_coefficient_extraction root_log_height_bound

private theorem le_iterated_ex_hahn_series_coefficients_and_embeddings_3 (k x : ℕ) : x ≤ ex^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ih.trans ?_
    unfold ex
    exact (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by omega) _)

theorem module_main_result : compound_implication_three := by
  intro hS _ R _ ν a s t y z Φ ha map_6 hat h_one_le_nu h_norm_t_le_two hΦ phi_x_none_eq hy hz
  obtain ⟨W, V, hWV, implies_sum_bounds, w_pos_4, h_finite_dim_5⟩ := alg_equiv_power_series_pair hΦ
  have hΦs : graded_automorphism (1 : Rˣ)⁻¹ Φ.symm := (((hS.jacobian_groupoid_props R).2 1).2 Φ hΦ).1
  have h_extra_43 : ∀ m < -(a : ℤ), (single (-(a : ℤ)) (1 : R) : R⸨X⸩).coeff m = 0 := fun m hm => by
    rw [HahnSeries.coeff_single_of_ne hm.ne]
  have hy' := hΦs (-(a : ℤ)) _ h_extra_43
  rw [← phi_x_none_eq, AlgEquiv.symm_apply_apply] at hy'
  obtain ⟨h_exp_le_val, hya⟩ := hy'
  simp only [inv_one, one_zpow, Units.val_one, one_mul] at hya
  set E : PowerSeries R := PowerSeries.mk fun k => y.coeff ((k : ℤ) - a) with h_e_def_2
  have h_y_witness : y = single (-(a : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ R E := by
    ext m
    rw [coeff_single_mul_of_power_series]
    split_ifs with hm
    · rw [h_e_def_2, PowerSeries.coeff_mk]
      congr 1
      omega
    · exact h_exp_le_val m (by omega)
  have alpha_is_integral : single (a : ℤ) 1 * y = HahnSeries.ofPowerSeries ℤ R E := by
    rw [h_y_witness, ← mul_assoc, HahnSeries.single_mul_single]
    simp
  have phi_maps_of_power_series : Φ (HahnSeries.ofPowerSeries ℤ R E) = HahnSeries.ofPowerSeries ℤ R (W ^ a) := by
    rw [← alpha_is_integral, map_mul, w_pos_4 a, phi_x_none_eq, mul_right_comm, HahnSeries.single_mul_single]
    simp
  have heq : ∀ n, coeff n (W ^ a) = coeff n (∑ k ∈ range (n + 1), C (coeff k E) * (X * W) ^ k) := fun n => by
    rw [← coeff_of_alg_equiv_on_power_series hΦ w_pos_4 E n, phi_maps_of_power_series, HahnSeries.ofPowerSeries_apply_coeff]
  have hE : ∀ k, ν (coeff k E) ≤ 2 ^ (s * (s + 1)) * ((2 : ℝ) ^ s) ^ k := by
    intro k
    rw [h_e_def_2, PowerSeries.coeff_mk]
    have h1 := hy.2 (k + s - a)
    have hcast : (((k + s - a : ℕ) : ℤ) - s) = (k : ℤ) - a := by omega
    rw [hcast] at h1
    refine h1.trans ?_
    rw [← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have : k + s - a + 1 ≤ (s + 1) + k := by omega
    calc s * (k + s - a + 1) ≤ s * ((s + 1) + k) := Nat.mul_le_mul_left _ this
      _ = s * (s + 1) + s * k := by ring
  have analytic_approx : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have bounded_integral_power_and_root := seminorm_power_series_approximation_bound ν h_one_le_nu ha hat h_norm_t_le_two analytic_approx (one_le_pow₀ (by norm_num)) analytic_approx implies_sum_bounds hE heq
  set K : ℝ := 32 * a ^ 2 * ((2 : ℝ) ^ s) ^ 2 * 2 ^ (s * (s + 1)) * 2 ^ s with h_k_def_2
  have hK : 0 < K := by positivity
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := trunc_inverse_pow_coeff_bound ν h_one_le_nu (r := 1 / K) (by positivity) hWV implies_sum_bounds bounded_integral_power_and_root
  have hsS : s ≤ ex^[6] s := le_iterated_ex_hahn_series_coefficients_and_embeddings_3 6 s
  have key_bound := (hΦ (-(s : ℤ)) z hz.1).1
  refine ⟨fun n hn => key_bound n (by omega), fun w => ?_⟩
  by_cases hm : (w : ℤ) - (ex^[6] s : ℕ) < -(s : ℤ)
  · rw [key_bound _ hm, map_zero]
    positivity
  replace hm := not_lt.mp hm
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (w : ℤ) - (ex^[6] s : ℕ) = (p : ℤ) - s := ⟨((w : ℤ) - (ex^[6] s : ℕ) + s).toNat, by omega⟩
  have h_submodule_pow_le : p ≤ w := by omega
  rw [coeff_of_alg_equiv_finite_sum hΦ z hz.1 (lt_add_one _), hp]
  have h_coeff_sum_eq : ∑ n ∈ Ico (-(s : ℤ)) ((p : ℤ) - s + 1), z.coeff n * (Φ (single n 1)).coeff ((p : ℤ) - s) =
      ∑ q ∈ range (p + 1), z.coeff ((q : ℤ) - s) * (Φ (single ((q : ℤ) - s) 1)).coeff ((p : ℤ) - s) := by
    symm
    refine Finset.sum_nbij' (fun q : ℕ => (q : ℤ) - s) (fun n => (n + s).toNat) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [mem_range, mem_Ico] at hq ⊢
      omega
    · intro n hn
      simp only [mem_range, mem_Ico] at hn ⊢
      omega
    · intro q _
      simp
    · intro n hn
      simp only [mem_Ico] at hn
      omega
    · intro q _
      rfl
  have log_height_bound : ∀ q ≤ p, ν ((Φ (single ((q : ℤ) - s) 1)).coeff ((p : ℤ) - s)) ≤ 2 ^ (q + s) * K ^ (p - q) := by
    intro q hq
    have house_pow_le_pow_house : ∀ j ≤ q + s, ∀ P : PowerSeries R, (∀ n, ν (coeff n P) ≤ 2 ^ j / (1 / K) ^ n) →
        ν (coeff (p - q) P) ≤ 2 ^ (q + s) * K ^ (p - q) := by
      intro j hj P hP
      refine (hP _).trans ?_
      rw [one_div, inv_pow, div_inv_eq_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    by_cases hqs : s ≤ q
    · have hn : ((q : ℤ) - s) = ((q - s : ℕ) : ℤ) := by omega
      rw [hn, w_pos_4, coeff_single_mul_of_power_series]
      simp only [show ((q - s : ℕ) : ℤ) ≤ (p : ℤ) - s by omega, ↓reduceIte]
      have : (((p : ℤ) - s) - ((q - s : ℕ) : ℤ)).toNat = p - q := by omega
      rw [this]
      exact house_pow_le_pow_house (q - s) (by omega) _ fun n => (homogeneous_poly_eval_bound_galois_valuation_analytic_structure (q - s) n).1
    · have hn : ((q : ℤ) - s) = -((s - q : ℕ) : ℤ) := by omega
      rw [hn, h_finite_dim_5, coeff_single_mul_of_power_series]
      simp only [show -((s - q : ℕ) : ℤ) ≤ (p : ℤ) - s by omega, ↓reduceIte]
      have : (((p : ℤ) - s) - -((s - q : ℕ) : ℤ)).toNat = p - q := by omega
      rw [this]
      exact house_pow_le_pow_house (s - q) (by omega) _ fun n => (homogeneous_poly_eval_bound_galois_valuation_analytic_structure (s - q) n).2
  rw [h_coeff_sum_eq]
  refine (Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _).trans ?_
  refine (Finset.sum_le_sum fun q hq => ?_).trans ((sum_power_bound_real s a p map_6).trans ?_)
  · have hq' : q ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hq)
    refine (map_mul_le_mul ν _ _).trans ?_
    have h1 : ν (z.coeff ((q : ℤ) - s)) ≤ 2 ^ (s * (q + 1)) := hz.2 q
    have h2 := log_height_bound q hq'
    calc ν (z.coeff ((q : ℤ) - s)) * ν ((Φ (single ((q : ℤ) - s) 1)).coeff ((p : ℤ) - s))
        ≤ 2 ^ (s * (q + 1)) * (2 ^ (q + s) * K ^ (p - q)) :=
          mul_le_mul h1 h2 (apply_nonneg _ _) (by positivity)
      _ = _ := by rw [h_k_def_2]; ring
  · exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds
