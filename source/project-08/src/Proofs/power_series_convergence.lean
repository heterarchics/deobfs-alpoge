module
public import Proofs.theta_series_modular_lift

public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 PowerSeries Function.Periodic Real

namespace power_series_convergence

def power_series_converges_to_power_series_convergence (P : PowerSeries ℤ) (q x : ℂ) : Prop :=
  Summable (fun m => ‖((coeff m P : ℤ) : ℂ) * q ^ m‖) ∧ HasSum (fun m => ((coeff m P : ℤ) : ℂ) * q ^ m) x

theorem monomial_converges_to_power (r : ℕ) (q : ℂ) : power_series_converges_to_power_series_convergence (X ^ r) q (q ^ r) := by
  have h : HasSum (fun m => ((coeff m (X ^ r : PowerSeries ℤ) : ℤ) : ℂ) * q ^ m) (q ^ r) := by
    convert hasSum_single (f := fun m => ((coeff m (X ^ r : PowerSeries ℤ) : ℤ) : ℂ) * q ^ m) r
      (fun m hm => by simp [coeff_X_pow, hm]) using 1
    simp [coeff_X_pow]
  refine ⟨?_, h⟩
  exact (hasSum_single (f := fun m => ‖((coeff m (X ^ r : PowerSeries ℤ) : ℤ) : ℂ) * q ^ m‖) r
    (fun m hm => by simp [coeff_X_pow, hm])).summable

theorem power_series_converges_to_power_series_convergence.mul {P Q : PowerSeries ℤ} {q x y : ℂ} (hP : power_series_converges_to_power_series_convergence P q x) (hQ : power_series_converges_to_power_series_convergence Q q y) :
    power_series_converges_to_power_series_convergence (P * Q) q (x * y) := by
  have key : (fun m => ((coeff m (P * Q) : ℤ) : ℂ) * q ^ m) = fun m =>
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m, (((coeff kl.1 P : ℤ) : ℂ) * q ^ kl.1) * (((coeff kl.2 Q : ℤ) : ℂ) * q ^ kl.2) := by
    funext m
    rw [coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl exists_compatible_beta => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at exists_compatible_beta
    rw [← exists_compatible_beta, pow_add]
    push_cast
    ring
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hP.1 hQ.1
  refine ⟨(summable_congr fun m => congrArg norm (congrFun key m)).mpr hs, ?_⟩
  rw [key]
  convert hs.of_norm.hasSum using 1
  rw [← hP.2.tsum_eq, ← hQ.2.tsum_eq]
  exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP.1 hQ.1

theorem power_series_converges_to_power_series_convergence.pow {P : PowerSeries ℤ} {q x : ℂ} (hP : power_series_converges_to_power_series_convergence P q x) (s : ℕ) :
    power_series_converges_to_power_series_convergence (P ^ s) q (x ^ s) := by
  induction s with
  | zero => simpa using monomial_converges_to_power 0 q
  | succ s ih => simpa [pow_succ] using ih.mul hP

noncomputable def power_series_divide_coeff (p : ℕ) (P : PowerSeries ℤ) : PowerSeries ℤ :=
  mk fun m => if p ∣ m then coeff (m / p) P else 0

theorem power_series_converges_to_power_series_convergence.divide_coeff_convergence {P : PowerSeries ℤ} {p : ℕ} (hp : 0 < p) {q x : ℂ}
    (hP : power_series_converges_to_power_series_convergence P (q ^ p) x) : power_series_converges_to_power_series_convergence (power_series_divide_coeff p P) q x := by
  have hinj : Function.Injective (fun k : ℕ => p * k) := fun a b h => by
    simpa [hp.ne'] using h
  have hcomp : (fun m => ((coeff m (power_series_divide_coeff p P) : ℤ) : ℂ) * q ^ m) ∘ (fun k : ℕ => p * k) =
      fun k => ((coeff k P : ℤ) : ℂ) * (q ^ p) ^ k := by
    funext k
    simp [power_series_convergence.power_series_divide_coeff, coeff_mk, hp.ne', pow_mul]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ m ∉ Set.range (fun k : ℕ => p * k),
      ((coeff m (power_series_divide_coeff p P) : ℤ) : ℂ) * q ^ m = 0 := by
    intro m hm
    have : ¬ p ∣ m := fun ⟨k, hk⟩ => hm ⟨k, hk.symm⟩
    simp [power_series_convergence.power_series_divide_coeff, coeff_mk, this]
  refine ⟨?_, ?_⟩
  · rw [← hinj.summable_iff (fun m hm => by simp [house_zero_eq_zero_house_function_and_theta_polynomials m hm])]
    have : (fun m => ‖((coeff m (power_series_divide_coeff p P) : ℤ) : ℂ) * q ^ m‖) ∘ (fun k : ℕ => p * k) =
        fun k => ‖((coeff k P : ℤ) : ℂ) * (q ^ p) ^ k‖ := by
      funext k
      exact congrArg norm (congrFun hcomp k)
    rw [this]
    exact hP.1
  · rw [← hinj.hasSum_iff house_zero_eq_zero_house_function_and_theta_polynomials, hcomp]
    exact hP.2

theorem congruence_condition_divisibility {p n s k : ℕ} (h : is_admissible_triple_valuation_height_bounds_5 p n s k) : 24 ∣ n + s * p := by
  rcases h with ⟨hn, z_sub_x_ne_zero, ⟨h3, rfl, -⟩ | ⟨h3, rfl, -⟩⟩ <;> omega

end power_series_convergence

open power_series_convergence in
theorem derived_result_from_hypotheses (boolean_component_weight : q_expansion_exists) (he : pentagonal_number_series) :
    two_q_expansions_exist := by
  intro p n s k _ κ hp ht hκ x
  obtain ⟨b, hb, corollary_Q⟩ := boolean_component_weight p n κ hp ht.1 hκ x
  obtain ⟨c, -, hc⟩ := he
  obtain ⟨r, hr⟩ := congruence_condition_divisibility ht
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨fun m => coeff m (X ^ r * PowerSeries.mk b * power_series_divide_coeff p (PowerSeries.mk c ^ s)), b, fun τ => ⟨?_, (hb τ).2⟩, corollary_Q⟩
  have h_map_algebra : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have h1 : qParam 1 (τ : ℂ) = qParam p (τ : ℂ) ^ p := by
    simp only [qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hE : power_series_converges_to_power_series_convergence (PowerSeries.mk c) (qParam p (τ : ℂ) ^ p) (∏' m : ℕ, (1 - qParam 1 (τ : ℂ) ^ (m + 1))) := by
    rw [← h1]
    simpa [power_series_converges_to_power_series_convergence, coeff_mk] using hc _ (norm_qParam_lt_one one_pos τ.im_pos)
  have hB : power_series_converges_to_power_series_convergence (PowerSeries.mk b) (qParam p (τ : ℂ)) (theta_series_mod_p κ τ x / qParam (24 * p) τ ^ n) := by
    simpa [power_series_converges_to_power_series_convergence, coeff_mk] using hb τ
  have cubic_diophantine_bound_for_helper_fn := ((monomial_converges_to_power r _).mul hB).mul ((hE.pow s).divide_coeff_convergence hp0)
  convert cubic_diophantine_bound_for_helper_fn.2 using 1
  have hq : qParam p (τ : ℂ) ^ r = qParam (24 * p) (τ : ℂ) ^ n * qParam 24 (τ : ℂ) ^ s := by
    simp only [qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have : ((n : ℂ) + s * p) = 24 * r := by exact_mod_cast hr
    push_cast
    field_simp
    linear_combination (-(τ : ℂ)) * this
  have hQ : qParam (24 * p) (τ : ℂ) ^ n ≠ 0 := pow_ne_zero _ (qParam_ne_zero _)
  rw [eta_power_theta_series, ModularForm.eta, hq]
  field_simp
  ring

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
