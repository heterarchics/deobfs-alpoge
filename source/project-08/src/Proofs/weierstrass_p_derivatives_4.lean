module
public import Proofs.p_adic_lattice_points

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.polynomial_coefficient_valuation_bounds

open diophantine_approximation_height_bounds Filter Topology
open scoped Classical

private lemma iterated_deriv_chain_rule_linear {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hh : AnalyticOnNhd ℂ h U) (a : ℂ) (n : ℕ) {t : ℂ} (ht : a * t ∈ U) :
    iteratedDeriv n (fun s => h (a * s)) t = a ^ n * iteratedDeriv n h (a * t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have hV : IsOpen ((a * ·) ⁻¹' U) := hU.preimage (continuous_const_mul a)
    have heq : iteratedDeriv n (fun s => h (a * s)) =ᶠ[𝓝 t]
        fun s => a ^ n * iteratedDeriv n h (a * s) := by
      filter_upwards [hV.mem_nhds ht] with s hs using ih hs
    have hd : DifferentiableAt ℂ (iteratedDeriv n h) (a * t) := by
      rw [iteratedDeriv_eq_iterate]
      exact (hh.iterated_deriv n _ ht).differentiableAt
    have homogeneous_poly_deriv_at_zero : HasDerivAt (fun s => a ^ n * iteratedDeriv n h (a * s))
        (a ^ n * (deriv (iteratedDeriv n h) (a * t) * (a * 1))) t :=
      (hd.hasDerivAt.comp t ((hasDerivAt_id t).const_mul a)).const_mul (a ^ n)
    rw [iteratedDeriv_succ, heq.deriv_eq, homogeneous_poly_deriv_at_zero.deriv, iteratedDeriv_succ]
    ring

private lemma half_period_first (Λ : PeriodPair) :
    lattice_point_from_zmod_pair Λ (![1, 0] : Fin 2 → ZMod 2) = Λ.ω₁ / 2 := by
  simp [lattice_point_from_zmod_pair, ZMod.val_one]

private lemma half_period_second (Λ : PeriodPair) :
    lattice_point_from_zmod_pair Λ (![0, 1] : Fin 2 → ZMod 2) = Λ.ω₂ / 2 := by
  simp [lattice_point_from_zmod_pair, ZMod.val_one]

private lemma weierstrass_p_sum_decomposition (p : ℕ) [Fact p.Prime] (Λ : PeriodPair)
    (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (a t : ℂ) :
    weierstrass_sum Λ c (![Λ.ω₁ / 2, Λ.ω₂ / 2] + t • ![1, a]) = ∑ m, c m *
      (Λ.weierstrassP (t + sum_of_two_lattice_shifts Λ ![1, 0] (m 0)) *
        Λ.weierstrassP (a * t + sum_of_two_lattice_shifts Λ ![0, 1] (m 1))) := by
  simp only [weierstrass_sum, Fin.prod_univ_two, sum_of_two_lattice_shifts, half_period_first, half_period_second]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  congr 1 <;> congr 1 <;> simp <;> ring

private lemma weierstrass_p_analytic_at_shifted (Λ : PeriodPair) (a z : ℂ) (hz : z ∉ Λ.lattice) :
    AnalyticAt ℂ (fun t => Λ.weierstrassP (a * t + z)) 0 :=
  AnalyticAt.comp_of_eq (Λ.analyticOnNhd_weierstrassP z hz) (by fun_prop) (by simp)

private lemma iterated_deriv_weierstrass_p_linear (Λ : PeriodPair) (a z : ℂ) (hz : z ∉ Λ.lattice)
    (n : ℕ) :
    iteratedDeriv n (fun t => Λ.weierstrassP (a * t + z)) 0 =
      a ^ n * iteratedDeriv n Λ.weierstrassP z := by
  have hU : IsOpen {s : ℂ | s + z ∉ Λ.lattice} :=
    (Λ.isClosed_lattice.preimage (continuous_id.add continuous_const : Continuous fun s : ℂ => s + z)).isOpen_compl
  have hh : AnalyticOnNhd ℂ (fun s => Λ.weierstrassP (s + z)) {s | s + z ∉ Λ.lattice} :=
    fun s hs => AnalyticAt.comp_of_eq (Λ.analyticOnNhd_weierstrassP _ hs) (by fun_prop) rfl
  rw [iterated_deriv_chain_rule_linear hU hh a n (t := 0) (by simpa using hz)]
  simp [iteratedDeriv_comp_add_const]

theorem nonzero_lattice_implies_derivative_expansion : main_implication_1_polynomial_coefficient_valuation_bounds := by
  intro hnot p _ Λ c a k hp
  have h1 : ∀ m : Matrix (Fin 2) (Fin 2) (ZMod p),
      AnalyticAt ℂ (fun t => Λ.weierstrassP (1 * t + sum_of_two_lattice_shifts Λ ![1, 0] (m 0))) 0 :=
    fun m => weierstrass_p_analytic_at_shifted Λ 1 _ (hnot p Λ (m 0) hp).1
  have h2 : ∀ m : Matrix (Fin 2) (Fin 2) (ZMod p),
      AnalyticAt ℂ (fun t => Λ.weierstrassP (a * t + sum_of_two_lattice_shifts Λ ![0, 1] (m 1))) 0 :=
    fun m => weierstrass_p_analytic_at_shifted Λ a _ (hnot p Λ (m 1) hp).2
  simp only [one_mul] at h1
  unfold directional_derivative_of_weierstrass_sum
  simp only [weierstrass_p_sum_decomposition]
  refine (iteratedDeriv_fun_sum (I := Finset.univ) (n := k) (x := 0)
    (f := fun m t => c m * (Λ.weierstrassP (t + sum_of_two_lattice_shifts Λ ![1, 0] (m 0)) *
      Λ.weierstrassP (a * t + sum_of_two_lattice_shifts Λ ![0, 1] (m 1))))
    fun m _ => contDiffAt_const.mul ((h1 m).mul (h2 m)).contDiffAt).trans
    (Finset.sum_congr rfl fun m _ => ?_)
  have coordinate_satisfies_H := h1 m
  have hz2 := h2 m
  have hn1 := (hnot p Λ (m 0) hp).1
  have hn2 := (hnot p Λ (m 1) hp).2
  generalize sum_of_two_lattice_shifts Λ ![1, 0] (m 0) = z₁ at coordinate_satisfies_H hn1 ⊢
  generalize sum_of_two_lattice_shifts Λ ![0, 1] (m 1) = z₂ at hz2 hn2 ⊢
  rw [iteratedDeriv_const_mul_field (c m)
      (fun t => Λ.weierstrassP (t + z₁) * Λ.weierstrassP (a * t + z₂)),
    iteratedDeriv_fun_mul coordinate_satisfies_H.contDiffAt hz2.contDiffAt]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [iterated_deriv_weierstrass_p_linear Λ a z₂ hn2]
  simp only [iteratedDeriv_comp_add_const, zero_add]
  ring

end valuation_height_bounds_4.main_result_and_hypothesis_chain.polynomial_coefficient_valuation_bounds
