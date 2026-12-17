module
public import Mathlib

@[expose] public section

namespace valuation_height_bounds_4.derivations_and_power_series_independence

open MvPowerSeries

theorem pderiv_commutes_derivations_and_power_series_independence {σ R : Type} [CommRing R] (i j : σ) (f : MvPowerSeries σ R) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  ext n
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply]
  rw [add_right_comm n (Finsupp.single j 1)]
  by_cases hij : i = j
  · subst hij
    rfl
  · simp only [hij, Ne.symm hij, ite_false, add_zero]
    ring

private theorem linear_combo_pderiv_action {σ R : Type} [Fintype σ] [CommRing R]
    (c : σ → MvPowerSeries σ R) (g : MvPowerSeries σ R) :
    (∑ t, c t • pderiv (R := R) t) g = ∑ t, c t * pderiv t g := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul]

private theorem composition_of_pderiv_operators {σ R : Type} [Fintype σ] [CommRing R]
    (a b : σ → MvPowerSeries σ R) (f : MvPowerSeries σ R) :
    (∑ t, a t • pderiv (R := R) t) ((∑ t, b t • pderiv (R := R) t) f) =
      (∑ t, ∑ t', a t * b t' * pderiv t (pderiv t' f)) +
        ∑ t', (∑ t, a t * pderiv t (b t')) * pderiv t' f := by
  rw [linear_combo_pderiv_action, linear_combo_pderiv_action]
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem pderiv_operators_commute_under_symmetry {σ R : Type} [Fintype σ] [CommRing R] {d : ℕ}
    (param_bound_2 : Fin d → σ → MvPowerSeries σ R)
    (h : ∀ i j t, ∑ t', param_bound_2 i t' * pderiv t' (param_bound_2 j t) = ∑ t', param_bound_2 j t' * pderiv t' (param_bound_2 i t))
    (i j : Fin d) (f : MvPowerSeries σ R) :
    (∑ t, param_bound_2 i t • pderiv (R := R) t) ((∑ t, param_bound_2 j t • pderiv (R := R) t) f) =
      (∑ t, param_bound_2 j t • pderiv (R := R) t) ((∑ t, param_bound_2 i t • pderiv (R := R) t) f) := by
  rw [composition_of_pderiv_operators, composition_of_pderiv_operators]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    rw [pderiv_commutes_derivations_and_power_series_independence]
    ring
  · exact Finset.sum_congr rfl fun t _ => by rw [h i j t]

end valuation_height_bounds_4.derivations_and_power_series_independence
