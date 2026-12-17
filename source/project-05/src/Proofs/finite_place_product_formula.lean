module
public import Proofs.minkowski_lattice_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.adjoin_derivation_lift
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem finite_place_norm_positive (v : FinitePlace K) : 0 < finite_place_abs_norm_height_and_lattice_definitions v := by
  have h0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  unfold finite_place_abs_norm_height_and_lattice_definitions
  exact_mod_cast Nat.pos_of_ne_zero h0

theorem product_formula_exp_identity {n R : ℕ} (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (h_infinite_place : InfinitePlace K → Fin n → Fin R)
    (main_upper_bound_expression : FinitePlace K → Fin n → Fin R) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) :
    Real.exp (lattice_volume_bound (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b) =
      (∏ w, (∏ i, Real.exp (b w i)) ^ w.mult) * ∏ v ∈ T, ∏ i, finite_place_abs_norm_height_and_lattice_definitions v ^ (-(a v i : ℤ)) := by
  show Real.exp ((∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
    ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (finite_place_abs_norm_height_and_lattice_definitions v)) = _
  rw [Real.exp_sub, Real.exp_sum, Real.exp_sum, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [Real.exp_nat_mul, Real.exp_sum]
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [Real.exp_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.exp_nat_mul, Real.exp_log (finite_place_norm_positive v), zpow_neg, zpow_natCast]

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.adjoin_derivation_lift
