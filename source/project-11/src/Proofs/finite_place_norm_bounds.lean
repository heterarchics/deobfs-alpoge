import Proofs.height_lattice_inequality
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem finite_place_max_nonneg_minkowski_bound_3 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finite_place_sup_norm v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

private theorem finite_place_le_sup_valuation {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (i : Fin n) :
    v (x i) ≤ finite_place_sup_norm v x :=
  le_ciSup (Set.finite_range fun i => v (x i)).bddAbove i

private theorem infinite_place_dot_product_bound {n : ℕ} (v : FinitePlace K) (y x : Fin n → K) :
    v (y ⬝ᵥ x) ≤ finite_place_sup_norm v x * finite_place_sup_norm v y := by
  unfold dotProduct
  refine Finset.sum_induction _ (fun z => v z ≤ finite_place_sup_norm v x * finite_place_sup_norm v y)
    (fun a b ha hb => (v.add_le a b).trans (max_le ha hb))
    (by simpa using mul_nonneg (finite_place_max_nonneg_minkowski_bound_3 v x) (finite_place_max_nonneg_minkowski_bound_3 v y)) fun i _ => ?_
  rw [map_mul, mul_comm]
  exact mul_le_mul (finite_place_le_sup_valuation v x i) (finite_place_le_sup_valuation v y i) (apply_nonneg v _) (finite_place_max_nonneg_minkowski_bound_3 v x)

private theorem finite_place_log_ratio_nonneg {n : ℕ} (v : FinitePlace K) (y x : Fin n → K) :
    0 ≤ Real.log (finite_place_sup_norm v x * finite_place_sup_norm v y / v (y ⬝ᵥ x)) := by
  rcases (apply_nonneg v (y ⬝ᵥ x)).eq_or_lt with h | h
  · rw [← h, div_zero, Real.log_zero]
  · exact Real.log_nonneg ((one_le_div h).2 (infinite_place_dot_product_bound v y x))

theorem nonneg_discriminant_property_theorem : nonneg_normalized_place_sum_bound := by
  intro K _ _ n q L x
  unfold normalized_place_sum_bound
  refine div_nonneg (finsum_nonneg fun v => le_min ?_ ?_) (Nat.cast_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · exact Finset.sum_nonneg fun j _ => finite_place_log_ratio_nonneg v (L j) x

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
