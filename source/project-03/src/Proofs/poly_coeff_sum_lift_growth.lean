module
public import Proofs.multivar_poly_vanishing
public import Proofs.poly_coefficient_norms

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding

open Polynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem poly_eq_sum_coeff_mul_X_pow {R : Type} [CommRing R] {g : ℕ} {h : R[X]} (hh : h.natDegree ≤ g) :
    h = ∑ k : Fin (g + 1), C (h.coeff k) * X ^ (k : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => C (h.coeff i) * X ^ i)]
  simp_rw [C_mul_X_pow_eq_monomial]
  exact as_sum_range' h _ (Nat.lt_succ_of_le hh)

private theorem lift_pointwise_leq {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) :
    g + g * (g + 1) + (g + 1) ≤ G' g := by
  have fiber_product_construction : id ≤ G := fun b => (Nat.le_add_right b 2).trans
    ((Nat.le_self_pow (by omega) _).trans (hlift.1.2 b))
  calc g + g * (g + 1) + (g + 1) ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hlift.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le fiber_product_construction 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hlift.2 g

theorem lift_preserves_division_growth_bound : lift_preserves_property_a_ball_containment_transcendence := by
  intro house_pow_le_pow_house G G' hlift τ g ν h hν hh hpos
  choose q r hqr hr _ homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ using fun k : Fin (g + 1) =>
    house_pow_le_pow_house τ g g k ν hν hpos (Nat.lt_succ_iff.mp k.2)
  have total_coeff_degree : (∑ k : Fin (g + 1), C (h.coeff k) * r k).natDegree < ν.natDegree := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := ν.natDegree - 1) fun k _ => ?_)
      (by omega)
    exact (natDegree_C_mul_le _ _).trans (by have := hr k; omega)
  refine ⟨∑ k : Fin (g + 1), C (h.coeff k) * q k, ∑ k : Fin (g + 1), C (h.coeff k) * r k, ?_, total_coeff_degree,
    (total_coeff_degree.trans_le (hν.1.trans ((Nat.le_add_right g _).trans
      ((Nat.le_add_right _ _).trans (lift_pointwise_leq hlift g))))).le, fun m => ?_⟩
  · conv_lhs => rw [poly_eq_sum_coeff_mul_X_pow hh.1]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by linear_combination C (h.coeff k) * hqr k
  · simp only [finsetSum_coeff, coeff_C_mul]
    have log_height_bound_2 (k : Fin (g + 1)) : main_estimates_and_descent (g + g * (g + 1)) (h.coeff k * (r k).coeff m) := by
      obtain ⟨-, -, -, -, -, -, hmul, -⟩ := bounded_poly_closure_properties_holds τ τ g _ (h.coeff k) ((r k).coeff m)
      exact hmul (hh.2 k) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure k m).2
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ :=
      bounded_poly_closure_properties_holds τ (Fin (g + 1)) (g + g * (g + 1)) 0 0 0
    obtain ⟨hmono, -⟩ := bounded_poly_closure_properties_holds τ τ _ (G' g) (∑ k : Fin (g + 1), h.coeff k * (r k).coeff m) 0
    exact hmono (lift_pointwise_leq hlift g) (by simpa using (hsum Finset.univ _ fun k _ => log_height_bound_2 k).1)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
