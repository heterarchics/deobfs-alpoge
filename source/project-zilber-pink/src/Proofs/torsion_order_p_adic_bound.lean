import Proofs.uniform_torsion_bound
import Proofs.bounded_field_degree_2
import Proofs.root_extraction_torsion
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit.arithmetic_data_structure_arithmetic_galois_representation_data
open Matrix Polynomial
open Top (filtration_structure_filtration_weight_decomposition)
theorem order_bound_in_p_adic_extension (n r : ℕ) [hr : Fact r.Prime] : fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds r)) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun c => 0 < c ∧ ∀ d ≤ n, ∀ (ζ : sq_matrix d ℚ_[r]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1 := by
  refine ⟨_, Nat.factorial_pos ((r ^ 2) ^ (n * n)), fun d l ζ e e0 h => ?_⟩
  have monomial_to_poly := minpoly.monic (Matrix.isIntegral ζ)
  have dvd_map : ∀ k, minpoly ℚ_[r] ζ ∣ (X ^ k - C 1 : ℤ_[r][X]).map (algebraMap _ _) ↔ ζ ^ k = 1 := fun k => by
    rw [minpoly.dvd_iff]; simp [sub_eq_zero]
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ_[r] (monic_X_pow_sub_C (1 : ℤ_[r]) e0.ne') ((dvd_map e).2 h)
  rw [monomial_to_poly.leadingCoeff, C_1, mul_one] at hm
  have inj := IsFractionRing.injective ℤ_[r] ℚ_[r]
  have h_exists_13 : m.Monic := monic_of_injective inj (hm ▸ monomial_to_poly)
  let b := (AdjoinRoot.powerBasis' h_exists_13).basis
  have k : ∀ k, ζ ^ k = 1 ↔ Algebra.leftMulMatrix b (AdjoinRoot.root m) ^ k = 1 := fun k => by
    rw [← dvd_map, ← hm, map_dvd_map _ inj h_exists_13, ← AdjoinRoot.mk_eq_zero, ← map_pow, ← map_one (Algebra.leftMulMatrix b),
      (Algebra.leftMulMatrix_injective b).eq_iff, map_sub, map_pow, AdjoinRoot.mk_X, C_1, map_one, sub_eq_zero]
  have dg : m.natDegree ≤ n := by
    rcases subsingleton_or_nontrivial ℚ_[r] with _ | _
    · exact (not_subsingleton ℚ_[r] ‹_›).elim
    rw [← natDegree_map_eq_of_injective inj, hm]
    exact ((natDegree_le_of_dvd (minpoly_dvd_charpoly ζ) ζ.charpoly_monic.ne_zero).trans_eq (by simp)).trans l
  exact (k _).2 (level3_element_fixes_z e0.ne' ((k e).1 h) (Nat.pow_le_pow_right (pow_pos hr.out.pos 2) (Nat.mul_le_mul dg dg)))
theorem torsion_order_bound_holds : torsion_order_bound_galois_descent_and_valuation_bounds := fun n r _ => let (.intro (b := _) c ⟨a, b⟩) := order_bound_in_p_adic_extension n r; ⟨c, a, b n le_rfl⟩
theorem power_equality_in_number_field (D : ℕ) : fast_growing_bounds_algebraic.Y.root_system_parameters (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds D) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun w => 0 < w ∧ ∀ (L : filtration_structure_filtration_weight_decomposition) [FiniteDimensional ℚ L], Module.finrank ℚ L ≤ D → ∀ x ∈ L, ∀ y ∈ L, ∀ e, 0 < e →
    y ≠ 0 → x ^ e = y ^ e → x ^ w = y ^ w := by
  obtain ⟨w, a, b⟩ := order_bound_in_p_adic_extension D 2
  refine ⟨w, a, fun L _ l x hx y hy e e0 y0_in_domain_X h => ?_⟩
  let f := (Rat.castHom ℚ_[2]).mapMatrix.comp (Algebra.leftMulMatrix (Module.finBasis ℚ L)).toRingHom
  have inj : Function.Injective f := (Matrix.map_injective (Rat.castHom ℚ_[2]).injective).comp (Algebra.leftMulMatrix_injective _)
  have k : ∀ k, f ⟨x / y, div_mem hx hy⟩ ^ k = 1 ↔ x ^ k = y ^ k := fun k => by
    rw [← map_pow, ← map_one f, inj.eq_iff, Subtype.ext_iff, ← div_eq_one_iff_eq (pow_ne_zero k y0_in_domain_X), ← div_pow]
    rfl
  exact (k w).1 (b _ l _ e e0 ((k e).2 h))
variable {n : ℕ} {δ : sq_matrix n ℚ}
end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit.arithmetic_data_structure_arithmetic_galois_representation_data
