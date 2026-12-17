import Proofs.weight_induction_bounds
import Proofs.spectrum_integer_gap

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.algebraic_group_decomposition
open frobenius_lift_framework (graded_structure)
open differential_order (graded_hopf_algebra_structure)
variable {n l R : ℕ} {H : graded_structure n l} (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R)
include σ s h
theorem exists_bound_for_factorial_invertibility : ∃ c ≤ structure_equiv_lift R 3, 0 < c ∧ (∀ {i j m ν}, weight_pair_condition H i j m ν → m.natAbs ≤ c) ∧
    ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → unit_separated_ring H A :=
  ⟨_, le_rfl, Nat.pow_pos (by omega), m_leq_D_n s h, fun _ e A _ u => (factorial_sufficient_conditions σ s h e A u).1⟩
theorem exists_bound_for_two_properties : ∃ c ≤ structure_equiv_lift R 3, 0 < c ∧ ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → unit_separated_ring H A ∧ graded_hopf_algebra_structure H A :=
  ⟨_, le_rfl, Nat.pow_pos (by omega), fun _ e A _ u => (factorial_sufficient_conditions σ s h e A u).imp_right And.left⟩
theorem exists_bound_for_factorial_bound_arithmetic_structure_2 : ∃ c ≤ structure_equiv_lift R 3, ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → graded_hopf_algebra_structure H A :=
  ⟨_, le_rfl, fun _ e A _ u => (factorial_sufficient_conditions σ s h e A u).2.1⟩
theorem exists_bound_for_factorial_bound_arithmetic_structure_3 : ∃ c ≤ structure_equiv_lift R 3, ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → isomorphism_data_affine_map_intertwining H A :=
  ⟨_, le_rfl, fun _ e A _ u => (factorial_sufficient_conditions σ s h e A u).2.2⟩
omit s in
theorem index_nu_k_is_integral {i j m ν} (c : weight_pair_condition H i j m ν) (k) : compatible_homomorphism_data R 1 (ν k) := by
  obtain ⟨a, e⟩ := σ.base.1 k
  have := c.extract_witness_from_existential_bounded_field_degree_framework a
  rw [e, single_one_dotProduct] at this
  rw [compatible_homomorphism_data, pow_one]; omega
theorem det_natAbs_bound_factorial_bound_arithmetic_structure {c} {V : Matrix (Fin l) (Fin l) ℤ} (a : c ≤ structure_equiv_lift R 3) (b : ∀ k, ∃ i j m, H.wt i = Pi.single k 1 ∧ weight_pair_condition H i j m (V k)) :
    c * V.det.natAbs ≤ structure_equiv_lift R 4 := (Nat.mul_le_mul a ((determinant_height_bound_factorial_bound_arithmetic_structure h ((l_le_N σ).trans s.1) fun k j => let ⟨_, _, _, _, d⟩ := b k; index_nu_k_is_integral σ h d j).iterated_power_tower_bounded_height_finiteness h
      (by nlinarith [Nat.mul_le_mul h h]))).trans ((sq _).symm.trans_le (height_function_power_bound (e := 1) h (by rw [pow_one]; omega)))

end fast_growing_bounds_algebraic.algebraic_group_decomposition
