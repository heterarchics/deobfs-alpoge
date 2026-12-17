import Proofs.reduction_valuation_bound

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace injective_mod_p_reduction

theorem small_difference_not_divisible_by_P {P H : ℕ} {a b : ℤ} (hab : a ≠ b) (ha : |a| ≤ H) (hb : |b| ≤ H) (hP : 2 * H < P) :
    ¬ (P : ℤ) ∣ a - b := by
  intro h
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have hle : (P : ℤ) ≤ |a - b| := Int.le_of_dvd hpos ((dvd_abs _ _).2 h)
  have hPz : 2 * (H : ℤ) < P := by exact_mod_cast hP
  linarith [abs_sub a b]

theorem injective_mod_p_reduction_2 {P H k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) (hle : ∀ v, |N v| ≤ H)
    (hP : 2 * H < P) : Function.Injective (fun v => (N v : ZMod P)) := by
  intro v w h
  by_contra hvw
  refine small_difference_not_divisible_by_P (fun e => hvw (hN e)) (hle v) (hle w) hP ?_
  rw [← CharP.intCast_eq_zero_iff (ZMod P) P]
  push_cast
  exact sub_eq_zero.2 h

end injective_mod_p_reduction

open injective_mod_p_reduction in
theorem reduction_mod_prime_property_holds : injective_mod_p_reduction := by
  intro A k R H N z C π hP
  have kernel_nonzero : Pairwise fun v w => ¬ ((π.1 : ℕ) : ℤ) ∣ N v - N w := fun v w hvw =>
    small_difference_not_divisible_by_P (fun e => hvw (C.inj e)) (C.le v) (C.le w) hP
  refine ⟨⟨⟨fun v => matrix_map_int_to_ring _ (C.E.parameterized_level_map v), fun v => ?_, fun v w hvw e => kernel_nonzero hvw ?_,
    fun v => A.field_map π (C.E.z v), C.E.R, fun v => A.preserved_under_submodule_elimination_and_entropy_4 π (C.E.int v)⟩, fun _ => rfl, fun _ => rfl, rfl⟩,
    injective_mod_p_reduction_2 C.inj C.le hP⟩
  · rw [← Int.cast_det, C.E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (algebraic_closure_zmod π.1) (π.1 : ℕ)]
    simp only [matrix_map_int_to_ring, Matrix.map_apply, C.parameterized_level_map, shear_update_and_product_bounds.negated_fin_embedding] at e
    simp at e
    push_cast
    exact sub_eq_zero.2 e.symm

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
