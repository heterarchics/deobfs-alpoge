import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.lift_exponential_property
import Proofs.theta_kernel_existence
import Proofs.galois_stabilizer_arithmetic
import Proofs.eigenvalue_quotient_action

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K

def digitwise_divisibility_condition (g r a b : ℕ) : Prop := ∀ i ∈ List.range g,
  (r : ℤ) ∣ 4 * (((b / r ^ g / r ^ i % r : ℕ) : ℤ) - ((a / r ^ g / r ^ i % r : ℕ) : ℤ)) ∧
  (r : ℤ) ∣ 4 * (((b % r ^ g / r ^ i % r : ℕ) : ℤ) - ((a % r ^ g / r ^ i % r : ℕ) : ℤ))

theorem zmultiples_iff_divisibility {r : ℕ} (x y : Fin r) : 4 • (((x : ℕ) : ℚ) / r - ((y : ℕ) : ℚ) / r) ∈ AddSubgroup.zmultiples (1 : ℚ) ↔
    (r : ℤ) ∣ 4 * (((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)) := by
  have poly_f : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 x.pos.ne'
  rw [AddSubgroup.mem_zmultiples_iff]
  refine exists_congr fun k => ?_
  rw [zsmul_one, nsmul_eq_mul, ← sub_div, ← mul_div_assoc, eq_div_iff poly_f, ← Int.cast_inj (α := ℚ), eq_comm]
  push_cast
  rw [mul_comm (k : ℚ)]

theorem lattice_membership_iff_digitwise {g r : ℕ} (a b : Fin (r ^ g * r ^ g)) :
    4 • (project_to_tail ((index_reindexing_map g r).symm b) - project_to_tail ((index_reindexing_map g r).symm a)) ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) ↔ digitwise_divisibility_condition g r a b := by
  refine Iff.trans (b := (∀ i : Fin g, _) ∧ ∀ i : Fin g, _) (and_congr
    (forall_congr' fun i => (forall_prop_of_true trivial).trans
      (zmultiples_iff_divisibility (((index_reindexing_map g r).symm b).1 i) (((index_reindexing_map g r).symm a).1 i)))
    (forall_congr' fun i => (forall_prop_of_true trivial).trans
      (zmultiples_iff_divisibility (((index_reindexing_map g r).symm b).2 i) (((index_reindexing_map g r).symm a).2 i)))) ?_
  exact ⟨fun h i hi => ⟨h.1 ⟨i, List.mem_range.1 hi⟩, h.2 ⟨i, List.mem_range.1 hi⟩⟩,
    fun h => ⟨fun i => (h i (List.mem_range.2 i.2)).1, fun i => (h i (List.mem_range.2 i.2)).2⟩⟩

attribute [local irreducible] Computable

theorem digitwise_condition_computable : ComputablePred fun x : (ℕ × ℕ) × ℕ × ℕ => digitwise_divisibility_condition x.1.1 x.1.2 x.2.1 x.2.2 := by
  unfold digitwise_divisibility_condition
  refine prime_ideal_containment_set.computable_pred_forall_mem_list_computable_function_closure_5 ?_ (by fun_prop)
  exact prime_ideal_containment_set.computable_pred_and_computable_function_closure_5 (prime_ideal_containment_set.computable_pred_int_dvd (by fun_prop) (by fun_prop)) (prime_ideal_containment_set.computable_pred_int_dvd (by fun_prop) (by fun_prop))

end lattice_reindexing_linear_maps.K

end
