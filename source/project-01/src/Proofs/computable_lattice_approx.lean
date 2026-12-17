import Proofs.computable_lattice_approx_2
import Proofs.computable_classification
import Proofs.isotropic_lattice_decomp
import Proofs.lattice_quadratic_forms
import Proofs.siegel_lattice_existence
import Proofs.polynomial_root_bounds
import Proofs.computable_covering_pair
import Proofs.bezout_auxiliary_structure
import Proofs.composite_function_computable
import Proofs.computable_height_bound_6

namespace matrix_quadratic_forms_2

open Matrix

theorem computable_lattice_approximation_from_factorial_and_height_bounds (p : computable_factorial_bound_matrix_quadratic_forms_2) (q : computable_height_bound_with_nonsingular_matrix) : computable_lattice_approximation := by
  obtain ⟨P, hP, p⟩ := p
  obtain ⟨H, R, hH, hR, q⟩ := q
  refine ⟨fun n => H (n + P n) + P n, fun n => R (n + P n), by fun_prop, by fun_prop,
    fun n K _ A σ U t u hK hA good x => ?_⟩
  obtain ⟨Ω, N, s, d, a, b⟩ := p n K A σ U t u hK hA good x
  replace b (k) (z) (hz : z ∈ lattice_from_period_matrix_abelian_variety_classification Ω) : (k + P n).factorial • N *ᵥ z ∈ u.ker := by
    obtain ⟨c, e⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (P n) k)
    rw [e, mul_nsmul]
    exact nsmul_mem (b z hz) c
  obtain ⟨⟨L, _, i, y, κ, e, deg, ht⟩, tree_weight_function⟩ := q (n + P n) K A σ U t u Ω N
    ⟨hK.1.trans le_self_add, hK.2.trans le_self_add⟩ (hA.trans le_self_add)
    (fun w E c => good w E (le_self_add.trans_lt c)) x s d (fun z o => (a z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (b n _ ⟨m, rfl⟩)
  exact ⟨Ω, N, s, d, a, b _, ⟨L, ‹_›, i, y, κ, e, deg.trans le_self_add, ht.trans (Nat.cast_le.2 le_self_add)⟩, tree_weight_function⟩

theorem conditional_main_result_implies_computable_lattice_approximation : conditional_main_result_matrix_quadratic_forms := fun h =>
  have ⟨_, _, hM, hC, h, level⟩ := existence_computable_covering_pair h
  have p := computable_factorial_bound_from_lattice (computable_main_result (main_result_matrix_quadratic_forms_5 complexity_prop_asserted) hM hC h level)
    conditional_set_family cross_file_main_result
  ⟨computable_lattice_approximation_from_factorial_and_height_bounds p (computable_function_composition_result computable_degree_bound_with_matrix_exists_matrix_quadratic_forms_3 hM hC h),
    computable_finite_classification_from_factorial_bound p (computable_growth_bound_matrix_quadratic_forms computable_degree_bound_with_matrix_exists_matrix_quadratic_forms_3 hM hC h level)⟩

end matrix_quadratic_forms_2
