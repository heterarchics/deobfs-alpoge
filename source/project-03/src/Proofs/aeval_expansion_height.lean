module
public import Proofs.mahler_measure_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

theorem aeval_expansion_height_and_lattice_definitions_3 : aeval_expansion_height_and_lattice_definitions_2 := by
  intro F _ σ k α P hP
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hP),
    ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i • σ α ^ i) (k + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [power_vector, coeff_pair_eval, map_pow, zsmul_eq_mul, mul_comm]

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
