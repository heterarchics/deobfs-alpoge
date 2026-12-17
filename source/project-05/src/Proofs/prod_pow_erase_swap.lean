import Proofs.homogeneous_ideal_bound

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open MvPolynomial

namespace finite_prod_pow_erase_swap

theorem prod_pow_erase_swap_finite_prod_pow_erase_swap {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (f : ι → M) (g : ι → ℕ) :
    ∏ i, (∏ j ∈ Finset.univ.erase i, f j) ^ g i =
      ∏ j, f j ^ (∑ i ∈ Finset.univ.erase j, g i) := by
  simp_rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
  have e : ∀ a : ι, Finset.univ.erase a = Finset.univ.filter (fun b => b ≠ a) := fun a => by
    ext b; simp
  simp_rw [e, Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

end finite_prod_pow_erase_swap

theorem prod_pow_erase_swap_instance : finite_prod_pow_erase_swap := by
  intro K _ d r root_of_power_in_ring_of_integers E h δ
  have h0 : Finset.univ.filter (fun i : Fin d => d ≤ (i : ℕ)) = ∅ :=
    Finset.filter_false_of_mem fun i _ => by have := i.isLt; omega
  have h1 : Finset.univ.filter (fun i : Fin d => (i : ℕ) < d) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  unfold factored_polynomial
  rw [h0, h1, Finset.prod_empty, one_mul]
  unfold shifted_monomial_product total_degree_formula
  simp_rw [Finset.prod_mul_distrib, pow_add, Finset.prod_mul_distrib]
  rw [finite_prod_pow_erase_swap.prod_pow_erase_swap_finite_prod_pow_erase_swap
    (fun i => (X (move_type.reduce_a_x, i) : MvPolynomial (move_type r × Fin d) K)) (fun i : Fin d => E ((i : ℕ) + 1))]

end bounded_height_framework.height_bound_framework.polynomial_data_structure
