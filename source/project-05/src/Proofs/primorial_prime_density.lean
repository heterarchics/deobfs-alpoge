module
public import Proofs.squarefree_value_density_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

namespace primorial_residue_partition

theorem primorial_squared_at_least_one (z : ℕ) : 1 ≤ primorial_squared z :=
  Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (primorial_pos z).ne')

theorem prime_count_partition_by_residue_mod_primorial (f : ℤ[X]) (z X : ℕ) :
    ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % primorial_squared z ∈ good_residue_set f z}.card : ℝ) =
      ∑ a ∈ good_residue_set f z,
        ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % primorial_squared z = a % primorial_squared z}.card : ℝ) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := (· % primorial_squared z)) (t := good_residue_set f z)
    (fun p hp => (Finset.mem_filter.mp hp).2.2)]
  push_cast
  refine Finset.sum_congr rfl fun a ha => ?_
  have h_log_deriv : a % primorial_squared z = a :=
    Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  congr 2
  ext p
  simp only [Finset.mem_filter, h_log_deriv]
  constructor
  · rintro ⟨⟨hp, hpr, -⟩, h⟩
    exact ⟨hp, hpr, h⟩
  · rintro ⟨hp, hpr, h⟩
    exact ⟨⟨hp, hpr, by rw [h]; exact ha⟩, h⟩

end primorial_residue_partition

theorem prime_congruence_density_limit_instance : primorial_residue_partition := by
  intro f_var f z
  have hQ := primorial_residue_partition.primorial_squared_at_least_one z
  have hlim : Filter.Tendsto (fun X : ℕ => ∑ a ∈ good_residue_set f z,
      ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % primorial_squared z = a % primorial_squared z}.card : ℝ) *
        Real.log X / X)
      Filter.atTop (nhds (∑ _a ∈ good_residue_set f z, 1 / ((primorial_squared z).totient : ℝ))) :=
    tendsto_finsetSum _ fun a ha => f_var _ a hQ (Finset.mem_filter.mp ha).2.1
  have hsum : ∑ _a ∈ good_residue_set f z, 1 / ((primorial_squared z).totient : ℝ) = local_density_ratio f z := by
    rw [Finset.sum_const, nsmul_eq_mul, local_density_ratio, mul_one_div]
  rw [← hsum]
  refine hlim.congr fun X => ?_
  rw [primorial_residue_partition.prime_count_partition_by_residue_mod_primorial, Finset.sum_mul, Finset.sum_div]

end bounded_height_framework.squarefree_value_density_3
