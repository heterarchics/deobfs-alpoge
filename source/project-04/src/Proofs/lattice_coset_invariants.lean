module
public import Proofs.weierstrass_p_derivatives_2
public import Proofs.lattice_sum_decomposition

@[expose] public section

namespace valuation_height_bounds_4

variable {L L' : PeriodPair} {s : Finset ℂ}

private lemma neg_t_not_in_lattice (hs : lattice_coset_representatives L L' s) {t : ℂ} (ht : t ∈ s) :
    -t ∉ L.lattice := fun h ↦ (hs.2.1 t ht).2 (by simpa using neg_mem h)

theorem g2_shift_formula (hs : lattice_coset_representatives L L' s) :
    L'.g₂ = L.g₂ + ∑ t ∈ s, (60 * L.weierstrassP t ^ 2 - 5 * L.g₂) := by
  have hsum : ∑ t ∈ s, L.sumInvPow (-t) 4 = ∑ t ∈ s, (L.weierstrassP t ^ 2 - L.g₂ / 12) :=
    Finset.sum_congr rfl fun t ht ↦ by
      rw [sum_inv_pow_four_formula L (neg_t_not_in_lattice hs ht), L.weierstrassP_neg]
  rw [PeriodPair.g₂, g_r_decomposition hs (by norm_num), hsum, mul_add, Finset.mul_sum,
    PeriodPair.g₂]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by ring

theorem g3_shift_formula (hs : lattice_coset_representatives L L' s) :
    L'.g₃ = L.g₃ + ∑ t ∈ s, (140 * L.weierstrassP t ^ 3 - 21 * L.g₂ * L.weierstrassP t -
      14 * L.g₃) := by
  have hsum : ∑ t ∈ s, L.sumInvPow (-t) 6 =
      ∑ t ∈ s, (L.weierstrassP t ^ 3 - 3 / 20 * L.g₂ * L.weierstrassP t - L.g₃ / 10) :=
    Finset.sum_congr rfl fun t ht ↦ by
      rw [sum_inv_pow_six_formula L (neg_t_not_in_lattice hs ht), L.weierstrassP_neg]
  rw [PeriodPair.g₃, g_r_decomposition hs (by norm_num), hsum, mul_add, Finset.mul_sum,
    PeriodPair.g₃]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by ring

end valuation_height_bounds_4
