module
public import Proofs.squarefree_value_density_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

namespace kth_power_divisor_count_bound

private theorem sq_dvd_pow_of_dvd {e d k : ℕ} (hk : 2 ≤ k) (he : e ∣ d) : (e : ℤ) ^ 2 ∣ (d : ℤ) ^ k :=
  (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr he) 2).trans (pow_dvd_pow _ hk)

private theorem squarefree_factor_existence (hD : smooth_divisor_existence) (f : ℤ[X]) {k Y X m d : ℕ} (hk : 2 ≤ k) (hY : 1 ≤ Y)
    (h_dvd_count : m ≤ X) (hf : f.eval ((m : ℕ) : ℤ) ≠ 0) (h_diff_at_3 : Y < d) (hd : Squarefree d)
    (hdvd : (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)) :
    small_prime_square_divisor f m ∨ ∃ e ∈ Finset.Ioc Y (Y * Nat.sqrt X), Squarefree e ∧ (e : ℤ) ^ 2 ∣ f.eval ((m : ℕ) : ℤ) := by
  by_cases h_det_norm_lower_bound : ∃ p ∈ d.primeFactors, Nat.sqrt X < p
  · obtain ⟨p, hp, hpX⟩ := h_det_norm_lower_bound
    refine Or.inl ⟨hf, p, Nat.prime_of_mem_primeFactors hp, ?_, ?_⟩
    · exact lt_of_le_of_lt h_dvd_count (Nat.sqrt_lt'.mp hpX)
    · exact (sq_dvd_pow_of_dvd hk (Nat.dvd_of_mem_primeFactors hp)).trans hdvd
  · push Not at h_det_norm_lower_bound
    obtain ⟨e, hed, tau_im_bound, e_z_nonneg⟩ := hD d Y (Nat.sqrt X) hY h_diff_at_3 h_det_norm_lower_bound
    exact Or.inr ⟨e, Finset.mem_Ioc.mpr ⟨tau_im_bound, e_z_nonneg⟩, hd.squarefree_of_dvd hed, (sq_dvd_pow_of_dvd hk hed).trans hdvd⟩

end kth_power_divisor_count_bound

open kth_power_divisor_count_bound in
theorem bundle_4 (hD : smooth_divisor_existence) : kth_power_divisor_count_bound := by
  classical
  intro f k Y X hk hY
  set T := (Finset.Ioc Y (Y * Nat.sqrt X)).filter Squarefree with hT
  have hsub : {m ∈ Finset.Icc 1 X | f.eval ((m : ℕ) : ℤ) ≠ 0 ∧
        ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)} ⊆
      {m ∈ Finset.Icc 1 X | small_prime_square_divisor f m} ∪
        T.biUnion fun e => {m ∈ Finset.Icc 1 X | ((e ^ 2 : ℕ) : ℤ) ∣ f.eval ((m : ℕ) : ℤ)} := by
    intro m hm
    obtain ⟨h_def_4, hf, d, h_diff_at_3, hd, hdvd⟩ := Finset.mem_filter.mp hm
    rcases squarefree_factor_existence hD f hk hY (Finset.mem_Icc.mp h_def_4).2 hf h_diff_at_3 hd hdvd with hb | ⟨e, he, hsq, log_height_division_bound⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h_def_4, hb⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hsq⟩, ?_⟩)
      exact Finset.mem_filter.mpr ⟨h_def_4, by push_cast; exact log_height_division_bound⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine add_le_add le_rfl ((Finset.card_biUnion_le).trans ?_)
  rfl

end bounded_height_framework.squarefree_value_density_3
