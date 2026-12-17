import Proofs.hensel_dvr_implications

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.sigma_finset_cardinality

theorem sigma_finset_cardinality_formula (δ : ℕ) :
    ((Finset.range δ).sigma fun k => Finset.Ioo 0 k).card = genus_2 δ := by
  rw [Finset.card_sigma, genus_2]
  simp only [Nat.card_Ioo]
  induction δ with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases n with _ | _ | n
    · simp
    · simp
    · simp only [Nat.add_sub_cancel, Nat.sub_zero]
      rw [show n + 2 = (n + 1) + 1 from rfl, Nat.choose_succ_succ' (n + 1) 1]
      simp
      omega

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.sigma_finset_cardinality
