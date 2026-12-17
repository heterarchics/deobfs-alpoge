module
public import Proofs.spectrum_conjecture_chain

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

namespace periodic_point_monotone_2

variable {F : Type} [Field F] {δ : ℕ}

theorem periodic_point_monotone {f : homogeneous_form_data F δ} {B C : ℕ} (h : f.bounded_degenerate_points B) (hBC : B ≤ C) : f.bounded_degenerate_points C :=
  le_trans h (by exact_mod_cast hBC)

end periodic_point_monotone_2

open periodic_point_monotone_2 in
theorem secondary_conjecture_chain_height_conjectures_and_cross_ratio_3 : periodic_point_monotone_2 := by
  intro twisted_period_equiv hMin F _ _ H δ hδ
  obtain ⟨B, hB⟩ := H δ hδ
  refine ⟨max B 2, fun f => ?_⟩
  by_cases h2 : f.bounded_degenerate_points 2
  · exact periodic_point_monotone h2 (le_max_right B 2)
  · obtain ⟨g, M, hfg, hg⟩ := hMin F δ f h2
    exact periodic_point_monotone ((twisted_period_equiv F δ f g M B hfg).mp (hB g hg)) (le_max_left B 2)

end bounded_height_framework.height_conjectures_and_cross_ratio
