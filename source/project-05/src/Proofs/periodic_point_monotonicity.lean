module
public import Proofs.degree_bound_primitives

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio.equal_sums_powers_main

open bounded_height_framework.height_conjectures_and_cross_ratio

namespace periodic_point_monotone_3

variable {F : Type} [Field F] {δ : ℕ}

theorem periodic_point_monotone {f : homogeneous_form_data F δ} {B C : ℕ} (h : f.bounded_degenerate_points B) (hBC : B ≤ C) : f.bounded_degenerate_points C :=
  le_trans h (by exact_mod_cast hBC)

end periodic_point_monotone_3

open periodic_point_monotone_3 in
theorem periodic_point_instance : periodic_point_monotone_3 := by
  intro twisted_period_equiv hMin F _ _ B hB δ hδ f
  by_cases h2 : f.bounded_degenerate_points 2
  · exact periodic_point_monotone h2 (by omega)
  · obtain ⟨g, M, hfg, hg⟩ := hMin F δ f h2
    exact periodic_point_monotone ((twisted_period_equiv F δ f g M (B δ) hfg).mp (hB δ hδ g hg)) (by omega)

end bounded_height_framework.height_conjectures_and_cross_ratio.equal_sums_powers_main
