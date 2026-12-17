module

public import Proofs.submodule_transfer_iso

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace spectral_character_approximation.matroid_extension.tendsto_preserves_ball_containment

open entropy_decomposition_determinant

theorem property_preserved_under_tendsto {T : ring_like_structure_on_relation} {x : ℕ → T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} {x₀ : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X}
    (hx : Tendsto x atTop (𝓝 x₀)) {φ : ℝ} (hb : ∀ k, T.main_estimates_and_descent (x k).pt.1 φ) :
    T.main_estimates_and_descent x₀.pt.1 φ := by
  have hd : Tendsto (fun k => ENNReal.ofReal (dist (x k) x₀)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_iff_dist_tendsto_zero.mp hx)
  have hrel : ∀ k, T.rel (x k).pt.1 x₀.pt.1 ≤ ENNReal.ofReal (dist (x k) x₀) ∧
      T.rel x₀.pt.1 (x k).pt.1 ≤ ENNReal.ofReal (dist (x k) x₀) := fun k =>
    ⟨(ENNReal.le_ofReal_iff_toReal_le (admissible_lattice_structure_entropy_decomposition_determinant_3.rel_C_L_finite (x k).pt x₀.pt) dist_nonneg).mpr
        (ring_like_structure_on_relation.relation_bounded_by_distance (x k) x₀),
      (ENNReal.le_ofReal_iff_toReal_le (admissible_lattice_structure_entropy_decomposition_determinant_3.rel_C_L_finite x₀.pt (x k).pt) dist_nonneg).mpr
        (by rw [dist_comm]; exact ring_like_structure_on_relation.relation_bounded_by_distance x₀ (x k))⟩
  constructor
  · apply T.strict
    refine le_antisymm (ge_of_tendsto' hd fun k => ?_) zero_le
    calc T.rel (T.power_2 φ T.o) x₀.pt.1
        ≤ T.rel (T.power_2 φ T.o) (x k).pt.1 + T.rel (x k).pt.1 x₀.pt.1 :=
          distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _ _
      _ = T.rel (x k).pt.1 x₀.pt.1 := by rw [T.rel_zero_of_le (hb k).1, zero_add]
      _ ≤ _ := (hrel k).1
  · apply T.strict
    refine le_antisymm (ge_of_tendsto' hd fun k => ?_) zero_le
    calc T.rel x₀.pt.1 (T.power_2 (-φ) T.o)
        ≤ T.rel x₀.pt.1 (x k).pt.1 + T.rel (x k).pt.1 (T.power_2 (-φ) T.o) :=
          distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _ _
      _ = T.rel x₀.pt.1 (x k).pt.1 := by rw [T.rel_zero_of_le (hb k).2, add_zero]
      _ ≤ _ := (hrel k).2

end spectral_character_approximation.matroid_extension.tendsto_preserves_ball_containment
