module
public import Proofs.sextic_lift_chain

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open Complex valuation_log_height_conjectures

private theorem isometry_preserves_bounded_rational_distance {α β : Type} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (e : α ≃ᵢ β) {g : ℕ} {p q : α} : dist_is_bounded_rational g (e p) (e q) ↔ dist_is_bounded_rational g p q := by
  simp only [dist_is_bounded_rational, e.dist_eq]

private theorem isometry_preserves_crossing_property {α β : Type} [PseudoMetricSpace α]
    [PseudoMetricSpace β] (e : α ≃ᵢ β) {n g b : ℕ} {S Γ : Set β}
    (h : crossing_property_algebraic_height_bounds_2 n g b (e ⁻¹' S) (e ⁻¹' Γ)) : crossing_property_algebraic_height_bounds_2 n g b S Γ := by
  rintro u w ⟨hu, h_subset_7, h_valuation_bounds⟩ hw w_in_s hwu z hz i
  have hbase : injective_points_in_set_with_pairwise_property g (e ⁻¹' S ∩ e ⁻¹' Γ) (e.symm ∘ u) :=
    ⟨e.symm.injective.comp hu, fun i ↦ by simpa using h_subset_7 i,
      fun i j ↦ by simpa [isometry_preserves_bounded_rational_distance] using (isometry_preserves_bounded_rational_distance e.symm).2 (h_valuation_bounds i j)⟩
  have box_extension_bound : all_points_satisfy_pairwise_property g (Set.range (e.symm ∘ w)) (e.symm ∘ u) := by
    rintro _ ⟨j, rfl⟩ i
    exact (isometry_preserves_bounded_rational_distance e.symm).2 (hwu (w j) ⟨j, rfl⟩ i)
  have key := h (e.symm ∘ u) (e.symm ∘ w) hbase (e.symm.injective.comp hw)
    (fun j ↦ by simpa using w_in_s j) box_extension_bound (e.symm z) (by simpa using hz) i
  simpa using (isometry_preserves_bounded_rational_distance e.symm).1 key

theorem conditions_imply_pair : conditions_imply_pair_2 := by
  intro G
  let e : ℂ ≃ᵢ EuclideanSpace ℝ (Fin 2) := orthonormalBasisOneI.repr.toIsometryEquiv
  have hS {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : rational_distance_set S) :
      pairwise_rational_distance (e ⁻¹' S) := by
    intro z hz w hw
    obtain ⟨t, ht⟩ := hS _ hz _ hw
    exact ⟨t, by rw [← dist_eq_norm, ← e.dist_eq, ht]⟩
  refine ⟨fun hL g S hRS a b c hab ↦ ?_, fun hC g S hRS c r hr ↦ ?_⟩
  · have has_deriv_at_smul_single : e ⁻¹' line_set_valuation_log_height_conjectures a b c = real_line_in_complex a b c := by
      ext z
      simp [line_set_valuation_log_height_conjectures, real_line_in_complex, e]
    exact isometry_preserves_crossing_property e (has_deriv_at_smul_single ▸ hL g _ (hS hRS) a b c hab)
  · have h_sphere_bound : e ⁻¹' Metric.sphere c r = Metric.sphere (e.symm c) r := by
      ext z
      rw [Set.mem_preimage, Metric.mem_sphere, Metric.mem_sphere, ← e.dist_eq,
        e.apply_symm_apply]
    exact isometry_preserves_crossing_property e (h_sphere_bound ▸ hC g _ (hS hRS) (e.symm c) r hr)

end valuation_height_bounds_4.algebraic_height_bounds
