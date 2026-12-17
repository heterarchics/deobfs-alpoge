module
public import Proofs.graded_complex_coefficient_chain

public section

namespace bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous

variable {ι B κ : Type*}

private lemma coeff_support_vertex_step [Fintype ι] [LinearOrder ι] [CommRing B]
    {vertex : (ι → ℤ) → ι} {c : Finset ι → κ → add_monoid_algebra_int_indexed ι B} {K : Finset ι} {l : κ}
    {a : ι → ℤ} (ha : a ∈ (boundary_operator vertex c K l).coeff.support) :
    vertex a ∉ K ∧ a ∈ (c (insert (vertex a) K) l).coeff.support := by
  rw [Finsupp.mem_support_iff] at ha ⊢
  simp only [boundary_operator, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.onFinset_apply] at ha
  by_cases boolean_component_weight : vertex a ∈ K
  · simp [boolean_component_weight] at ha
  · exact ⟨boolean_component_weight, fun h0 => ha (by simp [boolean_component_weight, h0])⟩

private lemma index_of_nonneg_entry (i₀ : ι) {a : ι → ℤ} (h : ∃ i, 0 ≤ a i) :
    0 ≤ a (select_vertex i₀ a) := by
  simpa [select_vertex, h] using h.choose_spec

theorem decrease_step_property_graded_flatness_complex_3 : decrease_step_property_graded_flatness_complex_2 := by
  intro ι B κ _ _ _ i₀ n μ c hc hμ hneg
  refine ⟨⟨fun K hK => ?_, fun K l a ha i hi => ?_⟩, fun K l a ha => ?_⟩
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 hK
    obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.2 (AddMonoidAlgebra.coeff_eq_zero.not.2 hl)
    obtain ⟨boolean_component_weight, ha⟩ := coeff_support_vertex_step ha
    have hcard := hc.card_eq (insert (select_vertex i₀ a) K) fun h0 => by simp [h0] at ha
    rw [Finset.card_insert_of_notMem boolean_component_weight] at hcard
    omega
  · obtain ⟨-, ha⟩ := coeff_support_vertex_step ha
    by_cases hiv : i = select_vertex i₀ a
    · exact hiv ▸ index_of_nonneg_entry i₀ (hneg _ l a ha)
    · exact hc.atom_in_empty_support _ l a ha i (by simp [hiv, hi])
  · exact hμ _ l a (coeff_support_vertex_step ha).2

end bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous
