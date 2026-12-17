import Proofs.discriminant_height_main

open MeasureTheory Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure

private theorem finite_intersection_of_dense_opens_is_dense {Y : Type} [TopologicalSpace Y] {N : ℕ} (D : Fin N → Set Y)
    (hopen : ∀ γ, IsOpen (D γ)) (h_second_component_14 : ∀ γ, Dense (D γ)) : Dense (⋂ γ, D γ) := by
  have key : ∀ s : Finset (Fin N), IsOpen (⋂ γ ∈ s, D γ) ∧ Dense (⋂ γ ∈ s, D γ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.set_biInter_insert]
      exact ⟨(hopen a).inter ih.1, (h_second_component_14 a).inter_of_isOpen_left ih.2 (hopen a)⟩
  simpa using (key Finset.univ).2

theorem common_zeros_implies_opaque_conclusion : common_zeros_implies_opaque := by
  intro f_is_additive n N X _ U V J hU hV
  obtain ⟨valid_branch_chart_2, hconn⟩ := hU
  obtain ⟨-, -, -, -, -, hcont, hident, -⟩ := f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X U valid_branch_chart_2
  choose h infimum_related_value sym_implies _ using fun γ => (hV γ).2.2.1
  have kernel_nonzero : ∀ γ, ∃ x ∈ U.Ω, h γ x ≠ 0 := fun γ => by
    obtain ⟨x, hx⟩ := (hV γ).2.1
    rw [sym_implies γ] at hx
    exact ⟨x, hx⟩
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ γ, U.Ω ⊆ closure {x ∈ U.Ω | h γ x ≠ 0} ∧ volume (U.p '' {x ∈ U.Ω | h γ x = 0}) = 0 :=
    fun γ => hident hconn.isPreconnected (h γ) (infimum_related_value γ).1 (kernel_nonzero γ)
  have hc : ∀ γ, ContinuousOn (h γ) U.Ω := fun γ => hcont _ (infimum_related_value γ).1
  refine ⟨?_, ?_, ?_⟩
  · refine measure_mono_null ?_ (measure_iUnion_null fun γ => (house_zero_eq_zero_house_function_and_theta_polynomials γ).2)
    rintro _ ⟨x, ⟨hx, γ, h_sep_property⟩, rfl⟩
    refine mem_iUnion.2 ⟨γ, x, ⟨hx, ?_⟩, rfl⟩
    by_contra h0
    exact h_sep_property (by rw [sym_implies γ]; exact ⟨hx, h0⟩)
  · intro γ x hx
    rw [sym_implies γ] at hx ⊢
    filter_upwards [self_mem_nhdsWithin, (hc γ x hx.1).eventually_ne hx.2] with y hy hy' using ⟨hy, hy'⟩
  · intro X' _ π e hπ z hz
    let D : Fin N → Set U.Ω := fun γ => {y | h γ y ≠ 0}
    have hopen : ∀ γ, IsOpen (D γ) := fun γ => isOpen_ne_fun (hc γ).domRestrict continuous_const
    have h_second_component_14 : ∀ γ, Dense (D γ) := fun γ =>
      Subtype.dense_iff.2 ((house_zero_eq_zero_house_function_and_theta_polynomials γ).1.trans (closure_mono fun x hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩))
    have h_common_result : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (V γ).Ω} := by
      refine (Subtype.dense_iff.1 (finite_intersection_of_dense_opens_is_dense D hopen h_second_component_14)).trans (closure_mono ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y.2, fun γ => by rw [sym_implies γ]; exact ⟨y.2, mem_iInter.1 hy γ⟩⟩
    have height_invariance_under_field_embedding := hπ.1.isLocalHomeomorphOn.map_nhds_eq hz
    have delta_neighborhood := mem_closure_iff_frequently.1 (h_common_result hz)
    rw [← height_invariance_under_field_embedding] at delta_neighborhood
    exact mem_closure_iff_frequently.2 (frequently_map.1 delta_neighborhood)

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
