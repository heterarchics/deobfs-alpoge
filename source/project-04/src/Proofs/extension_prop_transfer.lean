import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

theorem extension_prop_theorem : extension_prop := by
  intro step_matrix_sub n X _ U _ C a hp
  have existence_special_eigenvector : ∀ (x : U.Ω) (η : main_multivariable_approximation.complex_vector_main_multivariable_approximation n), C.p x = pair_shift a η →
      (x : X) ∈ (U.slice a).Ω ∧ (U.slice a).p (x : X) = η := by
    intro x η hx
    have h : U.p (x : X) = pair_shift a η := by rw [← hp]; exact hx
    refine ⟨⟨x.2, ?_⟩, ?_⟩
    · rw [h]; simp [pair_shift]
    · show Fin.tail (U.p (x : X)) = η
      rw [h]; simp [pair_shift]
  refine ⟨fun f hf O σ hσ => ?_, fun g g' hg => ?_⟩
  · obtain ⟨hO, -, hc, h_sigma_cond_2⟩ := hσ
    have he : Continuous (pair_shift a) := ((step_matrix_sub n a).2.1).continuous
    have hs : (U.slice a).local_section (pair_shift a ⁻¹' O) (fun η => (σ (pair_shift a η) : X)) := by
      refine ⟨hO.preimage he, ?_, fun η hη => existence_special_eigenvector _ η (h_sigma_cond_2 _ hη)⟩
      exact continuous_subtype_val.comp_continuousOn
        (hc.comp he.continuousOn (fun η hη => hη))
    exact hf _ _ hs
  · unfold measurable_fibration_structure.fiber_sum_integral structure_with_polynomial_data.top_val
    refine MeasureTheory.lintegral_mono fun η => ?_
    have hmem : ∀ x : C.p ⁻¹' {pair_shift a η}, ((x : U.Ω) : X) ∈ (U.slice a).fiber_of_p η := by
      intro x
      obtain ⟨h1, h2⟩ := existence_special_eigenvector (x : U.Ω) η x.2
      exact ⟨h1, h2⟩
    let i : C.p ⁻¹' {pair_shift a η} → (U.slice a).fiber_of_p η := fun x => ⟨((x : U.Ω) : X), hmem x⟩
    have hi : Function.Injective i := by
      intro x y hxy
      simp only [i, Subtype.mk.injEq] at hxy
      exact Subtype.ext (Subtype.ext hxy)
    calc ∑' x : C.p ⁻¹' {pair_shift a η}, g x
        ≤ ∑' x : C.p ⁻¹' {pair_shift a η}, g' (i x : X) := ENNReal.tsum_le_tsum fun x => hg x
      _ ≤ ∑' y : (U.slice a).fiber_of_p η, g' y :=
          ENNReal.tsum_comp_le_tsum_of_injective hi (fun y : (U.slice a).fiber_of_p η => g' y)

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
