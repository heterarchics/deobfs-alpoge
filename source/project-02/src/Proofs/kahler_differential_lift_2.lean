import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace main_theorem_holds_2

theorem kaehler_differential_in_span_range_delta {F K : Type} [Field F] [Field K] [Algebra F K] (δ : Derivation F K K)
    (P : ValuationSubring K) (hF : ∀ c : F, algebraMap F K c ∈ P) (hδ : ∀ f ∈ P, δ f ∈ P)
    {ω : Ω[K⁄F]} (hω : ω ∈ kaehler_submodule_span_bounded_height_framework F (P : Set K)) : δ.liftKaehlerDifferential ω ∈ P := by
  unfold kaehler_submodule_span_bounded_height_framework at hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    exact mul_mem hc (hδ u hu)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [← algebraMap_smul K a x, LinearMap.map_smul, smul_eq_mul]
    exact mul_mem (hF a) hx

end main_theorem_holds_2

theorem main_theorem_holds_2 : germ_to_derivation_implication := by
  intro h_admissible h_intro_111 M Γ s z hs
  simp only [intermediate_submodule_field_extension_valuation, Submodule.mem_iInf]
  intro Q hQ
  obtain ⟨A, hA⟩ := h_admissible M Γ Q hQ
  obtain ⟨c, hc, hermitian_matrix_eq, -⟩ := hA.local_deriv_bound
  have c_in_span : (c.1 : Set M.K) ⊆ Γ.V := fun x hx => hA.le (hermitian_matrix_eq hx)
  obtain ⟨-, h_indexed_eq, -⟩ := M.atlas.local_deriv_bound c hc
  obtain ⟨δ, -, -, h_p_bound_2, -, h_main_bound_4⟩ := h_intro_111 M Γ ⟨c.2, c_in_span h_indexed_eq⟩ c hc c_in_span rfl
  obtain ⟨f', hf', hDz⟩ := h_main_bound_4 z
  have hsA : s.1 * f'.1 ∈ A := by
    obtain ⟨a, ha, h_succ_le_pow_two⟩ := hA.normal (s.1 * f'.1) (fun P hP h_sigma_3 => by
      simp only [intermediate_submodule_field_extension_valuation, Submodule.mem_iInf] at hs
      have h1 := main_theorem_holds_2.kaehler_differential_in_span_range_delta δ P hP (h_p_bound_2 P hP (fun x hx => h_sigma_3 (hermitian_matrix_eq hx)))
        (hs P hP)
      rwa [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, ← hf',
        smul_eq_mul] at h1)
    exact hA.countable_intersection_nonempty _ (mul_mem s.2 f'.2) a ha h_succ_le_pow_two
  rw [hDz, smul_smul, ← map_mul]
  apply Submodule.subset_span
  refine ⟨Γ.ρ (s * f'), ?_, Γ.ρ ⟨c.2, c_in_span h_indexed_eq⟩, ?_, rfl⟩
  · rw [← hA.image]; exact ⟨s * f', hsA, rfl⟩
  · rw [← hA.image]; exact ⟨_, hermitian_matrix_eq h_indexed_eq, rfl⟩

end bounded_height_framework.smooth_proper_integral_curve
