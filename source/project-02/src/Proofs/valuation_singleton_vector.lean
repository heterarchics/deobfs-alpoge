import Proofs.reduced_basis_valuation

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_singleton_vector

open scoped NNReal

theorem valuation_of_singleton_vector {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (μ : V → ℝ≥0) (v : V) :
    atom_2 Ω μ ![v] = μ v := by
  have hg : ∀ g : Matrix.SpecialLinearGroup (Fin 1) Ω, g.1 0 0 = 1 := fun g => by
    have h := g.2
    rwa [Matrix.det_fin_one] at h
  have hc : ∀ g : Matrix.SpecialLinearGroup (Fin 1) Ω,
      ∏ i, μ (∑ j, g.1 i j • (![v] : Fin 1 → V) j) = μ v := fun g => by
    simp [hg g]
  unfold atom_2
  simp only [hc, ciInf_const]

end bounded_height_framework.reduced_basis_valuation.valuation_singleton_vector

namespace bounded_height_framework.reduced_basis_valuation

open valuation_singleton_vector

theorem implication_chain_prop_i_theorem : prop_i_reduced_basis_valuation := by
  intro _ _ hSub h_phi_3 L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν W v hW frame_derivative_formula cons_le_sum_pairs
  have h_deformation : Submodule.span Ω (Set.range ![v]) = Ω ∙ v := by
    rw [Set.range_unique]; rfl
  have has_deriv_at_smul_single : admissible_norm ν (Ω ∙ v) :=
    hSub L Ω t hb V V' V'' ν W _ hW ((Submodule.span_singleton_le_iff_mem v W).2 frame_derivative_formula)
  have hli : LinearIndependent Ω ![v] := linearIndependent_unique_iff.2 cons_le_sum_pairs
  obtain ⟨hs, total_coeff_degree, -, -⟩ := h_phi_3 L Ω t hb V V' V'' ν 1 ![v] (h_deformation ▸ has_deriv_at_smul_single) hli
  simp only [valuation_of_singleton_vector] at hs total_coeff_degree
  exact ⟨hs, h_deformation ▸ total_coeff_degree⟩

end bounded_height_framework.reduced_basis_valuation
