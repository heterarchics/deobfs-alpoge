import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

theorem cluster_center_implication : cluster_center_existence_implication := by
  intro k hC hH hD hN hV L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE K _ _ _ _ hK B hI n d z e hd hz h_witness_54 m1 double_poly_map implication_chain_7
  have extended_model := k.local_existence_main hb
  obtain ⟨⟨relative_measure_of_cell_submodule, l1⟩, hh⟩ := hH L Ω F t hb hg ρ r E η ξ hE
  obtain ⟨⟨s0, s1⟩, ⟨g_at_base, g1⟩, -⟩ := hh n d hd
  obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := hN L Ω F t hb hg ρ r E η ξ hE K hK B hI
  have hn : (0 : ℝ) < finrank Ω⟮E.X.x⟯ F := by exact_mod_cast (hC L Ω F t hb hg ρ r E η ξ hE).2.1
  have dot := hD L Ω F t hb hg ρ r E η ξ hE K hK B hI n d hd
  have d1 := dot _ _ _ z g_at_base g1 hz m1
  have d2 := dot _ _ _ 0 s0 s1 zero_satisfies_reduced_basis_valuation double_poly_map
  have d3 := dot _ _ _ 0 relative_measure_of_cell_submodule l1 zero_satisfies_reduced_basis_valuation implication_chain_7
  rw [extended_model.integral_axioms_2.zero_2] at d2 d3
  have effective_hilbert_nullstellensatz_char_zero_reduction_valuation : ∀ (ι : Type) [Fintype ι] (s : ι → K), s ≠ 0 → bilinear_form_nonneg_extended_scheme_cofinal_bounds L Ω B (mk_word s) := fun ι _ s hs => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
    rw [mk_word, dif_pos ⟨s i, by simp, hi⟩]
    exact hI.effective_hilbert_nullstellensatz_char_zero_reduction_valuation _
  have h_bilinear_nonneg : ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → bilinear_form_nonneg_extended_scheme_cofinal_bounds L Ω B (mk_word (algebraMap F K ∘ s)) := fun ι _ s hs =>
    effective_hilbert_nullstellensatz_char_zero_reduction_valuation _ _ fun h => hs (funext fun i => by simpa using congrFun h i)
  have hf : bilinear_form_nonneg_extended_scheme_cofinal_bounds L Ω B (ef K t) := effective_hilbert_nullstellensatz_char_zero_reduction_valuation _ _ (Function.ne_iff.2 ⟨0, by simp⟩)
  have polynomial_automorphism_dynamics : B (sigma_embedding_s_component K d) (sigma_embedding_combined t K E d) = 0 :=
    le_antisymm (hI.symm _ _ ▸ nonpos_of_mul_nonpos_right d2 hn) (h_bilinear_nonneg _ _ s0 _ h_witness_54)
  have lF : B (mk_word (algebraMap F K ∘ fun q : E.l => q.1)) (sigma_embedding_combined t K E d) = 0 :=
    le_antisymm (hI.symm _ _ ▸ nonpos_of_mul_nonpos_right d3 hn) (h_bilinear_nonneg _ _ relative_measure_of_cell_submodule _ h_witness_54)
  have main_upper_bound_expression : B (ef K t) (sigma_embedding_combined t K E d) = 0 := by
    have f1 := (hI.def_X F _ rfl _ _ s0).fibre
    have f2 := (hI.def_X F _ rfl _ _ g_at_base).fibre
    rw [s1, divisor_data.divisor_smul_coeff, k.def_X.rank_formula_3] at f1
    rw [g1, divisor_data.divisor_smul_coeff, k.def_X.rank_formula_3] at f2
    refine mul_left_cancel₀ hn.ne' ?_
    rw [sigma_embedding_combined, map_sub, map_add, mul_sub, mul_add, matrix_divisibility_implies_subspace_preservation, sigma_embedding_s_component, f1, f2]
    push_cast
    ring
  have matrix_factorization_inductive : B (sigma_embedding_t_component t K E) (sigma_embedding_combined t K E d) = 0 := by
    rw [sigma_embedding_t_component, LinearMap.map_smul₂, LinearMap.map_sub₂, LinearMap.map_smul₂, lF, main_upper_bound_expression]
    simp
  have hχ : (0 : ℝ) < 2 * genus_2 Ω F - 2 := by
    have : (2 : ℝ) ≤ genus_2 Ω F := by exact_mod_cast hg
    linarith
  obtain ⟨C, hC'⟩ := k.family L Ω F t hb E.X
  refine ⟨fun N hN' => ?_, c1, c2, (mul_pos_iff_of_pos_left hn).1 (matrix_divisibility_implies_subspace_preservation ▸ hχ), ?_, main_upper_bound_expression, ?_, matrix_factorization_inductive, ?_⟩
  · rw [LinearMap.map_add₂, LinearMap.map_smul₂]
    exact add_nonneg (h_bilinear_nonneg _ _ s0 _ hN') (smul_nonneg (Nat.cast_nonneg e) (hf _ hN'))
  · exact nonneg_of_mul_nonneg_right
      ((k.positivity L Ω F t hb hg C).1.trans (hV L Ω F t hb hg ρ r E η ξ hE K hK B hI C hC')) hn
  · rw [LinearMap.map_add₂, LinearMap.map_smul₂, polynomial_automorphism_dynamics, main_upper_bound_expression]
    simp
  · have : B (sigma_embedding_combined t K E d) (sigma_embedding_combined t K E d) = -B (sigma_embedding_combined t K E d) (mk_word (algebraMap F K ∘ fun i : d => i.1.g.2)) := by
      nth_rewrite 2 [sigma_embedding_combined]
      rw [map_sub, map_add, hI.symm _ (sigma_embedding_s_component K d), hI.symm _ (sigma_embedding_t_component t K E), polynomial_automorphism_dynamics, matrix_factorization_inductive]
      ring
    rw [this, neg_le_neg_iff, le_div_iff₀' hn]
    exact d1

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
