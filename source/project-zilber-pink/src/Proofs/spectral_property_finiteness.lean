import Proofs.good_triples_height

set_option autoImplicit false
noncomputable section
namespace good_triples_height
open matrix_quadratic_form_bounds theta_series_lie_algebra approximation_growth_bounds
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem parameter_size_constraints_complexity_degree_bounds.mono {g r M R R' : ℕ} {𝔲 : Sub r} {D : cell_lifting_data g r M 𝔲} (h : parameter_size_constraints_complexity_degree_bounds D R) (l : R ≤ R') : parameter_size_constraints_complexity_degree_bounds D R' :=
  ⟨⟨h.1.1.trans l, h.1.2.trans l⟩, h.2.1.trans l, fun i => (h.2.2.1 i).trans l, h.2.2.2.trans (Submodule.span_mono
    fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 l), c⟩)⟩
theorem counting_function_monotone_in_k {g r N N' : ℕ} {𝔥 : Lie (g + r)} (h : spectral_gap_data 𝔥 N) (l : N ≤ N') : spectral_gap_data 𝔥 N' :=
  let ⟨γ, a, b⟩ := h
  ⟨γ, a, b.trans (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 l), c⟩)⟩

def tate_curve_property : Prop := ∀ g M, OpSubgroupStructure 9 g M → growth_param_conditions M ∧ OpSubgroupStructure 7 g M ∧ ∀ r 𝔲 (D : cell_lifting_data g r M 𝔲),
  F.Spec (extended_siegel_domain g r) D.θ D.is_toric_image_set D.closure_transfer_across_spans D.bound_predicate (epsilon_M M) ∧ ∀ R, size_bound_condition_good_triples_height g r M R → D.bound_predicate (extended_siegel_domain g r) (E 9 R)

theorem main_consequence_finiteness_and_bound (auxiliary_complex_matrix_G_result : complex_matrix_G) (main_existence_with_rank : tate_curve_property) (pt : auxiliary_growth_bound_statement) (dg : bounded_counting_condition) (all : transfer_from_height_to_finiteness) : instantiated_finiteness_property := by
  intro g M lv r 𝔲 D R amf_construction
  obtain ⟨bM, choice_b_le_T, s⟩ := main_existence_with_rank g M lv
  have h_block_diag_support : growth_param_conditions R := (bM.E 95).mono amf_construction.1.1
  have monomial_to_poly : ∀ S N N', N ≤ N' → D.bound_predicate S N → D.bound_predicate S N' := fun S N N' l ⟨𝔥, T, a, b, c⟩ => ⟨𝔥, T, a, counting_function_monotone_in_k b l, c⟩
  have p := pt g M lv r 𝔲 D _ (amf_construction.mono (E_geq_R_monotone_lower_bound 1 R))
  beta_reduce at p
  rw [E_add_cancel] at p
  have l : ∀ {k}, k ≤ 30 → E k R ≤ E (600 * ((g + r) ^ 2 + 2) + 1) R := fun h => E_mono_left (by omega) R
  have h := all _ _ _ _ _ _ _ _ _ R _ D.model (s r 𝔲 D).1 h_block_diag_support (by simpa using amf_construction.2.1) (E_geq_R_monotone_lower_bound _ R)
    (monomial_to_poly _ _ _ (l (by norm_num)) ((s r 𝔲 D).2 R amf_construction.1))
    (fun S ⟨𝔥, T, a, _, c⟩ => let ⟨N, b⟩ := (auxiliary_complex_matrix_G_result g r).1 𝔥; ⟨N, 𝔥, T, a, b, c⟩) monomial_to_poly (fun N => by
      have u := Nat.pow_le_pow_right (show 0 < N + 2 by omega) (l le_rfl)
      obtain ⟨a, b⟩ := dg g M choice_b_le_T r 𝔲 D R amf_construction N
      refine ⟨a.trans u, fun S x y c => ?_⟩
      obtain ⟨P, p1, ⟨⟨k, matrix_right_inverse, matrix_left_inverse⟩, p2⟩, two_pow_le_ack_three⟩ := b S x y c
      exact ⟨P, p1, ⟨⟨k, matrix_right_inverse.trans u, matrix_left_inverse⟩, p2⟩, two_pow_le_ack_three⟩) p
  rw [E_add_cancel] at h
  intro μ hμ 𝒢 h𝒢 a d H ha
  obtain ⟨ω, a1, a2⟩ := h μ hμ 𝒢 h𝒢 a d H ha
  refine ⟨ω, a1.trans (pow_le_pow_right₀ ?_ (E_mono_left (by omega) R)), a2⟩
  obtain ⟨k, _, y, -, -, h⟩ := ha
  have : 0 ≤ height_bounds_and_theta_series_approximation.ht y := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) d]

end good_triples_height
