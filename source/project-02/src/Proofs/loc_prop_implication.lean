import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem loc_prop_16_implication_chain : local_prop_five_hypothesis_implication_b := by
  intro T h_finrank_le_s h_alg_indep_basis h_intro_112 L Ω F _ _ _ _ _ _ t hB X b S M hM P hP
  have hm := T.loc.fill L Ω F t hB X b S M hM
  have schanuel_style_algebraicity := h_alg_indep_basis L Ω F t hB X b S M hM 2
  have degree_d_poly_rep := h_intro_112 L Ω F t hB X b S M hM
  have hl : ∀ β : P, ∃ ξ : F →ₗ[Ω] Ω, ∀ a ∈ M.computable_with_exp_bound β.1, (par_span_condition M β.1 a ↔ b.1 (ξ a) ≤ 1) := by
    intro β
    obtain ⟨l, -, hl⟩ := degree_d_poly_rep β.1 (hP β.2)
    obtain ⟨c, hc⟩ := hm.group (S.H_dominates_image β.1).1 (M.par β.1)
    obtain ⟨c', h_ratio_bound_7, -, hc'⟩ := (hM.par β.1).2.2 (hP β.2)
    have embed_extended_into_augmented : M.par β.1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hc'
      exact h_ratio_bound_7 ((algebraMap Ω F).injective (hc'.symm.trans (map_zero _).symm))
    have hbc : b.1 c ≠ 0 := by
      rw [← hc]
      exact (Valuation.ne_zero_iff _).mpr embed_extended_into_augmented
    refine ⟨c⁻¹ • l, fun a ha => ?_⟩
    rw [(hl a ha).2, hc, LinearMap.smul_apply, smul_eq_mul, map_mul, map_inv₀,
      inv_mul_le_iff₀ (pos_iff_ne_zero.mpr hbc), mul_one]
  choose ξ hξ using hl
  set η : P → F →ₗ[Ω] Ω := fun β => (ξ β).comp (LinearMap.mulRight Ω (M.gen X β.1 ^ 2)) with hη
  set ν : F → ℝ≥0 := frame_sup_norm_reduced_basis_valuation X 2 b.1 ⊔ fun v => Finset.univ.sup fun a => b.1 (η a v) with hν
  have derivation_valuation_transfer_from_hypotheses : has_orthogonal_basis b.1 (frame_sup_norm_reduced_basis_valuation X 2 b.1) (X.R 2 0) := by exact_mod_cast schanuel_style_algebraicity.2.1
  have h_intro_var_32 : has_orthogonal_basis b.1 ν (X.R 2 0) := h_finrank_le_s Ω F P b.1 (frame_sup_norm_reduced_basis_valuation X 2 b.1) (X.R 2 0) η derivation_valuation_transfer_from_hypotheses
  have key : ∀ q ∈ X.R 2 0, (q ∈ special_element_set_scheme_height_bounds_3 X b.1 M P ↔ ν q ≤ 1) := by
    intro q hq
    rw [membership_characterization_localization_main_results, hν, Pi.sup_apply, sup_le_iff, Finset.sup_le_iff]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      have hb : q ∈ bounded_degree_set X b.1 2 := ⟨by exact_mod_cast hq, by exact_mod_cast h1⟩
      refine ⟨h1, fun a _ => ?_⟩
      exact (hξ a _ ((schanuel_style_algebraicity.1 q).mp hb a.1)).mp (h2 a.1 a.2)
    · rintro ⟨h1, h2⟩
      have hb : q ∈ bounded_degree_set X b.1 2 := ⟨by exact_mod_cast hq, by exact_mod_cast h1⟩
      refine ⟨hb, fun β hβ => ?_⟩
      exact (hξ ⟨β, hβ⟩ _ ((schanuel_style_algebraicity.1 q).mp hb β)).mpr (h2 ⟨β, hβ⟩ (Finset.mem_univ _))
  obtain ⟨r, e, h_deformation, h_witness_3⟩ := h_intro_var_32
  have heR : ∀ i, e i ∈ X.R 2 0 := fun i => h_deformation ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_result_31 : ∀ i, e i ∈ special_element_set_scheme_height_bounds_3 X b.1 M P := fun i => (key _ (heR i)).mpr (h_witness_3.apply i).le
  have hAint : ∀ q ∈ special_element_set_scheme_height_bounds_3 X b.1 M P, ∃ a : Fin r → Ω, (∀ i, b.1 (a i) ≤ 1) ∧ q = ∑ i, a i • e i := by
    intro q h_coeff_bounded
    have q_ne_zero_x : q ∈ X.R 2 0 := h_coeff_bounded.1
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (h_deformation ▸ q_ne_zero_x)
    refine ⟨a, fun i => ?_, rfl⟩
    have h1 := (key _ q_ne_zero_x).mp h_coeff_bounded
    rw [h_witness_3 a] at h1
    exact (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ i)).trans h1
  have hG : orthogonal_basis b.1 (norm_closure b.1 (special_element_set_scheme_height_bounds_3 X b.1 M P)) e :=
    T.gauge Ω F b.1 _ r e h_witness_3.linear_independent_preserved h_result_31 hAint
  refine ⟨⟨r, e, h_deformation, hG⟩, fun q hq => ?_⟩
  have heq : norm_closure b.1 (special_element_set_scheme_height_bounds_3 X b.1 M P) q = ν q := by
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (h_deformation ▸ hq)
    rw [hG a, h_witness_3 a]
  rw [heq]
  exact (key q hq).symm

end bounded_height_framework.scheme_height_bounds.Loc
