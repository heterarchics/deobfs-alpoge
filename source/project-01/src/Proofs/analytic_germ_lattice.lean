import Mathlib
import Proofs.mobius_upper_half_plane_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.P

open Filter Topology UpperHalfPlane Metric exponential_theta_surjectivity_bounds
open scoped MatrixGroups Modular

theorem secondary_main_result_analytic_germ_lattice_correspondence (hJ1 : galois_sum_bound) (hJ2 : s_unit_equation_bound) (h_fourth_chosen : least_value_vanishing) : almost_finite_zeros := by
  classical
  intro n V ⟨i, hi⟩
  obtain ⟨Y, q_expansion_image_ball, h_image_ball, h_fourth_component_5, q_expansion_ball, -⟩ := h_fourth_chosen.2 n V i hi
  choose h_decomp_23 h_factorization_2 algebraic_dependence_decomposition h_class_preserves h_preserves_equiv h_preserves_equiv_2 class_preserves_extra using h_fourth_chosen.1 n V i hi
  let U : ℂ → Set ℂ := fun z0 => if h : z0 ∈ upper_half_plane_abc_analytic_foundation then ball z0 (h_decomp_23 z0 h) else Set.univ
  let K : Set ℂ := UpperHalfPlane.coe '' ModularGroup.truncatedFundamentalDomain Y
  have hK : IsCompact K :=
    (ModularGroup.isCompact_truncatedFundamentalDomain Y).image UpperHalfPlane.continuous_coe
  have h_uniform_zero_bound : K ⊆ upper_half_plane_abc_analytic_foundation := by
    rintro _ ⟨τ, -, rfl⟩
    exact τ.im_pos
  obtain ⟨t, weighted_sum_bound_sieve_approximation_implications, hcov⟩ := hK.elim_nhds_subcover U (fun z0 norm_nonneg_z => by
    have h := h_uniform_zero_bound norm_nonneg_z
    simp only [U, dif_pos h]
    exact ball_mem_nhds z0 (h_factorization_2 z0 h))
  let abelian_module_periodicity_structure : ℂ → Set (analytic_data_structure n) := fun z0 => if h : z0 ∈ upper_half_plane_abc_analytic_foundation then algebraic_dependence_decomposition z0 h else ∅
  refine ⟨q_expansion_image_ball ∪ ⋃ z0 ∈ t, abelian_module_periodicity_structure z0, ?_, ?_, ⋃ z0 ∈ t, {x | x ∈ V.V ∧ x i = upper_half_part z0}, ?_, ?_⟩
  · refine h_image_ball.union (t.finite_toSet.biUnion fun z0 _ => ?_)
    simp only [abelian_module_periodicity_structure]
    split_ifs with h
    exacts [h_class_preserves z0 h, Set.finite_empty]
  · intro β hβ
    rcases hβ with hβ | hβ
    · exact (h_fourth_component_5 β hβ).1
    · simp only [Set.mem_iUnion] at hβ
      obtain ⟨z0, -, hβ⟩ := hβ
      simp only [abelian_module_periodicity_structure] at hβ
      split_ifs at hβ with h
      · exact h_preserves_equiv z0 h β hβ
      · exact absurd hβ (Set.notMem_empty _)
  · exact t.finite_toSet.biUnion fun z0 _ => V.fibre i hi (upper_half_part z0)
  · intro x hx
    obtain ⟨h_intro_68, g_nonzero_tau⟩ := hJ2 (x i)
    obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd h_intro_68
    have hτ : j_invariant_abc_analytic_foundation (g • h_intro_68) = x i := by rw [(hJ1.2.1 g h_intro_68).1, g_nonzero_tau]
    let z : Fin n → ℂ := fun k =>
      if k = i then ((g • h_intro_68 : ℍ) : ℂ) else ((Classical.choose (hJ2 (x k)) : ℍ) : ℂ)
    have h_mem_18 : ∀ k, z k ∈ upper_half_plane_abc_analytic_foundation := by
      intro k
      simp only [z]
      split_ifs
      exacts [(g • h_intro_68).im_pos, (Classical.choose (hJ2 (x k))).im_pos]
    have eval2_eq_upper_half : componentwise_lift z = x := by
      funext k
      simp only [componentwise_lift, z]
      split_ifs with hk
      · subst hk
        rw [j_invariant_coeq, hτ]
      · rw [j_invariant_coeq, Classical.choose_spec (hJ2 (x k))]
    have hzi : z i = ((g • h_intro_68 : ℍ) : ℂ) := by simp [z]
    have hxV : componentwise_lift z ∈ V.V := eval2_eq_upper_half ▸ hx
    have key : ∀ β : analytic_data_structure n, ∀ u ∈ R, ∀ γ : Fin n → SL(2, ℤ), z = H_det_one γ (β.β u) →
        x ∈ componentwise_lift '' (β.β '' R) := by
      intro β u hu γ h
      refine ⟨β.β u, ⟨u, hu, rfl⟩, ?_⟩
      rw [← eval2_eq_upper_half, h, product_j_invariant hJ1 γ (fun k => beta_maps_upper_half_plane β (R_subset hu) k)]
    by_cases hY : Y < (g • h_intro_68).im
    · obtain ⟨β, hβ, u, hu, γ, -, h⟩ := q_expansion_ball z h_mem_18 hxV (by rw [hzi]; exact hY)
      exact Or.inr (Set.mem_biUnion (Or.inl hβ) (key β u hu γ h))
    · have h_quaternion_member : ((g • h_intro_68 : ℍ) : ℂ) ∈ K := ⟨g • h_intro_68, ⟨hg, not_lt.mp hY⟩, rfl⟩
      have h0 := hcov h_quaternion_member
      simp only [Set.mem_iUnion] at h0
      obtain ⟨z0, h_z0, norm_nonneg_z⟩ := h0
      have h_sieve_bound_5 := h_uniform_zero_bound (weighted_sum_bound_sieve_approximation_implications z0 h_z0)
      simp only [U, dif_pos h_sieve_bound_5] at norm_nonneg_z
      by_cases heq : ((g • h_intro_68 : ℍ) : ℂ) = z0
      · left
        exact Set.mem_biUnion h_z0 ⟨hx, by rw [← heq, j_invariant_coeq, hτ]⟩
      · have h1 : 0 < ‖z i - z0‖ := by
          rw [hzi]
          exact norm_pos_iff.mpr (sub_ne_zero.mpr heq)
        have h2 : ‖z i - z0‖ < h_decomp_23 z0 h_sieve_bound_5 := by
          rw [hzi, ← dist_eq_norm]
          exact norm_nonneg_z
        obtain ⟨β, hβ, u, hu, γ, -, h⟩ := h_preserves_equiv_2 z0 h_sieve_bound_5 z h_mem_18 hxV h1 h2
        refine Or.inr (Set.mem_biUnion (Or.inr ?_) (key β u hu γ h))
        exact Set.mem_biUnion h_z0 (by simp only [abelian_module_periodicity_structure, dif_pos h_sieve_bound_5]; exact hβ)

end abc_analytic_foundation.P
