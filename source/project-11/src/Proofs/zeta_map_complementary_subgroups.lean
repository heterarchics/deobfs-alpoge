module
public import Proofs.strict_order_induction
public import Proofs.gaussian_projection_measure

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} {ζ : cost_structure p m → M.F} {A A' N N' : cost_structure p m}

namespace zeta_modular_properties
variable (h : zeta_modular_properties m κ ζ)
include h

theorem H_dominates_image (hA : fg_or_eventually A) (hA' : fg_or_eventually A') (c : IsCompl A A') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (ζ A) (ζ A') := by
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, h.mod A A' hA hA', c.sup_eq_top, c.inf_eq_bot, h.top, h.bot, infop_zero_right]

theorem step_bound_transfer (hA : A.FG) (hA' : eventually_in_submodule A') (c : IsCompl A A') (hN : fg_or_eventually N) (e : N = N ⊓ A ⊔ N ⊓ A') :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (ζ A) (ζ A') (ζ N) := by
  refine ((h.H_dominates_image (.inl hA) (.inr hA') c).step_decomposition_iff _).2 ?_
  obtain ⟨e₁, e₂⟩ := distance_complement_decomposition c e
  rcases hN with hN | hN
  · rw [h.inner_product_formula N A hN hA, h.pairing_self_intersection_formula N A' hN hA', e₁, add_neg_cancel]
  · rw [dist_symm_normed_cone_structure, h.pairing_self_intersection_formula A N hA hN, h.pairing_two_elements_formula N A' hN hA', e₂, neg_add_cancel]

theorem zeta_map_compl_le_sup (hA : A.FG) (hA' : eventually_in_submodule A') (c : IsCompl A A') (hN : fg_or_eventually N) (e : N ≤ A ∨ N ≤ A') :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (ζ A) (ζ A') (ζ N) := by
  refine h.step_bound_transfer hA hA' c hN (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  exact e.elim (fun e => le_sup_of_le_left (le_inf le_rfl e)) fun e => le_sup_of_le_right (le_inf le_rfl e)

theorem zeta_map_compl_dual (hA : A.FG) (hA' : eventually_in_submodule A') (c : IsCompl A A') (hN : fg_or_eventually N) (e : A ≤ N ∨ A' ≤ N) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (ζ A) (ζ A') (ζ N) := by
  refine h.step_bound_transfer hA hA' c hN ?_
  rcases e with e | e
  · rw [inf_eq_right.2 e, inf_comm, ← sup_inf_assoc_of_le _ e, c.sup_eq_top, top_inf_eq]
  · rw [inf_eq_right.2 e, sup_comm, inf_comm, ← sup_inf_assoc_of_le _ e, c.symm.sup_eq_top, top_inf_eq]

theorem zeta_map_disjoint_add (hN : fg_or_eventually N) (hN' : fg_or_eventually N') (e : Disjoint N N') : ζ N ⊞₂ ζ N' = ζ (N ⊔ N') := by
  rw [h.mod N N' hN hN', e.eq_bot, h.bot, infop_zero_right]

theorem zeta_map_codisjoint_add (hN : fg_or_eventually N) (hN' : fg_or_eventually N') (e : Codisjoint N N') : ζ N ⊞₂ ζ N' = ζ (N ⊓ N') := by
  rw [h.mod N N' hN hN', e.eq_top, h.top, add2_comm, infop_zero_right]

theorem zeta_fg_squared_equals_kappa_times_log_relative_index (hN : N.FG) : norm_from_origin (ζ N) ^ 2 = κ * log_relative_index N ⊥ := by
  rw [← inner_self_eq_norm_sq_normed_cone_structure_2, h.inner_product_formula N N hN hN, inf_idem]

theorem zeta_span_hyperplane_monotone_sequence (g : transfer_structure_congruence p m) : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun l => ζ (.span _ {probabilistic_independence_bounds.step_update g l})) fun l => ζ (hyp g l) where
  H_dominates_image l := h.H_dominates_image (.inl (Submodule.fg_span_singleton _)) (.inr (hyp_preserves_fg g l)) (span_compl_hyp g l)
  step_bound_transfer l l' := by
    have k := fun {N} => h.zeta_map_compl_le_sup (N := N) (Submodule.fg_span_singleton _) (hyp_preserves_fg g l) (span_compl_hyp g l)
    have k' := fun {N} => h.zeta_map_compl_dual (N := N) (Submodule.fg_span_singleton _) (hyp_preserves_fg g l) (span_compl_hyp g l)
    rcases eq_or_ne l l' with rfl | ne
    · exact ⟨k (.inl (Submodule.fg_span_singleton _)) (.inl le_rfl), k (.inr (hyp_preserves_fg g l)) (.inr le_rfl)⟩
    · exact ⟨k (.inl (Submodule.fg_span_singleton _)) (.inr (Submodule.span_mono (by
          rintro _ rfl; exact ⟨l', ne.symm, rfl⟩))),
        k' (.inr (hyp_preserves_fg g l')) (.inl (Submodule.span_mono (by rintro _ rfl; exact ⟨l, ne, rfl⟩)))⟩
end zeta_modular_properties

namespace zeta_flatness_and_base
variable (h : zeta_flatness_and_base m κ ζ)
include h

theorem zeta_map_finitely_generated_submodule (hN : fg_or_eventually N) : sub_equiv_mapped_inductive (ζ N) :=
  let ⟨g, hg⟩ := hN.exists_of_x
  h.normal g _ (.gen ⟨N, hg, rfl⟩)

theorem zeta_map_vanishes_at_point (hN : fg_or_eventually N) (h0 : ζ N ≠ 0) (a : ℝ) : (ζ N).C_measure_equals {a} = 0 := (h.zeta_map_finitely_generated_submodule hN).zeta_map_vanishes_at_point h0 a
end zeta_flatness_and_base

end entropy_decomposition_determinant.module_map_teichmuller
