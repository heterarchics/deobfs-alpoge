module
public import Proofs.teichmuller_induction_steps
public import Proofs.gaussian_independence

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} {κ : ℝ} {ζ : theta_function_properties_trace_identities_and_valuation_bounds p m → M.F}
  {A A' N N' : theta_function_properties_trace_identities_and_valuation_bounds p m}

namespace zeta_modular_properties
variable (h : zeta_modular_properties m κ ζ)
include h

theorem weight_inverse_exists (hA : fg_or_eventually A) (hA' : fg_or_eventually A') (c : IsCompl A A') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (ζ A) (ζ A') :=
  (h.mod A A' hA hA').trans (by rw [c.sup_eq_top, c.inf_eq_bot, h.top, h.bot, op_zero_right])

theorem transitive_via (hA : A.FG) (hA' : admissible_subgroup_condition A') (c : IsCompl A A') (hN : fg_or_eventually N)
    (e : N = N ⊓ A ⊔ N ⊓ A') : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (ζ A) (ζ A') (ζ N) := by
  refine ((h.weight_inverse_exists (.inl hA) (.inr hA') c).bilinear_form_tau_equivalence _).2 ?_
  obtain ⟨distance_complement, h_last_8⟩ := entropy_complement_decomposition c e
  rcases hN with fg | cof
  · rw [h.inner_product_formula N A fg hA, h.pairing_of_limits_formula N A' fg hA', distance_complement, add_neg_cancel]
  · rw [hermitian_trace_form_symmetric, h.pairing_of_limits_formula A N hA cof, h.pairing_of_limits_via_join N A' cof hA', h_last_8, neg_add_cancel]

theorem zeta_triple_ordering_one (hA : A.FG) (hA' : admissible_subgroup_condition A') (c : IsCompl A A') (hN : fg_or_eventually N)
    (e : N ≤ A ∨ N ≤ A') : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (ζ A) (ζ A') (ζ N) := by
  refine h.transitive_via hA hA' c hN (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  exact e.elim (fun e => le_sup_of_le_left (le_inf le_rfl e)) fun e =>
    le_sup_of_le_right (le_inf le_rfl e)

theorem zeta_triple_ordering_two (hA : A.FG) (hA' : admissible_subgroup_condition A') (c : IsCompl A A') (hN : fg_or_eventually N)
    (e : A ≤ N ∨ A' ≤ N) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (ζ A) (ζ A') (ζ N) := by
  refine h.transitive_via hA hA' c hN (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  rcases e with e | e
  · nth_rw 1 [← top_inf_eq N, ← c.sup_eq_top, sup_inf_assoc_of_le A' e, inf_comm A']
    exact sup_le_sup_right (le_inf e le_rfl) _
  · nth_rw 1 [← top_inf_eq N, ← c.symm.sup_eq_top, sup_inf_assoc_of_le A e, inf_comm A, sup_comm]
    exact sup_le_sup_left (le_inf e le_rfl) _

theorem zeta_disjoint_join (hN : fg_or_eventually N) (hN' : fg_or_eventually N') (e : Disjoint N N') :
    ζ N ⊞₂ ζ N' = ζ (N ⊔ N') := by
  rw [h.mod N N' hN hN', e.eq_bot, h.bot, op_zero_right]

theorem zeta_codisjoint_meet (hN : fg_or_eventually N) (hN' : fg_or_eventually N') (e : Codisjoint N N') :
    ζ N ⊞₂ ζ N' = ζ (N ⊓ N') := by
  rw [h.mod N N' hN hN', e.eq_top, h.top, midpoint_zero_left]

theorem zeta_fg_squared_equals_kappa_times_log_relative_index (hN : N.FG) : p_adic_norm_formula (ζ N) ^ 2 = κ * log_relative_index N ⊥ := by
  rw [← norm_sq_eq_sq_norm, h.inner_product_formula N N hN hN, inf_idem]

theorem span_hyp_zeta_relation (g : transfer_structure_congruence p m) :
    step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun l => ζ (.span _ {probabilistic_independence_bounds.apply_group_element_at_index g l})) fun l => ζ (hyp g l) := by
  have fg (l) := Submodule.fg_span_singleton (R := ZMod (p ^ (m + 1))) (probabilistic_independence_bounds.apply_group_element_at_index g l)
  have le {i j} (ne : j ≠ i) : (Submodule.span _ {probabilistic_independence_bounds.apply_group_element_at_index g j} : theta_function_properties_trace_identities_and_valuation_bounds p m) ≤ hyp g i :=
    Submodule.span_mono (Set.singleton_subset_iff.2 ⟨_, ne, rfl⟩)
  refine ⟨fun l => h.weight_inverse_exists (.inl (fg l)) (.inr (hyp_satisfies_property g l)) (isCompl_span_singleton_hyp g l), fun i j => ⟨
    h.zeta_triple_ordering_one (fg i) (hyp_satisfies_property g i) (isCompl_span_singleton_hyp g i) (.inl (fg j))
      ((eq_or_ne j i).imp (fun e : j = i => e ▸ le_rfl) le),
    h.zeta_triple_ordering_two (fg i) (hyp_satisfies_property g i) (isCompl_span_singleton_hyp g i) (.inr (hyp_satisfies_property g j))
      ((ne_or_eq i j).imp le fun e : i = j => e ▸ le_rfl)⟩⟩

end zeta_modular_properties

namespace zeta_flatness_and_base
variable (h : zeta_flatness_and_base m κ ζ)
include h

theorem zeta_N_is_generated_by_cover (hN : fg_or_eventually N) : sub_equiv_mapped_inductive (ζ N) := by
  obtain ⟨g, split⟩ := hN.splitting_lemma_surjective_hom
  exact h.normal g _ (.gen ⟨N, split, rfl⟩)

theorem le_of_le_R (hN : fg_or_eventually N) (h0 : ζ N ≠ 0) (a : ℝ) : (ζ N).measure_m_equals_opaque_constant {a} = 0 :=
  (h.zeta_N_is_generated_by_cover hN).le_of_le_R h0 a

end zeta_flatness_and_base

end entropy_decomposition_determinant.module_map_teichmuller
