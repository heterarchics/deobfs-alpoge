import Proofs.valuation_approximation_hierarchy
import Proofs.valuation_patching_existence

namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V IsLocalRing valuation_structure_existence
open scoped Classical

theorem integral_reduction_criterion_from_prop_level_9 (h : prop_level_9_valuation_approximation_hierarchy_2) : valuation_approximation_hierarchy.integral_reduction_criterion := by
  intro K L _ _ _ _ _ _ W hW m x y d C hxy hg hd hC
  have g : has_generate_property := h.tohas_generate_property
  obtain ⟨Q, inj, rfl, rfl⟩ : ∃ Q : Fin (m + 1) → place_type_measure_minkowski_constructions K L, Function.Injective Q ∧ Q 0 = x ∧ (fun j => Q j.succ) = y :=
    ⟨Fin.cons x y, Fin.cons_injective_iff.2 hxy, rfl, rfl⟩
  obtain ⟨f₀, w_measure, s₀⟩ := mono_submodule_stabilizes g hW inj (by omega)
  obtain ⟨f, ν, st, ht⟩ := strengthen_existence_with g hW w_measure s₀
  obtain ⟨⟨o, -⟩, -, p, -, r⟩ := h.valuation_data_axioms_2 K L W hW f _ Q ν ht 0
  obtain ⟨e1, e2⟩ := h.has_laurent_expansion K L (Q 0) (evaluation_residual (Q 0) f)
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := e1.1 o
  choose! z derivation_pair_in_closure total_scale power_p_minus_one_in_closure using h.divisor_chart K L W hW f _ Q ν ht 0 J left_kernel_of_one_minus_eps
  have ins := fun k hk => h.theta_map_rational_linear_2 K L W hW f _ Q ν ht 0 J left_kernel_of_one_minus_eps k _ (derivation_pair_in_closure k hk) (power_p_minus_one_in_closure k hk)
  have e : center_subring W f (core_K_indexed W (Q 0)) = reference_subring ν 0 := (ν.centre 0).symm
  obtain ⟨n, w, q, period_matrix_col0, between_points_inequality, q_bracket_bound, sys⟩ := h.h_system K L W hW f ν.tr (Q 0) (evaluation_residual (Q 0) f)
    (fun c => by simp [c, place_type_measure_minkowski_constructions.to_fin_conversion] at o) (fun a ha => by rw [e] at ha ⊢; exact (r a ha).2.1)
    ((Finset.Icc (2 * genus_2 K L) (4 * genus_2 K L + 1)).image fun k => z k * evaluation_residual (Q 0) f ^ k) fun a ha => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
      rw [e]; exact (ins k (Finset.mem_Icc.1 hk).1).1
  rw [e] at between_points_inequality
  obtain ⟨η, h_eta_ne_one, choose_property_x, eta_pos, h_eta_4, eta_lt_quarter⟩ := h.monic_hom_deg_cond K L W hW f _ Q ν ht 0 st (by omega) d C hd hC
  have le := (h.valuation_subring_set K L W hW f ν.tr _ ((h.basic K L W hW).2.2.2.2 (Q 0)).1).2.2.1
  rw [e] at le
  refine ⟨⟨n, evaluation_residual (Q 0) f, w, q, z⟩, ⟨o, fun i => ((p _).1 (between_points_inequality i)).2 _ e, sys, fun k hk => ⟨derivation_pair_in_closure k hk.1,
    period_matrix_col0 (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 hk)), ?_⟩⟩,
    ⟨fun i => (r _ (between_points_inequality i)).1, q_bracket_bound, fun k hk j => (ins k hk.1).2 _⟩, η, ?_, ?_,
    h.free_lattice_eval_holds K L W hW f _ Q ν ht st d C hd hC η (frame_rank_monotone ?_ h_eta_ne_one) choose_property_x⟩
  · have := (e2 J left_kernel_of_one_minus_eps (z k)).2.1 k (by simpa using mem_bounded_iff_valuation_bound.1 (derivation_pair_in_closure k hk.1) (Q 0))
    rw [zpow_natCast, total_scale k hk.1] at this
    exact this.symm
  · rwa [Fin.sum_univ_succ, add_sub_assoc, add_sub_cancel_left] at h_eta_ne_one
  · have : d (evaluation_residual (Q 0) f) = d f := by simp
    dsimp only
    rw [this]
    exact valuation_unit_has_val_one eta_pos (le h_eta_4) (le eta_lt_quarter)
  · exact nsmul_le_nsmul_right (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) _

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
