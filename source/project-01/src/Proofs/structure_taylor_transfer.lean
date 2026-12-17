import Proofs.gauge_data_framework
import Proofs.parameter_bundle_sections

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.C
open arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence.primcodable_structure.measurability_and_transfer

theorem structure_extended_implies_taylor_approximation : structure_extended_data → prop_taylor_approximation := by
  intro o Γ D k hs hN hn _ _ _ _ hT hk hG hy _ p τ hp hτ
  have K := o.tofull_closure_structure
  have s := uniform_scaling_bound.from_avg K o.equiv_main_axioms_2 o.h_equiv_ring_ops_closed o.val_closure_prop (filtered_measure K (nat_val_add K hs (const_nat_is_pred 1))) hN (nat_val_add K hn (const_nat_is_pred 1)) hk hT hp hG hy hτ
  refine pred_iff_subst s fun z => exists_congr fun e => and_congr_right' (exists_congr fun χ => ⟨fun ⟨a, f, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, u4, h_snd_bound, x, t, i, v1, v2, v3, bound_g_by_beta_J⟩ =>
    ⟨a none, fun o => a (some o), f, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2 none, fun o => witt_vector_generator_root_height_bounds_3_2 (some o), u4, fun x t h => (h_snd_bound x t h.1 h.2.1 h.2.2).imp_right fun w u => w u.1 u.2, x, t, ⟨v1, v2, v3⟩, i, bound_g_by_beta_J⟩,
    fun ⟨a₀, a, f, u1, primrec_snd_unpair, u0, witt_vector_generator_root_height_bounds_3_2, u4, h_snd_bound, x, t, v, i, bound_g_by_beta_J⟩ => ⟨fun o => o.elim a₀ a, f, u1, primrec_snd_unpair, Option.forall.2 ⟨u0, witt_vector_generator_root_height_bounds_3_2⟩, u4,
      fun x t h1 h2 h3 => (h_snd_bound x t ⟨h1, h2, h3⟩).imp_right fun w i j => w (i, j), x, t, i, v.1, v.2.1, v.2.2, bound_g_by_beta_J⟩⟩)

end ideal_saturation_main_theorems.C
