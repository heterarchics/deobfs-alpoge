import Proofs.lattice_frame_cone
import Proofs.adic_completeness_fixed_point
import Proofs.adic_completeness_valuation
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining
open almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 adic_completeness_and_valuation

theorem analytic_eval_hom (leaf_2 : loc_global_hypotheses) : multivariate_evaluation_existence_and_valuation_bound := fun p e m => by
  obtain ⟨-, -, pd, -, -, -, real_span_lie, -⟩ := leaf_2.2 p e
  have hp : e.v.ν (p : e.w.V) = (p : ℝ)⁻¹ := e.v.hp.2
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 e.v.hp.1.one_lt
  have h0 := (inv_pos.2 (one_pos.trans p1)).trans_eq hp.symm
  have h1 := hp.trans_lt (inv_lt_one_of_one_lt₀ p1)
  refine ⟨eval_fst_map e.valuation_power_set_bound pd.2 h0 h1 (fun _ _ _ _ _ _ _ c => p_adic_quotient_completion.flat_relation_exists c) fun _ _ _ _ _ c _ _ => p_adic_quotient_completion.adic_complete_ring_hom_unique c,
    eval_snd_map e.valuation_power_set_bound pd.2 h0 h1 (fun _ _ _ _ _ _ _ c => p_adic_quotient_completion.flat_relation_exists c) (fun _ _ _ _ _ c _ _ => p_adic_quotient_completion.adic_complete_ring_hom_unique c) e.ι real_span_lie,
    fun G ev eval2_vanishing_specialized A ρ B e_base_sequence r1 r2 d h => primes_exceed_three e.valuation_power_set_bound pd.2 h0 h1 (fun _ _ _ _ _ _ _ c => p_adic_quotient_completion.flat_relation_exists c) (fun _ _ _ _ _ c _ _ => p_adic_quotient_completion.adic_complete_ring_hom_unique c)
      e.v.le_add_dup (fun _ c => p_adic_quotient_completion.adic_complete_map_sup_monomial c) G ev eval2_vanishing_specialized A ρ B e_base_sequence (by rwa [hp]) r2 d ?_⟩
  rwa [hp, Real.inv_rpow p.cast_nonneg, ← Real.rpow_neg p.cast_nonneg]
end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining
