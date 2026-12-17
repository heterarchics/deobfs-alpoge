import Proofs.fixed_point_lattice
import Proofs.transcendence_main_hypotheses
import Proofs.rational_matrix_cast_compat

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.geometric_nullstellensatz_condition
open Matrix almost_complex_lattice_automorphic.group_action_analytic_solution almost_complex_lattice_automorphic.L

theorem opaque_hypotheses_imply_opaque_conclusion (lv : F.theta_abelian_variety_heights) (field_descent_valuation_3 : F.field_descent_valuation) (chart_data_nonempty : domain_topology_conditions) (kappa_additive : commutator_decomposition_condition) (specialized_chart_implication : pair_transition_existence) : connected_set_covering_property := by
  intro D g P d e _ _ h S Γ j hcov hconn
  obtain ⟨-, R, r1, r2⟩ := almost_complex_lattice_automorphic.group_action_analytic_chart_data.pullback_fixed_point_lattice.pt_continuous_and_height_bound chart_data_nonempty specialized_chart_implication P j
  have hX : ∀ x ∈ S, x.2.1 ∈ g.X := fun x hx => (hcov.mem x hx).2 1 (one_mem _)
  refine rational_cast_linear_maps.existence_of_closure_under_conditions field_descent_valuation_3 D (fun γ : multiplicative_submultiplicative g => (P.ρ j γ).1) (hconn.1.image _)
    (Set.image_subset_iff.2 fun x hx => (P.mem j _ (hX x hx)).1) ?_ ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨(((lv D 3).1 _).1 (P.ρ j γ).2).1, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact ⟨γ * δ, mul_mem hγ hδ, congrArg Subtype.val (map_mul (P.ρ j) γ δ)⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hcov.u_range_countable γ hγ x hx, (P.mem j _ (hX x hx)).2 γ⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    obtain ⟨s, t, bound_iterated, k_leq_R_bound⟩ := kappa_additive _ d e h S Γ hcov hconn _ R x hx x' hx'
    refine ⟨s, fun i => 2⁻¹ * t i, fun i hi => ⟨i, bound_iterated i hi, rfl⟩, fun b => ?_⟩
    have := congrArg ((2 : ℝ)⁻¹ • ·) (k_leq_R_bound b)
    simp only [r1, r2 _ (hX x hx), r2 _ (hX x' hx'), ← smul_sub, ← ad_subtractive_simultaneous_diagonalization_lie, smul_mul_assoc, mul_smul_comm,
      inv_smul_smul₀ (two_ne_zero' ℝ), Finset.smul_sum, map_inv (P.ρ j)] at this
    exact this.trans (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)

end almost_complex_lattice_automorphic.H.geometric_nullstellensatz_condition
