import Proofs.fiberwise_factorization_shift
import Proofs.curve_not_poly_ring

noncomputable section

open Set Filter Topology Metric

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.analytic_shift_and_subalgebra
open integral_covering_and_lifting

private def continuous_function_subalgebra (l : entropy_admissibility) {X : Type} [TopologicalSpace X] {m : ℕ} (U : structure_with_polynomial_data X m)
    (hU : U.valid_branch_chart) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | Continuous f ∧ U.polynomial_growth_holomorphic f}
  mul_mem' := fun hf hg => ⟨hf.1.mul hg.1, ((l.weakly_differentiable_of_norm_bounded m X U hU).2.1 _ _ hf.2 hg.2).2⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, ((l.weakly_differentiable_of_norm_bounded m X U hU).2.1 _ _ hf.2 hg.2).1⟩
  algebraMap_mem' := fun c => ⟨continuous_const, by
    have hc := (l.weakly_differentiable_of_norm_bounded m X U hU).1 (MvPolynomial.C c)
    simp only [MvPolynomial.eval_C] at hc
    exact hc⟩

theorem auxiliary_prop_implies_bogomolov_main : aux_prop_2 := by
  intro l al idempotent_commutes_with_a relation_monotone_zero_level mm product_at_index_definition level_weight g n R _ _ _ _ M hg hM hs hinj
  have hd : (4 * g + 3) + 2 + 1 = 2 * g + (2 * g + 6) := by ring
  obtain ⟨a, a', h, hh, cone_satisfaction⟩ := product_at_index_definition g n (2 * g + 6) ((4 * g + 3) + 2) R M hM hs hinj le_rfl hd
  refine ⟨h, hh, fun m X _ U ρ ψ θ hρ h_main_hyp hU infimum_related_value function_space_pullback => ?_⟩
  let S := continuous_function_subalgebra l U hU.1
  have hS : ∀ r : R, (fun x => ρ x r) ∈ S := fun r => ⟨hρ r, infimum_related_value r⟩
  have complex_sign_to_zmod2 : ∀ x, (M.map (ρ x)).good_hypotheses := fun x =>
    ⟨((idempotent_commutes_with_a.lattice_reduction_axioms g R M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2.2.2.2 ℂ (ρ x)).1,
      fun i => ((idempotent_commutes_with_a.points R g M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2 _ (hM.2 i)).2.2.2.2.1 ℂ (ρ x) |>.1⟩
  obtain ⟨y, _, _, hy₁, hy₂, common_multiple, hy⟩ := relation_monotone_zero_level g n (2 * g + 6) ((4 * g + 3) + 2) X S M.cardinality_delta_norm_bounds (fun x => M.map (ρ x))
    (fun _ j => a j) (fun _ j => a' j) (by omega) (by omega) hd (fun x => ⟨complex_sign_to_zmod2 x, rfl⟩)
    (fun q => by rcases q with ⟨j, w⟩ | ⟨i, j⟩ <;> exact hS _) (fun _ => S.algebraMap_mem _)
    fun _ => S.algebraMap_mem _
  have psi_single_dot_v_eq_psi_v : ∀ x, shift_pair_condition (M.map (ρ x)) (fun j => a j) (fun j => a' j) (y x) := fun x => ((hy x).1 _).2 rfl
  have hyg : ∀ x, (y x).good_function_structure_probabilistic_independence_bounds ∧ Function.Injective fun i => ((y x).2 i).2 := fun x => cone_satisfaction (ρ x) (y x) (h_main_hyp x) (psi_single_dot_v_eq_psi_v x)
  refine level_weight m (2 * g + 6) (4 * g + 3) n X U y ψ θ (by omega) (by omega) hU.2.isPreconnected
    (((continuous_pi fun i => (hy₁ i).1).prodMk (continuous_pi fun i => (hy₂ i).1)).prodMk
      (continuous_pi fun i => (common_multiple i).1.1.prodMk (common_multiple i).2.1)) (fun x => (hyg x).1) fun σ hσ => ?_
  have h_meromorphic_on := ((al m X U hU.1).1 σ hσ).1
  have hmm := fun N e M' hm hb => mm g n (2 * g + 6) ((4 * g + 3) + 2) N e ((fun x => M.map (ρ x)) ∘ σ) M'
    (fun j => a j) (fun j => a' j) (y ∘ σ) hg (by omega) hd hm hb
    (fun i => ⟨h_meromorphic_on _ (common_multiple i).1.2, h_meromorphic_on _ (common_multiple i).2.2⟩) fun s => ⟨complex_sign_to_zmod2 _, psi_single_dot_v_eq_psi_v _, hyg _⟩
  obtain ⟨⟨N, e, M', hm, hb, hψ, hθ⟩, h_theta_2⟩ := function_space_pullback σ hσ
  constructor
  · obtain ⟨u, hu, hn⟩ := hmm N e M' hm hb
    exact ⟨N, -e, u, hu, by simpa [neg_div] using hψ, fun he h₀ => hθ (neg_eq_zero.1 he) (hn.1 h₀)⟩
  · intro h₀
    obtain ⟨N, M', hm, hn⟩ := h_theta_2 h₀
    obtain ⟨r, hr, -, frame_derivative_formula, -⟩ := hm.2
    have hnb : ¬ (M' 0).axiomatic_witness_structure := fun ⟨T, hT, house_pow_le_pow_house⟩ =>
      discriminant_fiber_algebra.not_isomorphic_to_polynomial_ring idempotent_commutes_with_a.subalgebra_genus_properties_2 hg (frame_derivative_formula 0 (mem_ball_self hr)).2.1 hn.1
        ⟨T, hT, fun j hj => (house_pow_le_pow_house j hj).1⟩
    obtain ⟨u, hu, hn'⟩ := hmm N 0 M' hm hnb
    exact ⟨N, u, by simpa using hu, hn'.2 hn⟩

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.analytic_shift_and_subalgebra
