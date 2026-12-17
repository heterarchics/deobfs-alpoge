import Proofs.polynomial_separation_approx
import Proofs.homogeneous_poly_substitution

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_homogeneous_polynomial_framework.jacobian_criterion_structure
open almost_complex_lattice_automorphic MvPolynomial fast_growing_bounds_algebraic.K Metric Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_product_vector (subst_scaling subst_image_commutes)
variable {B κ μ : Type} {k : ℕ} {a : μ → MvPolynomial κ ℂ}

theorem image_membership {X : Set B} (θ : B → κ → ℂ) {y} (m : y ∈ X) : θ y ∈ differential_matrix_data X θ := ⟨y, m, 1, one_ne_zero, (one_smul _ _).symm⟩
theorem image_change_of_coordinates {D : data_bundle_almost_complex_lattice_automorphic} (c : group_action_analytic_solution.chart_data_structure D) (p : vec_2 D.n ℝ → μ → ℂ) : differential_matrix_data D.X p = differential_matrix_data c.Ω fun v => p (c.pt v) := Set.ext fun _ =>
  ⟨fun ⟨y, m, h⟩ => ⟨c.cd y, (c.bij.2 y m).1, by simpa only [(c.bij.2 y m).2.1] using h⟩, fun ⟨v, m, h⟩ => ⟨_, (c.bij.1 v m).1, h⟩⟩

section
variable [Fintype κ] [Fintype μ] [DecidableEq κ] {N : ℕ} {Ω : Set (Fin N → ℂ)} {θ : (Fin N → ℂ) → κ → ℂ} {γ : ℂ → μ × monic_weighted_homogeneous_structure κ k → ℂ}
theorem tau_difference_formula (analytic : DifferentiableOn ℂ θ Ω) (d : DifferentiableOn ℂ γ (ball 0 1)) :
    DifferentiableOn ℂ (fun p : ℂ × (Fin N → ℂ) => cauchy_approximation (approx_const (γ p.1)) (θ p.2)) (ball 0 1 ×ˢ Ω) := differentiableOn_pi.2 fun m => by
  have e : ∀ (w : monic_weighted_homogeneous_structure κ k) (x : κ → ℂ), ∏ i, x i ^ (w i).1 = eval x (∏ i, X i ^ (w i).1) := fun w x => by simp
  simp only [cauchy_approximation, approx_const, mv_polynomial_eval_formula]
  refine .fun_sum fun w _ => .mul ((differentiableOn_pi.1 d (m, w)).comp differentiableOn_fst fun _ h => h.1) ?_
  exact ((AnalyticOnNhd.eval_mvPolynomial _).differentiableOn.comp (analytic.comp differentiableOn_snd fun _ h => h.2)
    fun _ _ => Set.mem_univ _).congr fun p _ => e w _
theorem index_type_constructor (shifted_finsupp_construction : neighborhood_property) (t_is_divisible_by_p : idempotent_existence_proposition) (o : IsOpen Ω) (extract_witness_from_existential_bounded_field_degree_framework : Bornology.IsBounded Ω) (analytic : DifferentiableOn ℂ θ Ω) (seminorm_vanishes_on_j : analytic_fiber_preservation Ω θ) (kappa_injective : 0 < k)
    {Y' : Set (μ → ℂ)} (z : 0 ∉ Y') (d : DifferentiableOn ℂ γ (ball 0 1)) (g : ∀ t ∈ ball (0 : ℂ) 1, good_function_structure_probabilistic_independence_bounds (differential_matrix_data Ω θ) Y' k (approx_const (γ t)))
    (L : local_analytic_section_analytic_homogeneous_polynomial_framework Ω fun v => cauchy_approximation (approx_const (γ 0)) (θ v)) {x} (m : x ∈ differential_matrix_data Ω θ) :
    ∃ e : ℂ, HasDerivAt (fun t => cauchy_approximation (approx_const (γ t)) x) (e • cauchy_approximation (approx_const (γ 0)) x) 0 := by
  obtain ⟨v, m, s, s0, rfl⟩ := m
  have g_at_base := g 0 (mem_ball_self one_pos)
  have E := (subst_image_commutes g_at_base.hom kappa_injective Ω θ).symm.trans g_at_base.im
  have im : ∀ t ∈ ball (0 : ℂ) 1, ∀ v ∈ Ω, cauchy_approximation (approx_const (γ t)) (θ v) ∈ Y' := fun t u v m => (g t u).im.le ⟨_, image_membership θ m, rfl⟩
  have relation_monotone_zero_level := tau_difference_formula analytic d
  have h_eval_iterated_formula : analytic_fiber_preservation Ω fun v => cauchy_approximation (approx_const (γ 0)) (θ v) := fun v m v' m' p => by
    obtain ⟨f, f1, f2, l_fixes_vector_c⟩ := seminorm_vanishes_on_j v m v' m' (g_at_base.inj _ (image_membership θ m) _ (image_membership θ m') p)
    exact ⟨f, f1, f2, fun w o => ⟨(l_fixes_vector_c w o).1, matrix_product_vector.subst_preserves_relation g_at_base.hom (l_fixes_vector_c w o).2⟩⟩
  have nz : ∀ v ∈ Ω, cauchy_approximation (approx_const (γ 0)) (θ v) ≠ 0 := fun v m q => z (by rw [← q]; exact im 0 (mem_ball_self one_pos) v m)
  obtain ⟨ε, h'⟩ := t_is_divisible_by_p N μ Ω _ o extract_witness_from_existential_bounded_field_degree_framework relation_monotone_zero_level (shifted_finsupp_construction N μ Ω _ o L h_eval_iterated_formula) (fun v m => ⟨nz v m, fun t u => E.ge (im t u v m)⟩) v m
  have d0 : DifferentiableAt ℂ (fun t => cauchy_approximation (approx_const (γ t)) (θ v)) 0 :=
    (relation_monotone_zero_level.comp (f := fun t : ℂ => (t, v)) (differentiableOn_id.prodMk (differentiableOn_const v)) fun _ u => ⟨u, m⟩).differentiableAt
      (ball_mem_nhds 0 one_pos)
  refine ⟨ε, ?_⟩
  rw [subst_scaling g_at_base.hom, smul_comm]
  exact ((d0.hasDerivAt.congr_deriv h').const_smul (s ^ k)).congr_of_eventuallyEq
    (mem_of_superset (ball_mem_nhds 0 one_pos) fun t u => subst_scaling (g t u).hom s _)
end

theorem property_R_monotone (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (p_adic_prime_nonzero : chart_analyticity_property) (l1 : homogeneous_map_transfer_property) (shifted_finsupp_construction : neighborhood_property) (t_is_divisible_by_p : idempotent_existence_proposition) (perturbed_matrix : lifting_specialization_existence) (bounded_vanishing_extends : vanishing_on_orbit_implies_zero) : main_claim_60_from := by
  intro D M κ _ θ 𝒯 M0 block_matrix_type B μ _ k a₀ kappa_injective h inv_apply_2 R b n n' l y y'
  classical
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨analytic, li, seminorm_vanishes_on_j⟩ := p_adic_prime_nonzero D M κ θ 𝒯 M0 block_matrix_type B c
  have i_component_plus : structure_involution_properties c.Ω (fun v => θ (c.pt v)) fun v => cauchy_approximation a₀ (θ (c.pt v)) := fun v m =>
    let ⟨u, t, e, P, p1, p2, two_pow_le_ack_three⟩ := inv_apply_2 _ (c.bij.1 v m).1; ⟨u, t, e, P, p1, p2, fun w o => two_pow_le_ack_three _ (c.bij.1 w o).1⟩
  obtain ⟨g₀, L⟩ := l1 _ κ μ c.Ω _ k a₀ c.op.1 analytic li kappa_injective h i_component_plus
  rw [image_change_of_coordinates c θ] at y
  rw [image_change_of_coordinates c fun y => cauchy_approximation a₀ (θ y)] at y'
  have z : 0 ∉ differential_matrix_data c.Ω fun v => cauchy_approximation a₀ (θ (c.pt v)) := fun ⟨v, m, s, s0, e⟩ => smul_ne_zero s0 (i_component_plus v m).1 e.symm
  obtain ⟨a, a1, a2⟩ := small perturbed_matrix bounded_vanishing_extends b n n' l y y' z g₀ fun γ d g x m =>
    index_type_constructor shifted_finsupp_construction t_is_divisible_by_p c.op.1 c.op.2.2.1 analytic.differentiableOn seminorm_vanishes_on_j kappa_injective z d g (L _ (g 0 (mem_ball_self one_pos))) m
  exact ⟨a, a1, fun y m => a2 _ ((image_change_of_coordinates c θ).le (image_membership θ m))⟩

end fast_growing_bounds_algebraic.analytic_homogeneous_polynomial_framework.jacobian_criterion_structure
