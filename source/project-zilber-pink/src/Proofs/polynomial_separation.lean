import Proofs.zero_locus_membership
import Proofs.analytic_nonvanishing_transfer
import Proofs.bounded_degree_vanishing

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace diophantine_approximation_bounds_7.character_span_and_polynomial_separation
open Matrix Complex almost_complex_lattice_automorphic automorphic_transfer_framework Filter Topology automorphic_transfer_framework.augmented_filter_structure automorphic_transfer_framework.L automorphic_transfer_framework.analytic_coordinate_subalgebra
open matrix_quadratic_form_bounds.F (theta_specialization)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open theta_series_lie_algebra (co at_5)
open theta_series_lie_algebra.good_uniformization_hypotheses (nonvanishing_product_set dx_ratio_eq_co_ratio)
open MvPolynomial (eval aeval)
open approximation_growth_bounds (complex_structure_matrix)
theorem bounded_degree_nonvanishing_polynomial (he : ∀ R, ∃ h, fast_growing_bounds_algebraic.K.is_ad_invariant.good_kernel_structure_poincare_series_automorphic ℂ R h) (fill : matrix_quadratic_form_bounds.analytic_zariski_dense_extension) {G : group_action_analytic_solution.main_structure_unitary_approximation_setup} {m : Type} [Fintype m] (U : group_action_analytic_solution.proper_analytic_action_data G m) {P} (zc : group_action_analytic_solution.ideal_is_prime_zero_locus U P)
    (hc : IsPreconnected U.Ω) {v₀} (m₀ : v₀ ∈ U.Ω) {Ψ} (t : group_action_analytic_solution.chain_and_tails_property U Ψ) : ∃ c, ∀ φ, submodule_extension_structure U.Ω U.x Ψ φ → ∀ v ∈ U.Ω, φ v ≠ 0 →
      ∃ R : MvPolynomial m ℂ, R.totalDegree ≤ c ∧ eval (U.x v) R ≠ 0 ∧ ∀ v' ∈ U.Ω, φ v' = 0 → eval (U.x v') R = 0 := by
  have cl : ∀ φ, submodule_extension_structure U.Ω U.x Ψ φ → ∃ P' : Ideal (MvPolynomial (Option m) ℂ), P'.IsPrime ∧
      MvPolynomial.zeroLocus ℂ P' = Set.range (theta_pair_proportional_vectors (U.Ω.domRestrict U.x) (U.Ω.domRestrict φ)) := fun φ ⟨p1, p2, C, two_pow_le_ack_three⟩ => by
    obtain ⟨U', -, u1, double_submodule_via_product, P', u, triple_product_of_t_minus_one_is_zero⟩ := group_action_analytic_solution.P.property_from_element fill G _ U P U.Γ φ zc hc le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance) p1
      (fun γ u v m => p2 v m _ (U.u_range_countable γ u v m).1 (U.u_range_countable γ u v m).2.symm) fun β xl => extremal_iff_property.1 (ex_plus_one_le_2n_plus_51
        ((ex approx_star).smul_mem (extremal_iff_property.2 (t β xl)) (C : ℂ)) fun u _ m => (two_pow_le_ack_three _ (xl.2.1 m)).trans (by
          rw [Pi.smul_apply, norm_smul, norm_real]; gcongr; exact le_abs_self C))
    exact ⟨P', u, by rw [triple_product_of_t_minus_one_is_zero, u1, double_submodule_via_product, Set.image_eq_range]; rfl⟩
  have off : ∀ φ, submodule_extension_structure U.Ω U.x Ψ φ → ∀ s (v : U.Ω), φ v ≠ s → theta_pair_proportional_vectors (U.Ω.domRestrict U.x) (fun _ => s) v ∉
      Set.range (theta_pair_proportional_vectors (U.Ω.domRestrict U.x) (U.Ω.domRestrict φ)) := fun φ p s v n ⟨v', e⟩ =>
    n ((p.2.1 _ v'.2 _ v.2 (funext fun j => congrFun e (some j))).trans (congrFun e none))
  obtain ⟨N, r⟩ := teichm_ller_lift U.isOpen (y := U.x) (Ψ := Ψ) fun φ p => by
    obtain ⟨P', -, e⟩ := cl φ p
    obtain ⟨R, i, n⟩ : ∃ R ∈ P', _ := by
      simpa only [← e, MvPolynomial.mem_zeroLocus_iff, not_forall, exists_prop] using off φ p (φ v₀ + 1) ⟨v₀, m₀⟩ (by simp)
    exact ⟨_, R, le_rfl, fun v => e.ge ⟨v, rfl⟩ R i, _, _, n⟩
  refine (predicate_monotone_in_radius_v2 (U.Ω.domRestrict U.x) he N).imp fun c h φ p v i n => by_contra fun u => ?_
  obtain ⟨P', q, e⟩ := cl φ p
  refine off φ p 0 ⟨v, i⟩ n (h _ P' q e (r φ p) _ fun R d z => by_contra fun w => ?_)
  have ev : ∀ x, eval x (aeval (fun o => Option.elim o 0 MvPolynomial.X) R) = eval (fun o => Option.elim o 0 x) R := fun x =>
    (theta_series_lie_algebra.eval_bind_eval _ _ _).trans (congrArg (eval · R) (funext (Option.rec (map_zero _) fun _ => MvPolynomial.eval_X _)))
  exact u ⟨_, (fast_growing_bounds_algebraic.K.is_ad_invariant.aeval_total_degree_bound_algebraic_independence_zero_locus (Option.rec (by simp) fun _ => (MvPolynomial.totalDegree_X _).le) R).trans d, (ev _).trans_ne w,
    fun v' i' y => (ev _).trans (by have := z ⟨v', i'⟩; rw [← y] at this ⊢; exact this)⟩
variable {n g r M : ℕ} {B : augmented_filter_structure g} {κ : Type} [Fintype κ] {θ : vec_2 B.D.n ℝ → κ → ℂ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {𝔲 : theta_series_lie_algebra.Sub r}
  (property_N : structural_axioms) (fx : matrix_factorization_prop) (im : decomposition_bound_prop) (h₀ : μ₀ ∈ special_mu_set D) (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (bounded_of_succ : nullstellensatz_closure) {Γ : Subgroup (gl_int n)}
  (gp : e.arithmetic_group_condition_automorphic_transfer_framework M Γ) {c h_main_conditions b_element} (h_mu_property : theta_series_lie_algebra.good_function_structure_probabilistic_independence_bounds g M c h_main_conditions) (b : B.D.Base M θ b_element) (k : ℕ) (s : Finset (vec_2 n ℚ)) {G : group_action_analytic_solution.main_structure_unitary_approximation_setup} {Φ π}
  (h : isomorphism_data_affine_map_intertwining M (e.σ '' affine_set D μ₀) G Φ π)
include property_N fx im h₀ a y bounded_of_succ gp h_mu_property b h in
theorem asymptotic_polynomial_separation (he : ∀ R, ∃ h, fast_growing_bounds_algebraic.K.is_ad_invariant.good_kernel_structure_poincare_series_automorphic ℂ R h) (map_to_V : combined_structural_conditions_analytic_coordinate_subalgebra) (M0 : 0 < M) {𝒯} (product_height : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting (B.X r) (slice_by_index (co M) θ) 𝒯)
    (e2_matrix_product : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization (slice_by_index (co M) θ)) (jet_universe_contains_special_set M (e.σ '' affine_set D μ₀))) : ∀ᶠ d in atTop, ∀ f : vec_2 n ℚ → period_domain_seminorm_axiom_bundle D μ₀ → ℂ,
      (∀ χ ∈ s, modular_form_structure D μ₀ Γ k χ (f χ)) → ∀ p F, matrix_factorization_of_submodule D μ₀ p F → ∑ χ ∈ s, f χ F ≠ 0 → ∃ P, complex_structure_matrix Set.univ d P ∧
        eval (slice_by_index (co M) θ (e.σ p)) P ≠ 0 ∧ ∀ μ F, matrix_factorization_of_submodule D μ₀ μ F → ∑ χ ∈ s, f χ F = 0 → eval (slice_by_index (co M) θ (e.σ μ)) P = 0 := by
  have X := fun μ m => h.im.2 ⟨μ, m, rfl⟩
  refine (eventually_all.2 fun c₀ => eventually_all.2 fun 𝒰 => eventually_imp_distrib_left.2 fun
    ⟨c0, U, o, p₀, m₀, orthogonal_pair_l⟩ => ?_).mono fun d (u : ∀ c₀ 𝒰, (c₀ ∈ 𝒰 ∧ ∃ U, Loc θ Φ c₀ 𝒰 U ∧ ∃ p ∈ affine_set D μ₀, e.σ p ∈ nonvanishing_product_set (B.X r) (slice_by_index (co M) θ) 𝒰) →
      ∀ f, _ → ∀ p F, _ → _ → e.σ p ∈ nonvanishing_product_set (B.X r) (slice_by_index (co M) θ) 𝒰 → _) f f1 p F m z =>
        let ⟨c₀, 𝒰, c0, proj_omega_action, un⟩ := equiv_extension_preserves_injectivity a y map_to_V M0 h_mu_property b product_height (X p m.1)
        u c₀ 𝒰 ⟨c0, (un _ G Φ π h e2_matrix_product).imp fun _ o => ⟨o, p, m.1, proj_omega_action⟩⟩ f f1 p F m z proj_omega_action
  have g1 : ∀ μ ∈ affine_set D μ₀, e.σ μ ∈ nonvanishing_product_set (B.X r) (slice_by_index (co M) θ) 𝒰 → ∃ v ∈ U.Ω, Φ v = e.σ μ ∧ U.x v = dx_ratio_eq_co_ratio (slice_by_index (co M) θ) c₀ 𝒰 (e.σ μ) :=
    fun μ m i => let ⟨v, l, l'⟩ := h.im.1.ge ⟨μ, m, rfl⟩
      ⟨v, o.om.ge ⟨l, l'.symm.subst (motive := (· ∈ _)) i⟩, l', (congrFun o.x v).trans (congrArg _ l')⟩
  obtain ⟨v₀, n₀, -⟩ := g1 p₀ m₀ orthogonal_pair_l
  obtain ⟨P, zc⟩ := o.zero_set_periodic_point_existence ⟨v₀, n₀⟩
  obtain ⟨Ψ, t, q⟩ := local_analytic_zero_equivalence property_N fx im h₀ e a y bounded_of_succ gp h_mu_property b k s h c0 o
  obtain ⟨N, w⟩ := bounded_degree_nonvanishing_polynomial he a.G.f.analytic_dense U zc o.conn n₀ t
  refine (eventually_ge_atTop ((1 + 𝒰.card) * (N + 1))).mono fun d l f f1 p F m z proj_omega_action => ?_
  obtain ⟨φ, q_bracket_bound, pm_identity⟩ := q f f1
  obtain ⟨v, i, e1, e2⟩ := g1 p m.1 proj_omega_action
  obtain ⟨R, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := w φ q_bracket_bound v i (mt (pm_identity v i p F m e1).1 z)
  obtain ⟨Q, delta_x_expansion_sum, delta_eq_difference⟩ := homogeneous_nonvanishing_transfer (B.X r) (slice_by_index (co M) θ) c0 r1
  refine ⟨Q, ⟨⟨_, l, delta_x_expansion_sum⟩, fun _ => trivial⟩, (delta_eq_difference _ proj_omega_action.1).2 ⟨proj_omega_action, e2 ▸ r2⟩, fun μ F m z => by_contra fun u => ?_⟩
  obtain ⟨u1, double_submodule_via_product⟩ := (delta_eq_difference _ (X μ m.1)).1 u
  obtain ⟨v, i, e1, e2⟩ := g1 μ m.1 u1
  exact double_submodule_via_product (e2 ▸ minimum_exponential_sum_implies_zero_derivative v i ((pm_identity v i μ F m e1).2 z))
end diophantine_approximation_bounds_7.character_span_and_polynomial_separation
