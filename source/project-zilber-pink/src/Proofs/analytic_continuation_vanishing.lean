import Proofs.analytic_continuation_framework
import Proofs.countable_zero_locus
import Proofs.ackermann_valuation_transfer
import Proofs.ackermann_growth_bounds
import Proofs.analytic_poly_lift
import Proofs.analytic_group_actions

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_homogeneous_polynomial_framework.polynomial_aeval_transfer
open MvPolynomial Filter Topology Metric K almost_complex_lattice_automorphic.Z
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)
variable {σ : Type} [Fintype σ] {R : ℕ} {S : (σ → ℂ) → Prop} {b : σ → ℂ}

theorem bounded_degree_polynomials_finite_valuation_subring_factorization (R : ℕ) : {P : MvPolynomial σ ℂ | analytic_path_structure R P}.Finite := by
  classical
  exact ((Set.Finite.pi' fun _ : monic_weighted_homogeneous_structure σ R => matrix_group_action_vanishing.root_set_finite_in_char_zero R).image perm_cond_apply).subset fun P h => ⟨fun m => P.coeff (monomial_to_poly m), fun m => h.2 _, truncation_inverse_of_bounded_degree h.1⟩
theorem countable_alg_closed {z : ℂ} (h : vanishing_ideal_cone_geometry R z) : z ∈ algebraic_closure_Q_in_C := let ⟨P, a, _, _, e⟩ := h
  mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int ⟨P, a, e⟩)
omit [Fintype σ] in
theorem x_var_high (b : σ → ℂ) : b ∈ local_index_type b := (zeroLocus_span _).ge fun _ p => p.2
theorem Z_satisfies_relation (h : complex_invariance R S) (s : S b) : ∀ᶠ y in 𝓝 b, y ∈ local_index_type b → S y := by
  obtain ⟨f, e⟩ : ∃ f : derivation_basis_structure.ι ℂ (σ → ℂ) → σ, ∀ y : σ → ℂ, derivation_basis_structure.e (K := ℂ) y = y ∘ f := ⟨Prod.fst, fun _ => funext fun _ => rfl⟩
  replace e : ∀ (y : σ → ℂ) P, ev (K := ℂ) y P = eval y (rename f P) := fun y P => by rw [ev, e, eval_rename]
  have : ∀ᶠ y in 𝓝 b, ∀ P ∈ {P | analytic_path_structure R P}, ∀ Q ∈ {P | analytic_path_structure R P},
      eval b (rename f P) ≠ eval b (rename f Q) → eval y (rename f P) ≠ eval y (rename f Q) :=
    (eventually_all_finite (bounded_degree_polynomials_finite_valuation_subring_factorization R)).2 fun P _ => (eventually_all_finite (bounded_degree_polynomials_finite_valuation_subring_factorization R)).2 fun Q _ => eventually_imp_distrib_left.2
      fun n => (isOpen_ne_fun (MvPolynomial.continuous_eval _) (MvPolynomial.continuous_eval _)).mem_nhds n
  filter_upwards [this] with y k m
  refine h () b () y (fun P Q p q => ?_) s
  change ev b P = ev b Q ↔ ev y P = ev y Q
  rw [e, e, e, e]
  refine ⟨fun u => sub_eq_zero.1 ((map_sub _ _ _).symm.trans (m _ (Ideal.subset_span ⟨fun i => ?_, (map_sub _ _ _).trans (sub_eq_zero.2 u)⟩))),
    fun u => by_contra fun n => k P p Q q n u⟩
  rw [coeff_sub]
  exact sub_mem (project_all _ (fun j => countable_alg_closed (p.2 j)) i) (project_all _ (fun j => countable_alg_closed (q.2 j)) i)

theorem analytic_lift_with_order_preservation : lifting_specialization_existence := fun σ _ R S P Q _ h n => by_contra fun c => n (by
  have : Countable algebraic_closure_Q_in_C := ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1 : (algebraic_closure_Q_in_C : Set ℂ).Countable)
  have d : ∀ (T : MvPolynomial σ ℂ) y, DifferentiableAt ℂ (eval · T) y := fun T y =>
    (AnalyticOnNhd.eval_mvPolynomial T y trivial).differentiableAt
  refine (finsupp_of_tuple (B := {b | S b ∧ eval b Q ≠ 0}) (g := fun b => eval b P / eval b Q) (τ := local_index_type) (cast_vec_int_to_rat algebraic_closure_Q_in_C) fun b m => ?_).mono
    (by rintro z ⟨b, u, v, e⟩; exact ⟨b, ⟨u, v⟩, (eq_div_of_mul_eq v e).symm⟩)
  obtain ⟨s, I, bs⟩ := transcendental_witness.exists_finite_indexing b
  obtain ⟨f, f_i_nonzero, H⟩ := A.main_result s σ b I bs
  obtain ⟨β, ⟨analytic, e1⟩, e2, -⟩ := H b (x_var_high b) f_i_nonzero
  have e := e2.self_of_nhds (x_var_high b)
  have t : Tendsto β (𝓝 (b ∘ I)) (𝓝 b) := by have := analytic.continuousAt.tendsto; rwa [← e] at this
  have k := ring_hom_agreement_on_vanishing_elements (β := β) (w₀ := b ∘ I) (g := fun b => eval b P / eval b Q) (T := fun b => S b ∧ eval b Q ≠ 0) (by
      filter_upwards [analytic.eventually_analyticAt, e1, t.eventually (Z_satisfies_relation h m.1), t.eventually ((d Q b).continuousAt.eventually_ne m.2)]
        with w a1 a2 a3 a_le_t_minus_invR_times_J_with_Q using ⟨a1.differentiableAt, a3 a2.1, a_le_t_minus_invR_times_J_with_Q⟩)
    (fun y u => by simp only [div_eq_mul_inv]; exact (d P y).mul ((d Q y).inv u.2))
    fun x u v => by_contra fun z => c ⟨x, u, fun t a => (v t a).1, (v 0 (mem_ball_self one_pos)).2, z⟩
  filter_upwards [e2, (show Continuous fun y : σ → ℂ => y ∘ I by fun_prop).continuousAt.eventually k] with y a1 a2 u
  rwa [← a1 (u ▸ x_var_high y), ← e] at a2)

theorem bounded_vanishing_extends : vanishing_on_orbit_implies_zero := fun σ _ R S P b n h d z x s => by
  classical
  have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card σ) 0 := ⟨n⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound b) h).comp
  obtain ⟨xs, hx⟩ := scaled_sum_in_span (μ := monic_weighted_homogeneous_structure σ R) (fun x m => ∏ i, x i ^ (m i).1) s
  have c := ackermann_bound_index_leq_A1 b (to_lex_ordering ℂ (monic_weighted_homogeneous_structure σ R → σ → ℂ))
  obtain ⟨⟨Y_sum_component, ⟨a, e⟩, q⟩, -⟩ := holds_free_lattice_evaluation.main_K_tensor_ranking_instance Unit (monic_weighted_homogeneous_structure σ R → σ → ℂ) _ (gl_scaling_invariance.tower_one_lower_bound b) (ackermann_bound_index_leq_A1 b _) c (fun _ p => (∀ m, S (p.2 m)) ∧
    ∀ c : monic_weighted_homogeneous_structure σ R → ℂ, (∀ m, eval (p.2 m) (perm_cond_apply c) = 0) → ∀ x, S x → eval x (perm_cond_apply c) = 0) (valuation_bound_implies_coverage b) () () xs (by simpa only [mv_polynomial_eval_formula] using hx)
  have al := holds_free_lattice_evaluation.bounded_field_operations_property_holds.1 Unit _ _ (gl_scaling_invariance.tower_one_lower_bound (gl_scaling_invariance.tower_one_lower_bound b)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (ackermann_bound_index_leq_A1 b _)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer c) () Y_sum_component (·.elim) q
  rw [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence, gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence] at al
  have := e (fun m => P.coeff (monomial_to_poly m))
  rw [truncation_inverse_of_bounded_degree d] at this
  exact this (fun m => z _ (a m) fun j => tower_exp_and_integral_bounds.denominator_monotone (al (m, j)) (gl_scaling_invariance.up le_rfl)) x s

end fast_growing_bounds_algebraic.analytic_homogeneous_polynomial_framework.polynomial_aeval_transfer
