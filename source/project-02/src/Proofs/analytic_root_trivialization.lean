import Proofs.projection_analyticity
import Proofs.liouville_condition_assertion
import Proofs.modular_form_liouville_zero

noncomputable section

open Set Filter Topology Metric Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3.analytic_root_trivialization
open submodule_generation_predicate
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {B : Type} [TopologicalSpace B] {U : structure_with_polynomial_data B 1} {m : ℕ} {E : Fin (m + 1) → B → ℂ}

omit [TopologicalSpace B] in
private theorem mv_poly_eval_norm_bound_analytic_root_trivialization {a e : ℕ} {C : ℝ} (hC : 0 < C) {ξ : lifting_data_valuation_ring_axioms 2} {x : B} (hx : U.p x = lift_to_extended_index ξ)
    (h : ∀ i, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖E i x‖ ≤ C * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ e) :
    ‖MvPolynomial.eval (lift_to_extended_index ξ) U.Δ ^ a * ∑ i, E i x * ξ 1 ^ (i : ℕ)‖ ≤ (m + 1) * C * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ (e + m) := by
  have h0 := one_le_one_plus_norm_bound ξ
  have h1 : ‖ξ 1‖ ≤ 1 + squared_norm_sum_main_multivariable_approximation ξ := by nlinarith [component_sq_le_sum_sq_norms ξ 1, sq_nonneg (‖ξ 1‖ - 1)]
  have h2 := projection_degree_bound ξ
  have h3 := cone_squared_norm_nonnegativity (lift_to_extended_index ξ)
  rw [hx] at h
  rw [Finset.mul_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => C * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ (e + m)) fun i _ => ?_).trans_eq (by simp [mul_assoc])
  rw [← mul_assoc, norm_mul, norm_mul, norm_pow, norm_pow, pow_add, ← mul_assoc]
  refine mul_le_mul ((h i).trans (by gcongr)) ?_ (by positivity) (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 _).trans (pow_le_pow_right₀ h0 (Nat.le_of_lt_succ i.2))

theorem norm_scaling_under_isomorphism (l : entropy_admissibility) (hU : U.valid_branch_chart) (hE : ∀ i, U.polynomial_growth_holomorphic (E i)) :
    ∃ Q : MvPolynomial (Fin 2) ℂ, ∀ ξ : lifting_data_valuation_ring_axioms 2, MvPolynomial.eval (lift_to_extended_index ξ) U.Δ ≠ 0 →
      (MvPolynomial.eval ξ Q ≠ 0 ↔ ∀ x ∈ U.fiber_of_p (lift_to_extended_index ξ), ∑ i, E i x * ξ 1 ^ (i : ℕ) ≠ 0) := by
  obtain ⟨a, C, hC, hb⟩ := analytic_on_uniform_growth_bound hE
  have hbase : Differentiable ℂ lift_to_extended_index := fun ξ => (projection_analytic ξ).differentiableAt
  obtain ⟨Q, -, hQ⟩ := liouville_condition_assertion l.pole_instance (modular_form_axioms_imply_liouville_zero_set l.pole_instance l.covering_analytic_ext) l.covering_analytic_ext 2
    ((a * (U.Δ.totalDegree + 1) + m) * 2 * U.degree_2) (MvPolynomial.rename (fun _ => 0) U.Δ)
    (fun ξ => ∏ᶠ x ∈ U.fiber_of_p (lift_to_extended_index ξ), MvPolynomial.eval (lift_to_extended_index ξ) U.Δ ^ a * ∑ i, E i x * ξ 1 ^ (i : ℕ))
    ((((m + 1) * C) ^ 2) ^ U.degree_2)
    (fun h => hU.1 (MvPolynomial.rename_injective _ (fun _ _ _ => Subsingleton.elim _ _) (h.trans (map_zero _).symm)))
    (by
      intro ξ hξ
      obtain ⟨r, hr, σ, -, h1, h2⟩ := local_bijection_near_nonzero_discriminant l.lintegral_tsum_ite_eq_change_of_vars hU ((eval_rename_projection ξ _).symm.trans_ne hξ)
      have : DifferentiableAt ℂ
          (fun ζ => ∏ j, MvPolynomial.eval (lift_to_extended_index ζ) U.Δ ^ a * ∑ i, E i (σ j (lift_to_extended_index ζ)) * ζ 1 ^ (i : ℕ)) ξ := by
        refine (HasFDerivAt.finsetProd fun j _ => DifferentiableAt.hasFDerivAt ?_).differentiableAt
        refine ((((mv_poly_eval_differentiable_monodromy_covering_lifts U.Δ).comp hbase) ξ).pow a).mul (DifferentiableAt.fun_sum fun i _ => ?_)
        exact ((((hE i).1 _ _ (h1 j)).differentiableAt (ball_mem_nhds _ hr)).comp ξ (hbase ξ)).mul
          ((differentiableAt_apply (𝕜 := ℂ) 1 ξ).pow _)
      refine (this.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [projection_continuous_analytic_root_trivialization.continuousAt.eventually (ball_mem_nhds _ hr)] with ζ hζ
        using finprod_via_bijection (h2 _ hζ) _)
    (by
      intro ξ hξ
      obtain ⟨r, hr, σ, -, h1, h2⟩ := local_bijection_near_nonzero_discriminant l.lintegral_tsum_ite_eq_change_of_vars hU (eval_rename_projection ξ _ ▸ hξ)
      have hm := mem_ball_self (x := lift_to_extended_index ξ) hr
      have h0 := one_plus_sum_sq_norms_pos ξ
      rw [finprod_via_bijection (h2 _ hm), norm_prod, ← Finset.prod_pow, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
      refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => pow_le_pow_left₀ (norm_nonneg _)
        (mv_poly_eval_norm_bound_analytic_root_trivialization hC ((h1 j).2.2 _ hm).2 fun i => hb i _ ((h1 j).2.2 _ hm).1) 2).trans_eq (by simp))
  refine ⟨Q, fun ξ hξ => ?_⟩
  obtain ⟨r, hr, σ, -, -, h2⟩ := local_bijection_near_nonzero_discriminant l.lintegral_tsum_ite_eq_change_of_vars hU hξ
  have hσ := h2 _ (mem_ball_self hr)
  rw [← hQ ξ (by rwa [eval_rename_projection]), finprod_via_bijection hσ, Finset.prod_ne_zero_iff, ← hσ.image_eq]
  simp only [Finset.mem_univ, image_univ, forall_mem_range, mul_ne_zero_iff, pow_ne_zero a hξ, ne_eq, forall_const,
    not_false_eq_true, true_and]

theorem existence_specialization_t (hU : U.valid_branch_chart) (hE : ∀ x ∈ U.Ω, ∃ i, E i x ≠ 0) (v : lifting_data_valuation_ring_axioms 1) :
    ∃ t : ℂ, ∀ x ∈ U.fiber_of_p v, ∑ i, E i x * t ^ (i : ℕ) ≠ 0 := by
  have hfin : (⋃ x ∈ U.fiber_of_p v, {t : ℂ | ∑ i, E i x * t ^ (i : ℕ) = 0}).Finite := by
    refine (hU.2.2.2 v).biUnion fun x hx => ?_
    obtain ⟨j, hj⟩ := hE x hx.1
    have kernel_nonzero : (∑ i, C (E i x) * X ^ (i : ℕ) : ℂ[X]) ≠ 0 := fun h => hj (by
      simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using congrArg (coeff · j) h)
    refine (finite_setOfPred_isRoot kernel_nonzero).subset fun t ht => ?_
    simpa [eval_finsetSum] using ht
  obtain ⟨t, ht⟩ := hfin.exists_notMem
  exact ⟨t, fun x hx h => ht (mem_iUnion₂.2 ⟨x, hx, h⟩)⟩

theorem aeval_nonvanishing {Δ : MvPolynomial (Fin 2) ℂ} {a t : ℂ} (h : MvPolynomial.eval ![a, t] Δ ≠ 0) :
    MvPolynomial.aeval ![MvPolynomial.C a, MvPolynomial.X (0 : Fin 1)] Δ ≠ 0 := fun h0 => h (by
  have := MvPolynomial.comp_aeval_apply ![MvPolynomial.C a, MvPolynomial.X (0 : Fin 1)]
    (MvPolynomial.aeval fun _ => t) Δ
  rw [h0, map_zero, MvPolynomial.aeval_eq_eval] at this
  refine Eq.trans (congrArg (MvPolynomial.eval · Δ) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))) this.symm <;> simp)

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3.analytic_root_trivialization
