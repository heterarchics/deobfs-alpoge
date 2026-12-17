import Proofs.discriminant_local_sections

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace parametrized_family_polynomial

theorem parametrized_family_to_univariate_polynomial {n d : ℕ} {S : Set (complex_vector_main_multivariable_approximation n)} {F : complex_vector_main_multivariable_approximation n → ℂ → ℂ}
    (hF : ∀ ξ ∈ S, ∃ y : Fin d → ℂ, ∀ s, F ξ s = ∏ i, (s - y i))
    (hQ : ∀ s, ∃ Q : MvPolynomial (Fin n) ℂ, ∀ ξ ∈ S, F ξ s = MvPolynomial.eval ξ Q) :
    ∃ P : Polynomial (MvPolynomial (Fin n) ℂ), ∀ ξ ∈ S, ∀ s, P.eval₂ (MvPolynomial.eval ξ) s = F ξ s := by
  classical
  choose Q hQ using hQ
  set v : Fin (d + 1) → ℂ := fun j => (j : ℕ)
  have fatou_component : Set.InjOn v (Finset.univ : Finset (Fin (d + 1))) := fun i _ j _ h =>
    Fin.ext (Nat.cast_injective (R := ℂ) h)
  refine ⟨∑ j, Polynomial.C (Q (v j)) * (Lagrange.basis Finset.univ v j).map MvPolynomial.C, fun ξ hξ s => ?_⟩
  obtain ⟨y, hy⟩ := hF ξ hξ
  set G : Polynomial ℂ := ∏ i, (Polynomial.X - Polynomial.C (y i)) with hG
  have const_fn_bound : ∀ t, G.eval t = F ξ t := fun t => by simp [hG, hy, Polynomial.eval_prod]
  have total_coeff_degree : G.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [hG, Polynomial.degree_prod]
    simp only [Polynomial.degree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
    exact_mod_cast Nat.lt_succ_self d
  have hC : (MvPolynomial.eval ξ).comp MvPolynomial.C = RingHom.id ℂ := RingHom.ext fun c => by simp
  rw [← const_fn_bound s, Lagrange.eq_interpolate fatou_component total_coeff_degree, Lagrange.interpolate_apply, Polynomial.eval₂_finsetSum,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map, hC, Polynomial.eval₂_id, Polynomial.eval_mul,
    Polynomial.eval_C, const_fn_bound, hQ _ ξ hξ]

end parametrized_family_polynomial

theorem liouville_implies_chart_function_algebra_property : liouville_implies := by
  intro sh li n X _ U hU
  refine ⟨mvpoly_eval_preserves_differentiability, fun f g hf hg => ⟨regular_add hf hg, bounded_product_v2 hf hg⟩, fun f g => regular_function_eq_on,
    fun f hf => ?_⟩
  obtain ⟨V_smoothness_transfer, a, C, hC⟩ := hf
  refine ⟨a, parametrized_family_polynomial.parametrized_family_to_univariate_polynomial (d := U.max_fiber_cardinality) (S := {ξ | MvPolynomial.eval ξ U.Δ ≠ 0})
    (F := fun ξ s => ∏ᶠ x ∈ U.fiber_of_p ξ, (s - MvPolynomial.eval ξ U.Δ ^ a * f x)) (fun ξ hξ => ?_) fun s => ?_⟩
  · obtain ⟨r, hr, σ, -, -, hσ⟩ := local_bijection_near_nonzero_discriminant sh hU hξ
    exact ⟨fun i => MvPolynomial.eval ξ U.Δ ^ a * f (σ i ξ), fun s =>
      finprod_bijection_reindex_mul (hσ ξ (mem_ball_self hr)) _⟩
  · obtain ⟨Q, hQ⟩ := fiberwise_product_is_polynomial sh li hU
      (f := fun x => s - MvPolynomial.eval (U.p x) U.Δ ^ a * f x)
      (analytic_on_sub (analytic_on_const s) (analytic_on_mul (holomorphic_pow (analytic_on_mvpolynomial_eval U.Δ) a) V_smoothness_transfer)) (m := a * (U.Δ.totalDegree + 1))
      (C := ‖s‖ + C) fun x hx => by
        have h₁ : 1 ≤ (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := one_le_pow₀ (one_le_one_plus_norm_bound _)
        have h₂ := hC x hx
        have h₃ := norm_sub_le s (MvPolynomial.eval (U.p x) U.Δ ^ a * f x)
        rw [norm_mul, norm_pow] at h₃
        nlinarith [norm_nonneg s]
    refine ⟨Q, fun ξ hξ => (finprod_mem_congr rfl fun x hx => ?_).trans (hQ ξ hξ)⟩
    rw [show U.p x = ξ from hx.2]

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
