import Proofs.parametrization_bound_framework
set_option autoImplicit false

namespace parametrization_bound_main_framework.G
open MvPolynomial reduction_valuation_roth E291425
variable {ι τ : Type} [Fintype ι] [Fintype τ]

theorem homogeneous_poly_norm_bound_variety_ideal_tools (a : τ → MvPolynomial ι dual_algebraic_closure_Q) (h : ∀ j, (a j).IsHomogeneous 1) : ∃ C : ℝ, ∀ z, weighted_sum_sieve_parameters_and_approximation (fun j => aeval z (a j)) ≤ weighted_sum_sieve_parameters_and_approximation z + C := by
  simpa only [Nat.cast_one, one_mul] using homogeneous_limit_heights.kigami_limit_function a h
theorem ideal_restriction_norm_bound {I : Ideal (MvPolynomial ι dual_algebraic_closure_Q)} (hom : Hom I) (e : τ → ι) (nd : ∀ x : ι → dual_algebraic_closure_Q, I ≤ witt_ideal dual_algebraic_closure_Q x → x ∘ e = 0 → x = 0) :
    ∃ C : ℝ, ∀ x : ι → dual_algebraic_closure_Q, I ≤ witt_ideal dual_algebraic_closure_Q x → weighted_sum_sieve_parameters_and_approximation x ≤ weighted_sum_sieve_parameters_and_approximation (x ∘ e) + C := by
  obtain ⟨t, G, h⟩ := transcendence_bounded_freeness.GoodValuationFamily.dependent_result hom (F := fun j => X (e j)) (δ := 1) (fun j => isHomogeneous_X dual_algebraic_closure_Q (e j)) fun x a b =>
    nd x (fun P p => a P p) (funext fun j => by simpa [transcendence_bounded_freeness.GoodValuationFamily.term_app] using congrFun b j)
  obtain ⟨C₁, h₁⟩ := homogeneous_limit_heights.kigami_limit_function (fun p : ι × τ => G p.1 p.2) fun p => (h p.1).2 p.2
  obtain ⟨C₂, h₂⟩ := homogeneous_poly_norm_bound_variety_ideal_tools (fun i : ι => ∑ j, (X ((i, j), j) : MvPolynomial ((ι × τ) × τ) dual_algebraic_closure_Q)) fun i =>
    .sum _ _ _ fun j _ => isHomogeneous_X _ _
  refine ⟨C₁ + C₂, fun x a => ?_⟩
  have b := h₂ fun p => aeval x (G p.1.1 p.1.2) * (x ∘ e) p.2
  have c := height_pow_reduction_valuation_roth x (t + 1)
  rw [show (fun i => x i ^ (t + 1)) = fun i => ∑ j, aeval x (G i j) * (x ∘ e) j from funext fun i => by
    simpa only [map_sub, map_pow, map_sum, map_mul, aeval_X, sub_eq_zero, Function.comp_apply] using RingHom.mem_ker.1 (a (h i).1)] at c
  simp only [map_sum, aeval_X] at b
  push_cast at c
  linarith [h₁ x, homogeneous_limit_heights.GoodValuationFamily.valuation_mul_pair_le (fun p : ι × τ => aeval x (G p.1 p.2)) (x ∘ e)]

end parametrization_bound_main_framework.G
