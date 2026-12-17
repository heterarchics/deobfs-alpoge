import Proofs.local_section_smoothness
import Proofs.saturation_algebraic_dependence

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace valuation_bounded_elements

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n}

theorem implies_integral_eq (mem_iterated_kernel_iff : chart_function_algebra_property) (hU : U.valid_branch_chart) {f : X → ℂ} (hf : U.polynomial_growth_holomorphic f) :
    ∃ P : Polynomial (MvPolynomial (Fin n) ℂ), ∀ x ∈ U.Ω, P.eval₂ (MvPolynomial.eval (U.p x)) (f x) = 0 ∧
      ∃ s, P.eval₂ (MvPolynomial.eval (U.p x)) s ≠ 0 := by
  obtain ⟨a, P, hP⟩ := (mem_iterated_kernel_iff n X U hU).2.2.2 f hf
  refine ⟨P.comp (Polynomial.C (U.Δ ^ a) * Polynomial.X), fun x hx => ?_⟩
  have hΔ := hU.2.1 x hx
  have hfin := hU.2.2.2 (U.p x)
  have key : ∀ s, (P.comp (Polynomial.C (U.Δ ^ a) * Polynomial.X)).eval₂ (MvPolynomial.eval (U.p x)) s =
      ∏ z ∈ hfin.toFinset, MvPolynomial.eval (U.p x) U.Δ ^ a * (s - f z) := fun s => by
    rw [Polynomial.eval₂_comp, hP _ hΔ, finprod_mem_eq_finite_toFinset_prod _ hfin]
    simp [mul_sub, Polynomial.eval₂_pow]
  refine ⟨?_, ?_⟩
  · rw [key]
    exact Finset.prod_eq_zero (i := x) (hfin.mem_toFinset.2 ⟨hx, rfl⟩) (by simp)
  · obtain ⟨s, hs⟩ := (hfin.image f).exists_notMem
    refine ⟨s, ?_⟩
    rw [key]
    refine Finset.prod_ne_zero_iff.2 fun z hz => mul_ne_zero (pow_ne_zero _ hΔ) (sub_ne_zero.2 fun e => hs ?_)
    exact ⟨z, hfin.mem_toFinset.1 hz, e.symm⟩

theorem not_independent_functions (sh : covering_basic_properties) (mem_iterated_kernel_iff : chart_function_algebra_property) (hU : U.connected_branch_chart) {h : X → ℂ} (hh : U.polynomial_growth_holomorphic h)
    {f : Fin (n + 1) → X → ℂ} (hf : ∀ i, U.polynomial_growth_holomorphic (f i)) : ¬ U.Indep f h := by
  intro hind
  obtain ⟨x₀, hx₀, hh₀, -⟩ := hind 1 one_ne_zero
  let M : Subalgebra ℂ ({x // x ∈ U.Ω ∧ h x ≠ 0} → ℂ) :=
    { carrier := {u | ∃ F, U.polynomial_growth_holomorphic F ∧ ∀ y, u y = F y.1}
      mul_mem' := fun ⟨F, hF, e⟩ ⟨G, hG, e'⟩ => ⟨_, bounded_product_v2 hF hG, fun y => by simp [e, e']⟩
      add_mem' := fun ⟨F, hF, e⟩ ⟨G, hG, e'⟩ => ⟨_, regular_add hF hG, fun y => by simp [e, e']⟩
      algebraMap_mem' := fun c => ⟨_, regular_constant_function c, fun y => rfl⟩ }
  have hdom : ∀ u ∈ M, ∀ v ∈ M, u * v = 0 → u = 0 ∨ v = 0 := by
    rintro u ⟨F, hF, e⟩ v ⟨G, hG, e'⟩ huv
    by_contra hc
    obtain ⟨hu, frame_derivative_formula⟩ := not_or.1 hc
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hu
    obtain ⟨z, hz⟩ := Function.ne_iff.1 frame_derivative_formula
    obtain ⟨w, hw, h1, h2⟩ :=
      nonzero_intersection sh hU hF.1 hG.1 ⟨y.1, y.2.1, e y ▸ hy⟩ ⟨z.1, z.2.1, e' z ▸ hz⟩
    obtain ⟨w', hw', h3, h4⟩ := nonzero_intersection sh hU (analytic_on_mul hF.1 hG.1) hh.1
      ⟨w, hw, mul_ne_zero h1 h2⟩ ⟨x₀, hx₀, hh₀⟩
    have := congrFun huv ⟨w', hw', h4⟩
    rw [Pi.mul_apply, e, e'] at this
    exact h3 this
  obtain ⟨Q, hQ, hQ'⟩ := algebraic_element_satisfies_polynomial M hdom (fun y => U.p y.1)
    (fun i => ⟨_, mvpoly_eval_preserves_differentiability (MvPolynomial.X i), fun y => by simp⟩)
    (by
      rintro u ⟨F, hF, e⟩
      obtain ⟨P, hP⟩ := implies_integral_eq mem_iterated_kernel_iff hU.1 hF
      exact ⟨P, fun y => e y ▸ (hP y.1 y.2.1).1, ⟨x₀, hx₀, hh₀⟩, (hP x₀ hx₀).2⟩)
    (f := fun i y => f i y.1) (fun i => ⟨_, hf i, fun _ => rfl⟩) (h := fun y => h y.1) ⟨_, hh, fun _ => rfl⟩
    fun y => y.2.2
  obtain ⟨x, hx, h1, h2⟩ := hind Q hQ
  exact h2 (hQ' ⟨x, hx, h1⟩)

end valuation_bounded_elements

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
