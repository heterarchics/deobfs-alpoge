import Proofs.holomorphic_function_dependence
import Proofs.poly_derivative_nonvanishing

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace valuation_bounded_elements

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n}

private theorem nonvanishing_eval_point (sh : covering_basic_properties) (hU : U.connected_branch_chart) {f : Fin n → X → ℂ} {h g : X → ℂ}
    (hf : ∀ i, U.monodromy_around_circle (f i)) (hh : U.monodromy_around_circle h) (hg : U.monodromy_around_circle g) (hg₀ : ∃ x ∈ U.Ω, g x ≠ 0) (hi : U.Indep f h)
    {q : MvPolynomial (Fin n) ℂ} (hq : q ≠ 0) :
    ∃ x ∈ U.Ω, h x ≠ 0 ∧ g x ≠ 0 ∧ MvPolynomial.eval (fun i => f i x / h x) q ≠ 0 := by
  obtain ⟨-, -, -, -, -, hc, hd, -⟩ := sh n X U hU.1
  obtain ⟨x, hx, hhx, q_pair⟩ := hi q hq
  have h1 : ContinuousWithinAt (fun y => MvPolynomial.eval (fun i => f i y / h y) q) U.Ω x :=
    (mv_poly_eval_differentiable_monodromy_covering_lifts q).continuous.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_pi.2 fun i => (hc _ (hf i) x hx).div (hc _ hh x hx) hhx)
  have h2 := eventually_nhdsWithin_iff.1 (((hc _ hh x hx).eventually (isOpen_ne.mem_nhds hhx)).and
    (h1.eventually (isOpen_ne.mem_nhds q_pair)))
  obtain ⟨y, hy, hy'⟩ :=
    ((mem_closure_iff_frequently.1 ((hd hU.2.isPreconnected g hg hg₀).1 hx)).and_eventually h2).exists
  exact ⟨y, hy.1, (hy' hy.1).1, hy.2, (hy' hy.1).2⟩

end valuation_bounded_elements

open valuation_bounded_elements in
theorem prop_alias_a_theorem : covering_implies_function_algebra := by
  intro sh mem_iterated_kernel_iff n X _ U h hU hh
  refine ⟨fun f hf => not_independent_functions sh mem_iterated_kernel_iff hU hh hf, fun f g g' hf hi hg hg' hg₀ => ?_⟩
  have not_indep_x := not_independent_functions sh mem_iterated_kernel_iff hU (bounded_product_v2 hh hg')
    (f := Fin.cons (fun x => g x * h x) fun i x => f i x * g' x)
    (Fin.cases (bounded_product_v2 hg hh) fun i => bounded_product_v2 (hf i) hg')
  simp only [structure_with_polynomial_data.Indep, not_forall, not_exists, not_and, not_not] at not_indep_x
  obtain ⟨Q, hQ, hz⟩ := not_indep_x
  obtain ⟨P, hP, y, hy⟩ := nonzero_poly_derivative_nonvanishing (Y := {x // x ∈ U.Ω ∧ h x ≠ 0 ∧ g' x ≠ 0})
    (fun y i => f i y / h y) (fun y => g y / g' y) (fun q hq => by
      obtain ⟨x, hx, h1, h2, h3⟩ := nonvanishing_eval_point sh hU (fun i => (hf i).1) hh.1 hg'.1 hg₀ hi hq
      exact ⟨⟨x, hx, h1, h2⟩, h3⟩) hQ (by
      rintro ⟨x, hx, h1, h2⟩
      refine Eq.trans (congrArg (MvPolynomial.eval · Q) (funext fun i => ?_)) (hz x hx (mul_ne_zero h1 h2))
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        field_simp
      · simp only [Fin.cons_succ]
        field_simp)
  exact ⟨P, fun x hx h1 h2 => hP ⟨x, hx, h1, h2⟩, y, y.2.1, y.2.2.1, y.2.2.2, hy⟩

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
