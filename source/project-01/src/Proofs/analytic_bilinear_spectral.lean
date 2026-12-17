import Proofs.analytic_trivialization_lift
import Proofs.schwarz_pick_form_properties
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ideal_saturation_main_theorems.spectral_sl2_analytic.analytic_trivialization_and_metric
open zero_not_in_domain_I
variable {n N : ℕ} {p p' : E n → E N} {y : E n}

theorem not_of_pred {x : E N} (x0 : x ≠ 0) (u : E N) : 0 ≤ fisher_metric_coefficient x u u := by
  by_cases h : ∀ a : ℂ, a • x + u ≠ 0
  · exact (zero_not_in_domain_I.to_nat_primrec x0 h).le
  · obtain ⟨a, z⟩ := not_forall.1 h
    have e := zero_not_in_domain_I.inv_2 one_ne_zero x0 u u a a
    rw [one_smul, one_smul, add_comm, not_not.1 z] at e
    rw [← e]
    simp [fisher_metric_coefficient, inner_product_def]

theorem posSemidef_2 (h : p y ≠ 0) : (to_finsupp_monomial_lemmas p y).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨Matrix.ext fun i j => hermitian_symmetry_schwarz_form_and_metric_smoothness _ _ _, fun w => ?_⟩
  have := not_of_pred h (fderiv ℂ p y (star w))
  rwa [F_b_relation, star_star] at this

theorem ultrafilter_limit_property_via_transfer {τ : E n → E n} {s : E n → ℂ} {y' : E n} (h : AnalyticAt ℂ p y ∧ p y ≠ 0) (h' : AnalyticAt ℂ p' y') (t : τ y = y')
    (hτ : AnalyticAt ℂ τ y) (hs : AnalyticAt ℂ s y) (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) :
    pull (fderiv ℝ τ y) (to_finsupp_monomial_lemmas p' y') = to_finsupp_monomial_lemmas p y := by
  subst t
  obtain ⟨s0, e0⟩ := e.self_of_nhds
  have d1 := h'.differentiableAt.hasFDerivAt.comp y hτ.differentiableAt.hasFDerivAt
  have d2 := hs.differentiableAt.hasFDerivAt.fun_smul h.1.differentiableAt.hasFDerivAt
  have d : ∀ w, fderiv ℂ p' (τ y) (fderiv ℂ τ y w) = s y • fderiv ℂ p y w + fderiv ℂ s y w • p y := fun w =>
    congrArg (· w) (d1.unique (d2.congr_of_eventuallyEq (e.mono fun _ a => a.2)))
  rw [(hτ.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  refine Matrix.ext fun j l => ?_
  have := F_b_relation p' (τ y) (fderiv ℂ τ y (Pi.single j 1)) (fderiv ℂ τ y (Pi.single l 1))
  rw [d, d, e0, zero_not_in_domain_I.inv_2 s0 h.2] at this
  rw [pull, Matrix.mul_assoc]
  exact this.symm

theorem scaled_y0 (a : AnalyticAt ℂ p y) (b : p y ≠ 0) : ContDiffAt ℝ ∞ (energy_functional p) y ∧
    ∀ j k, power_basis_from_adjoin k (fun z => energy_functional p z j) y = to_finsupp_monomial_lemmas p y j k ∧ primrec_list_int_get k (fun z => energy_functional p z j) y = primrec_list_int_get j (fun z => energy_functional p z k) y := by
  refine ⟨contDiffAt_pi.2 fun j => ?_, fun j k => ⟨(quotient_rule_components a b (analytic_at_component a j) k).1, ?_⟩⟩
  · simp only [energy_functional, div_eq_mul_inv]
    exact (inner_composition_contdiff (analytic_at_implies_smooth a) (analytic_at_implies_smooth (analytic_at_component a j))).mul ((inner_composition_contdiff (analytic_at_implies_smooth a) (analytic_at_implies_smooth a)).inv (inner_self_pos b).ne')
  · refine (quotient_rule_components a b (analytic_at_component a j) k).2.trans (Eq.trans ?_ (quotient_rule_components a b (analytic_at_component a k) j).2.symm)
    rw [exponent_phase a j k, mul_comm]
end ideal_saturation_main_theorems.spectral_sl2_analytic.analytic_trivialization_and_metric

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open analytic_trivialization_and_metric in
theorem main_implication_chain_spectral_sl2_analytic_12 : base_hypotheses_spectral_sl2_analytic_2 → homogeneous_fiber_properties → existence_of_section := fun o cl n N Z e h => by
  have k : ∀ x (c : refined_local_solution_data n Z.M), complex_differentiable_chart c → x ∈ c.source → ∃ q, local_analytic_factorization_spectral_sl2_analytic e c q x := fun x c a b =>
    let ⟨_, _, l⟩ := h x
    ⟨_, sigma_fst_is_type_fn o l a b⟩
  choose P Q using fun x => k x _ (Z.c_prime_is_valid x) (mem_chart_source _ x)
  refine ⟨fun x => to_finsupp_monomial_lemmas (P x) (chartAt (E n) x x), fun x => ⟨posSemidef_2 (val (Q x)).1.2, k x⟩, fun c q x l => ?_⟩
  have r : pull_map (fun x => to_finsupp_monomial_lemmas (P x) (chartAt (E n) x x)) c =ᶠ[𝓝 (c x)] to_finsupp_monomial_lemmas q := inductive_hypothesis.eventually_eq_composition_chart l.2.1 ((analytic_trivialization_and_metric.ev l).mono fun z a => by
    obtain ⟨s, s1, s2⟩ := computable_binary_composition_computable_function_closure_5 o cl a (Q z)
    unfold pull_map
    rw [inductive_hypothesis.toP_equals_transition_map a.2.1, c.left_inv a.2.1]
    exact ultrafilter_limit_property_via_transfer (val a).1 (val (Q z)).1.1 (congrArg (chartAt (E n) z) (c.left_inv a.2.1)) (and_of_pred o a.1 (Z.c_prime_is_valid z) a.2.1 (Q z).2.1) s1 s2)
  refine ⟨r, (Eventually.and r l.2.2).mono fun y a => ?_⟩
  rw [a.1]
  exact analytic_trivialization_and_metric.scaled_y0 a.2.1 a.2.2.1
end ideal_saturation_main_theorems.spectral_sl2_analytic
