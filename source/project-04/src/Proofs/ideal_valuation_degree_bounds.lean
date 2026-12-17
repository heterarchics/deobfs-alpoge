import Proofs.empty_module_15
import Proofs.effective_complexity_bounds
import Proofs.algebraic_degree_height_bounds
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField reduction_valuation_roth E291425 bounded_ackermann_dependence_framework bounded_polynomial_systems.algebraic_independence_bounding
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace effective_complexity_bounds

variable {σ κ K K' K'' : Type} [Field K] [Algebra dual_algebraic_closure_Q K] [Field K'] [Algebra dual_algebraic_closure_Q K'] [Field K''] [Algebra dual_algebraic_closure_Q K''] {g g' : ℕ}
theorem monomial_product_eval_multilinear_expansion_and_weighted_bounds.mono {P : MvPolynomial σ dual_algebraic_closure_Q} (h : monomial_product_eval_multilinear_expansion_and_weighted_bounds g P) (e : g ≤ g') : monomial_product_eval_multilinear_expansion_and_weighted_bounds g' P := ⟨h.1.trans e, fun m => (h.2 m).mono e⟩
theorem ideal_generated_by_bounded_degree_elements_effective_complexity_bounds.of_fintype_sum {I : Ideal (MvPolynomial σ dual_algebraic_closure_Q)} {s : Set _} (e : I = Ideal.span s) (h : ∀ P ∈ s, monomial_product_eval_multilinear_expansion_and_weighted_bounds g P) : ideal_generated_by_bounded_degree_elements_effective_complexity_bounds g I :=
  le_antisymm (e.le.trans (Ideal.span_mono fun P p => ⟨e.ge (Ideal.subset_span p), h P p⟩)) (Ideal.span_le.2 fun _ p => p.1)
theorem ideal_generated_by_bounded_degree_elements_effective_complexity_bounds.mono {I : Ideal (MvPolynomial σ dual_algebraic_closure_Q)} (h : ideal_generated_by_bounded_degree_elements_effective_complexity_bounds g I) (e : g ≤ g') : ideal_generated_by_bounded_degree_elements_effective_complexity_bounds g' I := .of_fintype_sum h fun _ p => p.2.mono e
theorem ideal_generated_by_bounded_degree_elements_effective_complexity_bounds.le {I J : Ideal (MvPolynomial σ dual_algebraic_closure_Q)} (h : ideal_generated_by_bounded_degree_elements_effective_complexity_bounds g I) (e : ∀ P ∈ I, monomial_product_eval_multilinear_expansion_and_weighted_bounds g P → P ∈ J) : I ≤ J :=
  (le_of_eq h).trans (Ideal.span_le.2 fun P p => e P p.1 p.2)
theorem ideal_generated_by_total_degree_bounded_elements.of_fintype_sum {k : Type} [Field k] {I : Ideal (MvPolynomial σ k)} {s : Set _} (e : I = Ideal.span s) (h : ∀ P ∈ s, totalDegree P ≤ g) : ideal_generated_by_total_degree_bounded_elements g I :=
  le_antisymm (e.le.trans (Ideal.span_mono fun P p => ⟨e.ge (Ideal.subset_span p), h P p⟩)) (Ideal.span_le.2 fun _ p => p.1)
theorem ideal_generated_by_total_degree_bounded_elements.mono {k : Type} [Field k] {I : Ideal (MvPolynomial σ k)} (h : ideal_generated_by_total_degree_bounded_elements g I) (e : g ≤ g') : ideal_generated_by_total_degree_bounded_elements g' I := .of_fintype_sum h fun _ p => p.2.trans e
theorem ideal_generated_by_bounded_degree_elements_effective_complexity_bounds.valuation_implies_total_degree {I : Ideal (MvPolynomial σ dual_algebraic_closure_Q)} (h : ideal_generated_by_bounded_degree_elements_effective_complexity_bounds g I) : ideal_generated_by_total_degree_bounded_elements g I := .of_fintype_sum h fun _ p => p.2.1
theorem exists_nonzero_poly_vanishing_at_point.mono {y : κ → K} {a : K} (h : exists_nonzero_poly_vanishing_at_point y g a) (e : g ≤ g') : exists_nonzero_poly_vanishing_at_point y g' a := h.imp fun _ p => ⟨p.1, p.2.1.trans e, p.2.2⟩
theorem bounded_degree_ideal_with_card_condition.mono [Fintype σ] {a : σ → K} (h : bounded_degree_ideal_with_card_condition g a) (e : g ≤ g') : bounded_degree_ideal_with_card_condition g' a := ⟨h.1.trans e, h.2.mono e⟩
theorem exists_bounded_degree_ratio_representation.mono {w : σ → K} {a : K} (h : exists_bounded_degree_ratio_representation g w a) (e : g ≤ g') : exists_bounded_degree_ratio_representation g' w a := let ⟨p, q, a, b, c⟩ := h; ⟨p, q, a.mono e, b.mono e, c⟩
theorem cost_structure.prop_antitone_in_c {z : σ → K} {z' : σ → K'} (h : cost_structure g' z z') (e : g ≤ g') : cost_structure g z z' := fun P p => h P (p.mono e)
theorem cost_structure.symm {z : σ → K} {z' : σ → K'} (h : cost_structure g z z') : cost_structure g z' z := fun P p => (h P p).symm
theorem cost_structure.trans {z : σ → K} {z' : σ → K'} {h_inductive_4 : σ → K''} (h : cost_structure g z z') (h' : cost_structure g z' h_inductive_4) : cost_structure g z h_inductive_4 := fun P p => (h P p).trans (h' P p)
theorem cost_structure.map (f : K →ₐ[dual_algebraic_closure_Q] K') (z : σ → K) : cost_structure g z (f ∘ z) := fun P _ => by
  rw [show aeval (f ∘ z) P = f (aeval z P) from (comp_aeval_apply z f P).symm]
  exact (map_eq_zero_iff f f.injective).symm
theorem set_closed_under_vanishing_equivalence.mono {S : Set (σ → K)} (h : set_closed_under_vanishing_equivalence g S) (e : g ≤ g') : set_closed_under_vanishing_equivalence g' S := fun z z' p => h z z' (p.prop_antitone_in_c e)
theorem independent_over_k.prop_antitone_in_c {p} {z : σ → K} (h : independent_over_k g' p z) (e : g ≤ g') : independent_over_k g p z := ⟨h.1, fun P q => h.2 P (q.mono e)⟩
theorem independent_over_k.joint_filter {p} {z : σ → K} {z' : σ → K'} (h : independent_over_k g p z) (h' : independent_over_k g p z') : cost_structure g z z' :=
  fun P q => ⟨fun e => h'.1 (h.2 P q e), fun e => h.1 (h'.2 P q e)⟩
theorem independent_over_k.self (z : σ → K) : independent_over_k g (witt_ideal dual_algebraic_closure_Q z) z := ⟨le_rfl, fun _ _ e => e⟩
theorem ideal_generated_by_bounded_degree_elements_effective_complexity_bounds.ideal_subset_vanishing_set {I : Ideal (MvPolynomial σ dual_algebraic_closure_Q)} (h : ideal_generated_by_bounded_degree_elements_effective_complexity_bounds g I) : set_closed_under_vanishing_equivalence g {z : σ → K | I ≤ witt_ideal dual_algebraic_closure_Q z} :=
  fun _ _ s e => h.le fun P p q => (s P q).1 (e p)
theorem valuation_order_equivalence_effective_complexity_bounds.prop_antitone_in_c {O : ValuationSubring K} {O' : ValuationSubring K'} {z : σ → K} {z'} (h : valuation_order_equivalence_effective_complexity_bounds g' O z O' z') (e : g ≤ g') : valuation_order_equivalence_effective_complexity_bounds g O z O' z' :=
  fun P Q p q => h P Q (p.mono e) (q.mono e)
theorem int_natAbs_lt_implies_valuation {q : ℤ} (h : q.natAbs < g) : dimension_parameters g (q : dual_algebraic_closure_Q) := ((bounded_ackermann_dependence_framework.le_of_le_default _).2.2.2.2.1 q le_rfl).mono h
theorem zero_valuation_bound (h : 1 ≤ g) : dimension_parameters g (0 : dual_algebraic_closure_Q) := by simpa using int_natAbs_lt_implies_valuation (q := 0) h
theorem one_valuation_bound (h : 2 ≤ g) : dimension_parameters g (1 : dual_algebraic_closure_Q) := by simpa using int_natAbs_lt_implies_valuation (q := 1) h
theorem monomial_valuation_bound_effective_complexity_bounds {c : dual_algebraic_closure_Q} {m : σ →₀ ℕ} (h : 1 ≤ g) (a : dimension_parameters g c) (b : m.degree ≤ g) : monomial_product_eval_multilinear_expansion_and_weighted_bounds g (monomial m c) :=
  ⟨(totalDegree_monomial_le _ _).trans b, fun n => by rw [coeff_monomial]; split_ifs; exacts [a, zero_valuation_bound h]⟩
theorem constant_polynomial_valuation {c : dual_algebraic_closure_Q} (h : 1 ≤ g) (a : dimension_parameters g c) : monomial_product_eval_multilinear_expansion_and_weighted_bounds g (C c : MvPolynomial σ dual_algebraic_closure_Q) := monomial_valuation_bound_effective_complexity_bounds h a (by simp)
theorem zero_polynomial_valuation_bound (h : 1 ≤ g) : monomial_product_eval_multilinear_expansion_and_weighted_bounds g (0 : MvPolynomial σ dual_algebraic_closure_Q) := by simpa using constant_polynomial_valuation (σ := σ) h (zero_valuation_bound h)
theorem one_polynomial_valuation_bound (h : 2 ≤ g) : monomial_product_eval_multilinear_expansion_and_weighted_bounds g (1 : MvPolynomial σ dual_algebraic_closure_Q) := constant_polynomial_valuation (by omega) (one_valuation_bound h)
theorem mvpoly_variable_in_norm_set (h : 2 ≤ g) (i : σ) : monomial_product_eval_multilinear_expansion_and_weighted_bounds g (X i : MvPolynomial σ dual_algebraic_closure_Q) := monomial_valuation_bound_effective_complexity_bounds (by omega) (one_valuation_bound h) (by simp; omega)
theorem monomial_product_eval_multilinear_expansion_and_weighted_bounds.multi_poly_index_map {P : MvPolynomial σ dual_algebraic_closure_Q} (h : monomial_product_eval_multilinear_expansion_and_weighted_bounds g P) (o : 1 ≤ g) {f : σ → κ} (i : f.Injective) : monomial_product_eval_multilinear_expansion_and_weighted_bounds g (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans h.1, fun m => by
    by_cases e : ∃ u : σ →₀ ℕ, u.mapDomain f = m
    · obtain ⟨u, rfl⟩ := e; rw [coeff_rename_mapDomain _ i]; exact h.2 u
    · rw [coeff_rename_eq_zero _ _ _ fun u p => (e ⟨u, p⟩).elim]; exact zero_valuation_bound o⟩
theorem aeval_valuation_bound_effective_complexity_bounds {w : σ → K} {P} (h : monomial_product_eval_multilinear_expansion_and_weighted_bounds g P) (o : 2 ≤ g) : exists_bounded_degree_ratio_representation g w (aeval w P) := ⟨P, 1, h, one_polynomial_valuation_bound o, by simp, by simp⟩
theorem variable_aeval_valuation_bound (w : σ → K) (o : 2 ≤ g) (i) : exists_bounded_degree_ratio_representation g w (w i) := by simpa using aeval_valuation_bound_effective_complexity_bounds (w := w) (mvpoly_variable_in_norm_set o i) o
end effective_complexity_bounds
