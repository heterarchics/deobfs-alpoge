import Proofs.slice_polynomial_eval

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace delta_transform_and_line_filter

private theorem eval_delta_linear_combo {n : ℕ} {X : Type} (U : structure_with_polynomial_data X (n + 1)) (L : complex_vector_main_multivariable_approximation (n + 1) × complex_vector_main_multivariable_approximation (n + 1))
    (s : complex_vector_main_multivariable_approximation 1) : MvPolynomial.eval s (U.line_chart L).Δ = MvPolynomial.eval (L.1 + s 0 • L.2) U.Δ := by
  simp only [structure_with_polynomial_data.line_chart, MvPolynomial.aeval_eq_bind₁]
  rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [MvPolynomial.aeval_bind₁]
  congr 2
  funext i
  simp [mul_comm]

private theorem delta_determines_object {n : ℕ} {X : Type} {U V : structure_with_polynomial_data X n} (h₁ : U.Ω = V.Ω) (h₂ : U.p = V.p)
    (h₃ : ∀ z, MvPolynomial.eval z U.Δ = MvPolynomial.eval z V.Δ) : U = V := by
  cases U
  cases V
  simp only [structure_with_polynomial_data.mk.injEq]
  exact ⟨h₁, h₂, MvPolynomial.funext h₃⟩

private theorem zero_plus_smul_one_eq_self (z : complex_vector_main_multivariable_approximation 1) : (0 : complex_vector_main_multivariable_approximation 1) + z 0 • (1 : complex_vector_main_multivariable_approximation 1) = z := by
  funext i
  simp [Subsingleton.elim i 0]

theorem transform_zero_one_is_identity (X : Type) (C : structure_with_polynomial_data X 1) : C.line_chart (0, 1) = C := by
  refine delta_determines_object ?_ ?_ fun z => ?_
  · ext x
    exact ⟨fun h => h.1, fun h => ⟨h, (zero_plus_smul_one_eq_self (C.p x)).symm⟩⟩
  · funext x i
    exact congrArg (C.p x) (Subsingleton.elim _ _)
  · rw [eval_delta_linear_combo, zero_plus_smul_one_eq_self]

theorem slice_transform_formula {n : ℕ} (X : Type) (U : structure_with_polynomial_data X (n + 2)) (a : complex_vector_main_multivariable_approximation (n + 2)) (L : complex_vector_main_multivariable_approximation (n + 1) × complex_vector_main_multivariable_approximation (n + 1)) :
    (U.slice a).line_chart L =
      U.line_chart (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * L.1 i) L.1, Fin.cons (∑ i, a (Fin.succ i) * L.2 i) L.2) := by
  refine delta_determines_object ?_ rfl fun z => ?_
  · ext x
    have e := cons_polynomial_eval_additive_second a L.1 L.2 (U.p x (Fin.last (n + 1)))
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨h₃, h₄⟩ := (slice_domain_characterization U a x).1 h₁
      exact ⟨h₃, (h₄.symm.trans (congrArg (unit_graph_submodule a) h₂)).trans e⟩
    · rintro ⟨h₁, h₂⟩
      have h₃ : U.p x = unit_graph_submodule a (L.1 + U.p x (Fin.last (n + 1)) • L.2) := h₂.trans e.symm
      have h₄ : (U.slice a).p x = L.1 + U.p x (Fin.last (n + 1)) • L.2 :=
        (congrArg Fin.tail h₃).trans (cons_polynomial_eval_tail _ _)
      exact ⟨(slice_domain_characterization U a x).2 ⟨h₁, by rw [h₄, ← h₃]⟩, h₄⟩
  · rw [eval_delta_linear_combo, eval_delta_linear_combo, slice_discriminant_eval_covering_map_analytic_foundations, cons_polynomial_eval_additive_second]
    rfl

end delta_transform_and_line_filter

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
