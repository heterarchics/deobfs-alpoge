import Proofs.quadratic_form_valuation
import Proofs.bounded_submodule_norm

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem basis_ordering_sum_formula_valuation_module_main_theorems_2 : basis_ordering_sum_formula_holds := by
  intro L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch h_span_ideal ρ o e M add_order_eq_n hch
  have := hx.closed
  let S : ℕ → Submodule K W := fun k => Submodule.span K (e '' {j : Fin ρ | (j : ℕ) < k})
  have key : ∀ k, k ≤ ρ → linear_constraints L Ω (c (S k)) (∑ i ∈ Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < k), (M i - D)) ∧
      ch (S k) = ∑ i ∈ Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < k), B (M i - D) (M i - D) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : S 0 = ⊥ := by simp [S]
      have rational_in_zmultiples_implies_zero : Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < 0) = ∅ := by simp
      rw [h0, rational_in_zmultiples_implies_zero, h_span_ideal.bot.1, h_span_ideal.bot.2, Finset.sum_empty, Finset.sum_empty]
      exact ⟨linear_constraints.rfl, rfl⟩
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      let i : Fin ρ := ⟨k, by omega⟩
      have hS : S (k + 1) = S k ⊔ K ∙ e i := by
        have : {j : Fin ρ | (j : ℕ) < k + 1} = {j : Fin ρ | (j : ℕ) < k} ∪ {i} := by
          ext j
          simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff, Fin.ext_iff, i]
          omega
        simp only [S]
        rw [this, Set.image_union, Set.image_singleton, Submodule.span_union]
      have hf : Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < k + 1) =
          insert i (Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i]
        omega
      have hi : i ∉ Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < k) := by simp [i]
      have h_set_eq_singleton : {j | monomial_order_lt_single o j i} = {j : Fin ρ | (j : ℕ) < k} := by
        ext j
        simp only [Set.mem_setOf_eq, add_order_eq_n, Fin.lt_def, i]
      have hst : matrix_reduction_step L Ω G (S k) (e i) (M i) := by
        have := hch i
        rwa [h_set_eq_singleton] at this
      have st := h_span_ideal.step _ _ _ hst
      rw [hS, hf, Finset.sum_insert hi, Finset.sum_insert hi]
      refine ⟨?_, by linarith [st.2, ih.2]⟩
      have := st.1.add ih.1
      rwa [sub_add_cancel] at this
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := key ρ le_rfl
  have hS : S ρ = ⊤ := by
    have : {j : Fin ρ | (j : ℕ) < ρ} = Set.univ := Set.eq_univ_of_forall fun j => j.isLt
    simp only [S]
    rw [this, Set.image_univ, Basis.span_eq]
  have hf : Finset.univ.filter (fun j : Fin ρ => (j : ℕ) < ρ) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ => j.isLt
  rw [hS, hf] at ceiling_quotient_formula degree_formula_local_embedding_approximation
  exact ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩

end bounded_height_framework.scheme_height_bounds.integral_element_structure
