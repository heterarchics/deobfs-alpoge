module
public import Proofs.implicit_function_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.field_lifting_and_implicit_function
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field
open Fintype (card)

namespace monotonicity_helpers

theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  have fiber_product_construction : id ≤ G := fun b =>
    calc b ≤ b + 2 := Nat.le_add_right b 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
      _ ≤ G b := hG.2 b
  exact Function.monotone_iterate_of_id_le fiber_product_construction hij b

theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : main_estimates_and_descent e P) :
    main_estimates_and_descent e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

end monotonicity_helpers

open monotonicity_helpers in
theorem algebraic_independence_descent_holds : algebraic_independence_descent_field_lifting_and_implicit_function := by
  intro G hG f_is_additive g σ ν F _ _ _ _ _ S X c' x' c x hS homogeneous_submodule_as_span not_indep_x
  let E : alg_indep_data_algebraic_independence_bounding := ⟨X.K, S.U ⊕ S.T, S.combined_evaluation_algebraic_independence_bounding c' (x' ∘ .inl), hS.indep⟩
  have weighted_monomial_function : E.good_tuple_structure_truncated_gauge_approximation (G g) (x' ∘ .inl) := by
    refine ⟨?_, ?_, fun l => hS.size.2.1 (.inl l)⟩
    · have := hS.card_le
      change card (S.U ⊕ S.T) ≤ G g
      omega
    · have h1 : card σ ≤ card (σ ⊕ ν) := by rw [Fintype.card_sum]; omega
      have := hS.card_le
      omega
  obtain ⟨H, h_alg_indep_apply, h_second_component_10, h_remaining_9⟩ := f_is_additive.2.2.1 E (G g) σ (x' ∘ .inl) weighted_monomial_function not_indep_x
  refine ⟨H, h_alg_indep_apply, integrality_degree_monotone_polynomial_homogenization_lift (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num : 2 ≤ 10) g) h_second_component_10, ?_⟩
  have h' : aeval (Sum.elim c' x') (rename (Sum.inr ∘ Sum.inl : σ → S.γ ⊕ (σ ⊕ ν)) H) = 0 := by
    rw [aeval_rename]
    exact h_remaining_9
  have := homogeneous_submodule_as_span _ h'
  rw [aeval_rename] at this
  exact this

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.field_lifting_and_implicit_function
