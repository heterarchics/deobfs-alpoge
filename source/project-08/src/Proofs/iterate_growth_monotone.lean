module
public import Proofs.implicit_function_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.field_lifting_and_implicit_function
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field

namespace iterate_growth_and_degree_monotone

theorem growth_function_lower_bound_b {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b := by
  have h : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun a => growth_function_lower_bound_b hG a) k _

theorem integrality_degree_monotone_polynomial_homogenization_lift {a b : ℕ} (hab : a ≤ b) {ι : Type} {P : MvPolynomial ι ℤ} (h : main_estimates_and_descent a P) : main_estimates_and_descent b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

theorem eval_vanishes_monotone {a b : ℕ} (hab : a ≤ b) {ι R : Type} [CommRing R] {t : ι → R} (h : has_small_degree_annihilator a t) :
    has_small_degree_annihilator b t := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift hab hb, he⟩

end iterate_growth_and_degree_monotone

open iterate_growth_and_degree_monotone in
theorem approximation_or_embedding_existence_alias : approximation_or_embedding_existence := by
  intro G hG f_is_additive h_bound_54 g σ ν _ _ _ _ S X c' x' 𝒢 hS h_extra_26 F _ c x hspec
  let E : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := S.U ⊕ S.T, y := S.combined_evaluation_algebraic_independence_bounding c' (x' ∘ .inl), indep := hS.indep }
  have t_pow_bound : G g ≤ G^[30] g := iterate_monotone_teichmuller_lift_construction_3 hG (i := 1) (by norm_num) g
  have hcard := hS.card_le
  have bounded_submodule_family : E.good_tuple_structure_truncated_gauge_approximation (G^[30] g) (Sum.elim c' x') := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (S.U ⊕ S.T) ≤ _
      omega
    · rw [Fintype.card_sum]
      omega
    · rintro (j | l)
      · exact eval_vanishes_monotone t_pow_bound (hS.size.1 j)
      · exact eval_vanishes_monotone t_pow_bound (hS.size.2.1 l)
  obtain ⟨h, hb, kernel_nonzero, existence_special_eigenvector⟩ := h_bound_54 E (G^[30] g) _ (Sum.elim c' x') 𝒢 bounded_submodule_family hS.top h_extra_26
  by_cases hz : aeval (Sum.elim c x) h = 0
  · left
    let T : S.U ⊕ S.T → S.γ ⊕ (σ ⊕ ν) := Sum.elim (fun j => .inl j.1) fun i => .inr (.inl i.1)
    have hT : Sum.elim c' x' ∘ T = E.y := by
      funext k
      rcases k with j | i <;> rfl
    have halg : ∀ l, bounded_dependence_with_constant (G (G^[30] g)) E.y (Sum.elim c' x' l) := fun l =>
      eval_vanishes_monotone (growth_function_lower_bound_b hG _) (bounded_submodule_family.2.2 l)
    obtain ⟨H, h_alg_indep_apply, h_second_component_10, h_fourth_component_3⟩ :=
      f_is_additive.2.2.2.2.2.2.2.2.1 E (G (G^[30] g)) _ (Sum.elim c' x') T h hT halg hb kernel_nonzero
    have h32 : G (G (G^[30] g)) ≤ G^[60] g := by
      have e : G (G (G^[30] g)) = G^[2 + 30] g := by rw [Function.iterate_add_apply]; rfl
      rw [e]
      exact iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) g
    refine ⟨H, h_alg_indep_apply, integrality_degree_monotone_polynomial_homogenization_lift h32 h_second_component_10, ?_⟩
    have boolean_component_weight := h_fourth_component_3 F (Sum.elim c x) hspec hz
    convert boolean_component_weight using 3
    funext k
    rcases k with j | i <;> rfl
  · right
    obtain ⟨z, h_z_mem, hzw⟩ := existence_special_eigenvector F (Sum.elim c x) hspec hz
    exact ⟨z, h_z_mem, fun j => hzw (.inl j), fun l => hzw (.inr l)⟩

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.field_lifting_and_implicit_function
