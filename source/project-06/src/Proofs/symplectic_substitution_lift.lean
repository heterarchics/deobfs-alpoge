import Proofs.lattice_height_reduction
import Proofs.mv_polynomial_l1_norm

noncomputable section
namespace bounded_height_framework.number_field_height
open bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height diophantine_approximation_height_bounds Height
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open Fintype (card)
open bounded_height_framework.field_jacobian_criterion_main (tale_point_data tangent_direction_condition conductor_sum)
variable {F : Type} [Field F]

namespace prop_universal_conditional_with_opaque_conclusion
variable {γ ι : Type}

theorem subst_then_aeval_equals_custom_eval (c : γ → F) (y : ι → F) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (subst c f) = aeval (Sum.elim c y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with k | l <;> simp

theorem subst_rename_commute_polynomial_substitution_lift_relations {σ ν : Type} (c : γ → F) (f : MvPolynomial (γ ⊕ σ) ℤ) :
    subst c (rename (Sum.map id (Sum.inl : σ → σ ⊕ ν)) f) = rename Sum.inl (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with k | l <;> simp

theorem pderiv_rename_inl_is_zero {σ ν : Type} (j : ν) (q : MvPolynomial σ F) :
    pderiv (Sum.inr j) (rename (Sum.inl : σ → σ ⊕ ν) q) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hj => ?_
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (vars_rename Sum.inl q hj)
  exact Sum.inl_ne_inr hi

def rho_def {σ : Type} {r : ℕ} (𝓛 : system_data σ r) (i : σ ⊕ Fin r) : MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => rename (Sum.map id Sum.inl) (𝓛.R i)) 𝓛.ρ i

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ}

omit [Fintype σ] [DecidableEq σ] in
theorem lift_relations_satisfy {𝓛 : system_data σ r} {g : ℕ} (h : 𝓛.size_bound_class g) (i : σ ⊕ Fin r) : main_estimates_and_descent g (rho_def 𝓛 i) := by
  rcases i with i | j
  · exact degree_bound_rename_injective (h.2.1 i) _
  · exact h.2.2 j

theorem combined_map_satisfies {𝓛 : system_data σ r} {c₀ : 𝓛.γ → F}
    {x : σ ⊕ Fin r → F} {V A} (h : tale_point_data 𝓛 c₀ x V A) (hs : 𝓛.s = 0) :
    jacobian_nondegeneracy_algebraic_independence_bounding (∅ : Finset (σ ⊕ Fin r)) (fun i => subst c₀ (rho_def 𝓛 i)) x := by
  have hT : ∀ i, i ∉ Finset.univ.map 𝓛.e := fun i hi => by
    obtain ⟨j, -, -⟩ := Finset.mem_map.1 hi
    exact absurd j.2 (by omega)
  refine ⟨fun i _ => ?_, fun v _ boolean_component_weight => ?_⟩
  · rcases i with i | j
    · simp only [rho_def, Sum.elim_inl, subst_rename_commute_polynomial_substitution_lift_relations, aeval_rename]
      exact h.etale.1 i (hT i)
    · have := h.zero j
      simp only [rho_def, Sum.elim_inr, subst_then_aeval_equals_custom_eval]
      simpa [ring_hom_from_pq, aeval_def] using this
  · have h_generic : (fun i => v (.inl i)) = 0 := by
      refine h.etale.2 _ (fun l hl => absurd hl (hT l)) fun i _ => ?_
      have := boolean_component_weight (.inl i) (Finset.notMem_empty _)
      simpa [Fintype.sum_sum_type, rho_def, subst_rename_commute_polynomial_substitution_lift_relations, pderiv_rename Sum.inl_injective,
        pderiv_rename_inl_is_zero, aeval_rename, eval_rename] using this
    have not_indep_x : (fun j => v (.inr j)) = 0 := by
      by_contra kernel_nonzero
      apply h.h_det_ne_zero_12
      rw [wit_jacobian_determinant, AlgHom.map_det]
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, kernel_nonzero, funext fun j => ?_⟩
      have := boolean_component_weight (.inr j) (Finset.notMem_empty _)
      rw [Fintype.sum_sum_type] at this
      simp only [rho_def, Sum.elim_inr, fun i => congrFun h_generic i, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this
    funext l
    rcases l with l | l
    · exact congrFun h_generic l
    · exact congrFun not_indep_x l

theorem option_eval2_eq_aeval (c : γ → F) (y : F) (Q : MvPolynomial (Option γ) ℤ) :
    (optionEquivLeft ℤ γ Q).eval₂ (aeval c).toRingHom y = aeval (fun o => o.elim y c) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | k <;> simp

theorem bound_a_b_le_G_b {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : a * b ≤ G b ∧ b ≤ G b := by
  have key : a * b ≤ (a + b + 2) ^ 2 ∧ b ≤ (a + b + 2) ^ 2 :=
    ⟨by nlinarith, (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow two_ne_zero _)⟩
  have house_pow_le_pow_house : (a + b + 2) ^ 2 ≤ tower_growth_function_number_field_approximation_and_witt_vectors a b :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  exact ⟨key.1.trans (house_pow_le_pow_house.trans (hG.2 b)), key.2.trans (house_pow_le_pow_house.trans (hG.2 b))⟩

theorem iterate_growth_lower_bound_field_lifting_and_implicit_function {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (bound_a_b_le_G_b hG _).2

theorem ht_monotone_in_diameter [NumberField F] {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (bounded_integral_power_and_root : parametrized_height_bounds.log_height_bounds_2 G)
    (embed_extended_into_augmented : jacobian_determinant_valuation_bounds a G) {g : ℕ} {𝓛 : system_data σ r} {c₀ : 𝓛.γ → F}
    {x : σ ⊕ Fin r → F} {V A} (hcard : card σ + r ≤ a)
    (hsize : 𝓛.size_bound_class g) (h : tale_point_data 𝓛 c₀ x V A) (hs : 𝓛.s = 0) (l : σ ⊕ Fin r) :
    ht (x l) ≤ G (G (G g)) * conductor_sum c₀ := by
  have hg : 1 ≤ G g := by
    have hpos : 0 < tower_growth_function_number_field_approximation_and_witt_vectors a g := by unfold tower_growth_function_number_field_approximation_and_witt_vectors; positivity
    exact hpos.trans_le (hG.2 g)
  obtain ⟨P, hPb, hP0, hPx⟩ := embed_extended_into_augmented (G g) F F 𝓛.γ (σ ⊕ Fin r) c₀ ∅ (rho_def 𝓛) (X (.inr l)) x
    (by simp [Fintype.card_sum]; omega)
    (fun i => integrality_degree_monotone_polynomial_homogenization_lift ((bound_a_b_le_G_b hG g).2) (lift_relations_satisfy hsize i))
    (integrality_degree_monotone_polynomial_homogenization_lift hg (mvpoly_variable_satisfies _)) (combined_map_satisfies h hs)
  set e : 𝓛.γ ⊕ Option ↥(∅ : Finset (σ ⊕ Fin r)) → Option 𝓛.γ := Sum.elim some fun _ => none
  have hunique : ∀ (f : Option ↥(∅ : Finset (σ ⊕ Fin r)) → F), f = fun _ => f none := by
    intro f; funext o; rcases o with _ | ⟨t, ht⟩
    · rfl
    · exact absurd ht (Finset.notMem_empty t)
  have heval : ∀ y, (optionEquivLeft ℤ 𝓛.γ (rename e P)).eval₂ (aeval c₀).toRingHom y =
      aeval (Sum.elim c₀ fun _ => y) P := by
    intro y
    have hcomp : (fun o => o.elim y c₀) ∘ e = Sum.elim c₀ fun _ => y := by
      funext o; rcases o with k | o <;> rfl
    rw [option_eval2_eq_aeval, aeval_rename, hcomp]
  have hsub : ∀ f : Option ↥(∅ : Finset (σ ⊕ Fin r)) → F, aeval f (subst c₀ P) =
      aeval (Sum.elim c₀ fun _ => f none) P := by
    intro f; rw [subst_then_aeval_equals_custom_eval]; conv_lhs => rw [hunique f]
  have hbound := bounded_integral_power_and_root (G (G g)) F 𝓛.γ c₀ (x l) _ (gheight_optionEquivLeft (degree_bound_rename_injective hPb e))
    (by
      by_contra cubic_diophantine_bound_for_helper_fn
      push Not at cubic_diophantine_bound_for_helper_fn
      apply hP0
      refine MvPolynomial.funext fun f => ?_
      show aeval f (subst c₀ P) = aeval f 0
      rw [map_zero, hsub, ← heval, Polynomial.eval₂_eq_sum_range]
      simp [cubic_diophantine_bound_for_helper_fn])
    (by rw [heval]; rw [hsub] at hPx; simpa [subst] using hPx)
  exact hbound

omit [Fintype σ] [DecidableEq σ] in
theorem constant_nonneg_polynomial_substitution_lift_relations [NumberField F] {𝓛 : system_data σ r} {c₀ : 𝓛.γ → F}
    : 0 ≤ conductor_sum c₀ := by
  unfold conductor_sum
  have : ∀ k, 0 ≤ ht (c₀ k) := fun k => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => this k
  linarith

end prop_universal_conditional_with_opaque_conclusion

open prop_universal_conditional_with_opaque_conclusion in
theorem main_result_height_bound_conjectures_and_lattice_reduction : prop_universal_conditional_with_opaque_conclusion := by
  intro a G G' reduce_polynomial_identity_to_S bounded_integral_power_and_root embed_extended_into_augmented F _ _ σ _ _ r g 𝓛 c₀ x V A hcard hsize h hs
  have hypothesis_name := ht_monotone_in_diameter reduce_polynomial_identity_to_S.1 bounded_integral_power_and_root embed_extended_into_augmented hcard hsize h hs
  have hconst : ((a * G (G (G g)) : ℕ) : ℝ) ≤ G' g := by
    have h1 : a * G (G (G g)) ≤ G^[4] g := (bound_a_b_le_G_b reduce_polynomial_identity_to_S.1 _).1
    have h2 : G^[4] g ≤ G^[9] g := by
      rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
      exact iterate_growth_lower_bound_field_lifting_and_implicit_function reduce_polynomial_identity_to_S.1 5 _
    exact_mod_cast (h1.trans h2).trans (reduce_polynomial_identity_to_S.2 g)
  calc ∑ l, ht (x l) ≤ ∑ _l : σ ⊕ Fin r, (G (G (G g)) : ℝ) * conductor_sum c₀ :=
        Finset.sum_le_sum fun l _ => hypothesis_name l
    _ = ((card σ + r : ℕ) : ℝ) * (G (G (G g)) * conductor_sum c₀) := by
        simp [Finset.sum_const, Fintype.card_sum]
    _ ≤ ((a * G (G (G g)) : ℕ) : ℝ) * conductor_sum c₀ := by
        rw [Nat.cast_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (mul_nonneg (Nat.cast_nonneg _) constant_nonneg_polynomial_substitution_lift_relations)
    _ ≤ G' g * conductor_sum c₀ := mul_le_mul_of_nonneg_right hconst constant_nonneg_polynomial_substitution_lift_relations

end bounded_height_framework.number_field_height
