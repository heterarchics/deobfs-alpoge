import Proofs.jacobian_criterion_height
import Proofs.poly_coefficient_norms

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open diophantine_approximation_height_bounds (ht)

namespace poly_degree_height_bounds
variable {k γ ι : Type} [Field k]

theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 hg hP

theorem mvpoly_variable_satisfies {σ : Type} (i : σ) : main_estimates_and_descent 1 (X i : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.1 i

theorem degree_bound_rename_injective {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) (f : σ → τ) :
    main_estimates_and_descent g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := bounded_poly_closure_properties_holds σ τ g 0 P 0
  exact h hP f

theorem gheight_optionEquivLeft {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ} (hR : main_estimates_and_descent g R) :
    bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := bounded_poly_closure_properties_holds σ σ g 0 0 0
  exact h R hR

theorem subst_then_aeval_equals_custom_eval (c : γ → k) (y : ι → k) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (subst c f) = aeval (Sum.elim c y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with j | j <;> simp

theorem option_eval2_eq_aeval (c : γ → k) (y : k) (Q : MvPolynomial (Option γ) ℤ) :
    (optionEquivLeft ℤ γ Q).eval₂ (aeval c).toRingHom y = aeval (fun o => o.elim y c) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | j <;> simp

theorem height_nonneg_height_reduction_main_theorem {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem one_le_height_bound [NumberField k] [Fintype γ] (c : γ → k) : 1 ≤ conductor_sum c := by
  unfold conductor_sum
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => height_nonneg_height_reduction_main_theorem (c j)
  linarith

theorem growth_function_dominates {b : ℕ} {G : ℕ → ℕ} (hG : dominates_tower b G) (n : ℕ) : n ≤ G n ∧ b * (n + 1) < G n := by
  have house_pow_le_pow_house : (b + n + 2) ^ 2 ≤ tower_growth_function_number_field_approximation_and_witt_vectors b n :=
    Nat.pow_le_pow_right (by omega) ((by norm_num : 2 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  have hsq : n ≤ (b + n + 2) ^ 2 := (by omega : n ≤ b + n + 2).trans (Nat.le_self_pow two_ne_zero _)
  have hlt : b * (n + 1) < (b + n + 2) ^ 2 := by nlinarith
  exact ⟨hsq.trans (house_pow_le_pow_house.trans (hG.2 n)), hlt.trans_le (house_pow_le_pow_house.trans (hG.2 n))⟩

theorem iterate_growth_lower_bound_field_lifting_and_implicit_function {b : ℕ} {G : ℕ → ℕ} (hG : dominates_tower b G) (n m : ℕ) : m ≤ G^[n] m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (growth_function_dominates hG _).1

theorem ht_monotone_in_diameter [NumberField k] {b : ℕ} {G : ℕ → ℕ} (hG : dominates_tower b G) (bounded_integral_power_and_root : parametrized_height_bounds.log_height_bounds_2 G)
    (embed_extended_into_augmented : jacobian_determinant_valuation_bounds b G) {d g : ℕ} {𝓛 : system_data (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k} (hd : d ≤ b)
    (hsize : 𝓛.size_bound_class g) (hst : nonvanishing_jacobian_on_embedding 𝓛 c a) (hs : 𝓛.s = 0) (l : Fin d) :
    ht (a l) ≤ G (G (G g)) * conductor_sum c := by
  have hg : 1 ≤ G g := by
    have hpos : 0 < tower_growth_function_number_field_approximation_and_witt_vectors b g := by unfold tower_growth_function_number_field_approximation_and_witt_vectors; positivity
    exact hpos.trans_le (hG.2 g)
  set T := Finset.univ.map 𝓛.e
  have hT : ∀ t : T, False := fun t => by
    obtain ⟨j, -, -⟩ := Finset.mem_map.1 t.2
    exact absurd j.2 (by omega)
  obtain ⟨P, hPb, hP0, hPx⟩ := embed_extended_into_augmented (G g) k k 𝓛.γ (Fin d) c T 𝓛.R (X (.inr l)) a
    (by simp; omega)
    (fun i => integrality_degree_monotone_polynomial_homogenization_lift (growth_function_dominates hG g).1 (hsize.2.1 i))
    (integrality_degree_monotone_polynomial_homogenization_lift hg (mvpoly_variable_satisfies _)) hst
  set e : 𝓛.γ ⊕ Option T → Option 𝓛.γ := Sum.elim some fun _ => none
  have hunique : ∀ f : Option T → k, f = fun _ => f none := by
    intro f; funext o; rcases o with _ | t
    · rfl
    · exact (hT t).elim
  have heval : ∀ y, (optionEquivLeft ℤ 𝓛.γ (rename e P)).eval₂ (aeval c).toRingHom y =
      aeval (Sum.elim c fun _ => y) P := by
    intro y
    have hcomp : (fun o => o.elim y c) ∘ e = Sum.elim c fun _ => y := by
      funext o; rcases o with j | o <;> rfl
    rw [option_eval2_eq_aeval, aeval_rename, hcomp]
  have hsub : ∀ f : Option T → k, aeval f (subst c P) = aeval (Sum.elim c fun _ => f none) P := by
    intro f; rw [subst_then_aeval_equals_custom_eval]; conv_lhs => rw [hunique f]
  have hbound := bounded_integral_power_and_root (G (G g)) k 𝓛.γ c (a l) _ (gheight_optionEquivLeft (degree_bound_rename_injective hPb e))
    (by
      by_contra cubic_diophantine_bound_for_helper_fn
      push Not at cubic_diophantine_bound_for_helper_fn
      apply hP0
      refine MvPolynomial.funext fun f => ?_
      show aeval f (subst c P) = aeval f 0
      rw [map_zero, hsub, ← heval, Polynomial.eval₂_eq_sum_range]
      simp [cubic_diophantine_bound_for_helper_fn])
    (by rw [heval]; rw [hsub] at hPx; simpa [subst] using hPx)
  simpa [conductor_sum] using hbound

end poly_degree_height_bounds

open poly_degree_height_bounds in
theorem transfer_property_G_to_Gprime_field_jacobian_criterion_main_2 : poly_degree_height_bounds := by
  intro b G G' reduce_polynomial_identity_to_S bounded_integral_power_and_root embed_extended_into_augmented k _ _ d g 𝓛 c a hd hsize hst hs
  have hG := reduce_polynomial_identity_to_S.1
  set N := G (G (G g))
  have hH := one_le_height_bound c
  have hypothesis_name : ∑ l, ht (a l) ≤ d * (N * conductor_sum c) := by
    calc ∑ l, ht (a l) ≤ ∑ _l : Fin d, N * conductor_sum c :=
          Finset.sum_le_sum fun l _ => ht_monotone_in_diameter hG bounded_integral_power_and_root embed_extended_into_augmented hd hsize hst hs l
      _ = d * (N * conductor_sum c) := by simp [Finset.sum_const]
  have hconst : d * (N + 1) < G' g := by
    have h1 : d * (N + 1) < G N := ((Nat.mul_le_mul_right _ hd).trans_lt (growth_function_dominates hG N).2)
    have h4 : G N = G^[4] g := by simp only [N, Function.iterate_succ_apply', Function.iterate_zero_apply]
    have h_sub_ne_zero : G^[4] g ≤ G^[9] g := by
      rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
      exact iterate_growth_lower_bound_field_lifting_and_implicit_function hG 5 _
    exact h1.trans_le ((h4 ▸ h_sub_ne_zero).trans (reduce_polynomial_identity_to_S.2 g))
  have h_const_bound : ((d * (N + 1) : ℕ) : ℝ) < G' g := by exact_mod_cast hconst
  have hpos : (0 : ℝ) < conductor_sum c := by linarith
  calc ∑ l, ht (a l) + d ≤ d * (N * conductor_sum c) + d * conductor_sum c := by
        gcongr
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    _ = ((d * (N + 1) : ℕ) : ℝ) * conductor_sum c := by push_cast; ring
    _ < G' g * conductor_sum c := mul_lt_mul_of_pos_right h_const_bound hpos

end bounded_height_framework.field_jacobian_criterion_main
