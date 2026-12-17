import Proofs.transcendence_growth_bounds
import Proofs.transcendence_degree_bounds_2
import Proofs.poly_coefficient_norms

noncomputable section
namespace bounded_height_framework.transcendence_height_bound_framework
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.transcendence_degree_height_bounds

namespace eval_rename_tower_bounds

theorem option_eval2_eq_aeval {σ K : Type} [CommRing K] (z : σ → K) (v : K) (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval z).toRingHom v = aeval (fun o : Option σ => o.elim v z) H := by
  have h : (Polynomial.eval₂RingHom (aeval z).toRingHom v).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom =
      (aeval (fun o : Option σ => o.elim v z)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h H

theorem rename_eval2_aeval_commute {s n : ℕ} {A : Type} [CommRing A] (T : Fin n → Fin s) (p : MvPolynomial (Fin s) ℤ)
    (Q : Polynomial (MvPolynomial (Fin n) ℤ)) (w : Fin s → A) :
    aeval w (Q.eval₂ (rename T).toRingHom p) = Q.eval₂ (aeval (w ∘ T)).toRingHom (aeval w p) := by
  have h := Polynomial.hom_eval₂ Q (rename T).toRingHom (aeval w).toRingHom p
  rw [show (aeval w).toRingHom.comp (rename T).toRingHom = (aeval (w ∘ T)).toRingHom from
    RingHom.ext fun q => by simp [aeval_rename]] at h
  exact h

theorem tower_two_equals_double_exp (x : ℕ) : sub_fin_succ 2 x = 2 ^ 2 ^ x := rfl

theorem size_add_bound (g : ℕ) : function_growth_bounds g g ≤ sub_fin_succ 2 (10 ^ 6 * (g + 1)) := by
  have h0 : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  have h2 : g + 1 + 10 ^ 5 * (g + 1) ≤ 10 ^ 6 * (g + 1) := by
    have h3 : g + 1 + 10 ^ 5 * (g + 1) = (10 ^ 5 + 1) * (g + 1) := by ring
    rw [h3]
    exact Nat.mul_le_mul_right _ (by norm_num)
  rw [tower_two_equals_double_exp, function_growth_bounds]
  generalize 10 ^ 5 * (g + 1) = N at h2 ⊢
  generalize 10 ^ 6 * (g + 1) = M at h2 ⊢
  have h4 : (g + 1) * 2 ^ N ≤ 2 ^ M :=
    calc (g + 1) * 2 ^ N ≤ 2 ^ (g + 1) * 2 ^ N := Nat.mul_le_mul_right _ h0.le
      _ = 2 ^ (g + 1 + N) := (pow_add _ _ _).symm
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) h2
  calc (g + 2) ^ 2 ^ N ≤ (2 ^ (g + 1)) ^ 2 ^ N := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ ((g + 1) * 2 ^ N) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ 2 ^ M := Nat.pow_le_pow_right (by norm_num) h4

end eval_rename_tower_bounds

open eval_rename_tower_bounds in
theorem main_theorem_transcendence_height_bound_framework (hS : bounded_height_framework.height_bound_valuation_framework.approximation_condition_weighted_triple_approximation) (hG : transcendence_degree_height_bounds.transcendence_basis_bound) : eval_rename_tower_bounds := by
  intro g K F _ _ _ n s x T p y hs hgen hind hx hp hpx hspec hpy
  classical
  have hT : Function.Injective T := hind.injective.of_comp
  have hn : n ≤ s := by simpa using Fintype.card_le_of_injective T hT
  have hbasis : IsTranscendenceBasis ℚ (x ∘ T) := (hS K n (x ∘ T)).1 g ⟨hind, hn.trans hs, s, hs, x, hx, hgen⟩
  have h_norm_bound_3 := hG g K n (x ∘ T) hbasis (hn.trans hs)
  obtain ⟨-, -, -, hC, -⟩ := bounded_poly_closure_properties_holds (Fin s) (Fin s) g g p p
  have house_one_le_one_house_function_and_theta_polynomials : main_estimates_and_descent g (1 : MvPolynomial (Fin s) ℤ) := by
    simpa using hC 1 (by simpa using Nat.one_le_two_pow)
  have hq : bounded_rational_expression g x (aeval x p) := ⟨p, 1, hp, house_one_le_one_house_function_and_theta_polynomials, by simp, by simp⟩
  have hcard : Fintype.card (Fin s) ≤ (g + 2) ^ 2 := by
    rw [Fintype.card_fin]
    exact (hs.trans (Nat.le_add_right g 2)).trans (Nat.le_self_pow two_ne_zero _)
  obtain ⟨H, h_alg_indep_apply, h_second_component_11, h_nonneg_7⟩ := h_norm_bound_3.quot g (Fin s) x (aeval x p) hcard hx hq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_alg_independent_2, -⟩ :=
    bounded_poly_closure_properties_holds (Fin n) (Fin n) (function_growth_bounds g g) (function_growth_bounds g g) 0 0
  have height_pos_x : optionEquivLeft ℤ (Fin n) H ≠ 0 := fun h =>
    h_alg_indep_apply ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  have corollary_Q : main_estimates_and_descent (function_growth_bounds g g) (optionEquivLeft ℤ (Fin n) H).trailingCoeff := (h_alg_independent_2 H h_second_component_11).2 _
  have hc0 : (optionEquivLeft ℤ (Fin n) H).trailingCoeff ≠ 0 := mt Polynomial.trailingCoeff_eq_zero.mp height_pos_x
  obtain ⟨Q, hQ⟩ : Polynomial.X ^ (optionEquivLeft ℤ (Fin n) H).natTrailingDegree ∣ optionEquivLeft ℤ (Fin n) H :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have h_log_height_nonneg_2 : Q.coeff 0 = (optionEquivLeft ℤ (Fin n) H).trailingCoeff := by
    have h := Polynomial.coeff_X_pow_mul Q (optionEquivLeft ℤ (Fin n) H).natTrailingDegree 0
    rw [zero_add, ← hQ] at h
    exact h.symm
  have hQx : Q.eval₂ (aeval (x ∘ T)).toRingHom (aeval x p) = 0 := by
    have h := (option_eval2_eq_aeval (x ∘ T) (aeval x p) H).trans h_nonneg_7
    rw [hQ, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hpx)
  have pair_weight_measure_pos := hspec _ ((rename_eval2_aeval_commute T p Q x).trans hQx)
  rw [rename_eval2_aeval_commute, hpy, Polynomial.eval₂_at_zero] at pair_weight_measure_pos
  obtain ⟨hmono, -⟩ := bounded_poly_closure_properties_holds (Fin n) (Fin n) (function_growth_bounds g g) (sub_fin_succ 2 (10 ^ 6 * (g + 1)))
    (optionEquivLeft ℤ (Fin n) H).trailingCoeff 0
  refine ⟨_, hc0, hmono (size_add_bound g) corollary_Q, ?_⟩
  rw [← h_log_height_nonneg_2]
  exact pair_weight_measure_pos

end bounded_height_framework.transcendence_height_bound_framework
