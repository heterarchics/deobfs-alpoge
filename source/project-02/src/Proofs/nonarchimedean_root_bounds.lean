import Proofs.trinomial_root_bounds
import Proofs.nonarchimedean_valuation_bounds_3

noncomputable section

open NumberField Module Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.adelic_transcendence_setup
open adelic_structure

namespace nonarchimedean_root_bounds_2

variable {K : Type} [Field K]

theorem coeff_one_of_linear_binomial (b c : K) (m : ℕ) :
    ((C b + C c * X) ^ (m + 1)).coeff 1 = (m + 1) * c * b ^ m := by
  have h := coeff_derivative ((C b + C c * X) ^ (m + 1)) 0
  rw [coeff_zero_eq_eval_zero, derivative_pow_succ] at h
  simp at h
  linear_combination -h

theorem coeff_two_of_linear_binomial (b c : K) (m : ℕ) :
    2 * ((C b + C c * X) ^ (m + 2)).coeff 2 = (m + 2) * (m + 1) * c ^ 2 * b ^ m := by
  have h := coeff_derivative ((C b + C c * X) ^ (m + 1 + 1)) 1
  have e : derivative ((C b + C c * X) ^ (m + 1 + 1)) = C ((m + 2) * c) * (C b + C c * X) ^ (m + 1) := by
    rw [derivative_pow_succ]
    simp only [derivative_C, derivative_C_mul_X, zero_add, Nat.cast_add, Nat.cast_one, map_add,
      map_mul, map_natCast, map_one, map_ofNat]
    ring
  rw [e, coeff_C_mul, coeff_one_of_linear_binomial] at h
  push_cast at h
  linear_combination -h

theorem shifted_polynomial_coefficient_identity (k : ℕ) (a u x : K) (hx : x ^ (k + 3) + (a + u * x) ^ (k + 2) = 0) (g : K[X])
    (hg : g = (X ^ (k + 3) + (C a + C u * X) ^ (k + 2)).comp (X + C x)) :
    (k + 2) * (k + 3) * a ^ 2 * x ^ (k + 2) =
      2 * x * (a + u * x) ^ 2 * g.coeff 2 - 2 * (k + 2) * (u * x) * (a + u * x) * g.coeff 1 := by
  have e : g = (C x + C 1 * X) ^ (k + 1 + 2) + (C (a + u * x) + C u * X) ^ (k + 2) := by
    rw [hg]
    simp only [add_comp, pow_comp, X_comp, C_comp, mul_comp, map_add, map_mul, map_one]
    ring
  have h₁ : g.coeff 1 = (k + 3) * x ^ (k + 2) + (k + 2) * u * (a + u * x) ^ (k + 1) := by
    rw [e, coeff_add, coeff_one_of_linear_binomial x 1 (k + 2), coeff_one_of_linear_binomial _ u (k + 1)]
    push_cast
    ring
  have h₂ : 2 * g.coeff 2 = (k + 3) * (k + 2) * x ^ (k + 1) + (k + 2) * (k + 1) * u ^ 2 * (a + u * x) ^ k := by
    rw [e, coeff_add, mul_add, coeff_two_of_linear_binomial, coeff_two_of_linear_binomial]
    push_cast
    ring
  linear_combination -(x * (a + u * x) ^ 2) * h₂ + 2 * (k + 2) * (u * x) * (a + u * x) * h₁ +
    (k + 2) * (k + 3) * u ^ 2 * x * hx

variable {w : AbsoluteValue K ℝ}

theorem nonarchimedean_root_bound_nonarchimedean_root_bounds_3 (hw : IsNonarchimedean w) {n : ℕ} {a u x : K} (ha : w a ≤ 1) (hu : w u ≤ 1)
    (hx : x ^ (n + 1) + (a + u * x) ^ n = 0) : w x ≤ 1 := by
  by_contra! h
  have h₁ : w (a + u * x) ≤ w x := (hw _ _).trans (max_le (ha.trans h.le)
    (by rw [map_mul]; exact mul_le_of_le_one_left (w.nonneg _) hu))
  have h₂ : w x ^ (n + 1) ≤ w x ^ n := by
    rw [← map_pow, eq_neg_of_add_eq_zero_left hx, AbsoluteValue.map_neg, map_pow]
    exact pow_le_pow_left₀ (w.nonneg _) h₁ n
  exact absurd h₂ (not_le.mpr (pow_lt_pow_right₀ h n.lt_succ_self))

theorem nonarchimedean_product_root_bound (hw : IsNonarchimedean w) (k : ℕ) {a u : K} (ha : w a ≤ 1) (hu : w u ≤ 1) {α : Fin (k + 3) → K}
    (hf : X ^ (k + 3) + (C a + C u * X) ^ (k + 2) = ∏ i, (X - C (α i))) :
    w ((k + 2) * (k + 3) * a ^ 2 * (a ^ (k + 2)) ^ (k + 2)) ≤ max_pairwise_difference w α := by
  have bounded_integral_power_and_root : ∀ i, α i ^ (k + 3) + (a + u * α i) ^ (k + 2) = 0 := fun i => by
    have h := congrArg (eval (α i)) hf
    rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp)] at h
    simpa using h
  have house_one_le_one_house_function_and_theta_polynomials : ∀ i, w (α i) ≤ 1 := fun i => nonarchimedean_root_bound_nonarchimedean_root_bounds_3 hw ha hu (bounded_integral_power_and_root i)
  have hT : ∀ i, w (α i - α 0) ≤ min (max_pairwise_difference w α) 1 := fun i => le_min
    (le_ciSup (f := fun p : Fin (k + 3) × Fin (k + 3) => w (α p.1 - α p.2)) (Finite.bddAbove_range _) (i, 0))
    ((nonarchimedean_triangle_inequality_discriminant_height_main hw _ _).trans (max_le (house_one_le_one_house_function_and_theta_polynomials i) (house_one_le_one_house_function_and_theta_polynomials 0)))
  have hg : ∏ i, (X - C (α i - α 0)) = (X ^ (k + 3) + (C a + C u * X) ^ (k + 2)).comp (X + C (α 0)) := by
    rw [hf, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [sub_comp, X_comp, C_comp, map_sub]
    ring
  have hc : ∀ j < k + 3, w ((∏ i, (X - C (α i - α 0))).coeff j) ≤ max_pairwise_difference w α := fun j hj =>
    ((nonarchimedean_product_coefficient_bounds hw _ (min_le_right _ _) hT Finset.univ j).2 (by simpa using hj)).trans
      (min_le_left _ _)
  have logHeight_nat_bound : ∀ m : ℕ, w m ≤ 1 := fun m => by exact_mod_cast nonarchimedean_integers_bounded hw m
  have hmul : ∀ {b c : K}, w b ≤ 1 → w c ≤ 1 → w (b * c) ≤ 1 := fun hb hc => by
    rw [map_mul]; exact (mul_le_of_le_one_left (w.nonneg _) hb).trans hc
  have h_tendsto_sum : w (u * α 0) ≤ 1 := hmul hu (house_one_le_one_house_function_and_theta_polynomials 0)
  have hy : w (a + u * α 0) ≤ 1 := (hw _ _).trans (max_le ha h_tendsto_sum)
  have ideal_restriction_norm_bound : w (a ^ (k + 2)) ≤ w (α 0) := by
    have h := congrArg (fun p => w (eval 0 p)) hf
    simp only [eval_add, eval_pow, eval_X, eval_C, eval_mul, mul_zero, add_zero, eval_prod, eval_sub, zero_sub,
      map_prod, AbsoluteValue.map_neg, zero_pow (Nat.succ_ne_zero (k + 2)), zero_add] at h
    rw [h, Fin.prod_univ_succ]
    exact mul_le_of_le_one_right (w.nonneg _) (Finset.prod_le_one₀ (fun _ _ => w.nonneg _) fun _ _ => house_one_le_one_house_function_and_theta_polynomials _)
  have log_bound_2 : w ((k + 2) * (k + 3) * a ^ 2 * α 0 ^ (k + 2)) ≤ max_pairwise_difference w α := by
    rw [shifted_polynomial_coefficient_identity k a u (α 0) (bounded_integral_power_and_root 0) _ hg]
    refine (nonarchimedean_triangle_inequality_discriminant_height_main hw _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · refine (mul_le_of_le_one_left (w.nonneg _) ?_).trans (hc 2 (by omega))
      rw [sq]
      exact hmul (hmul (by exact_mod_cast logHeight_nat_bound 2) (house_one_le_one_house_function_and_theta_polynomials 0)) (hmul hy hy)
    · refine (mul_le_of_le_one_left (w.nonneg _) ?_).trans (hc 1 (by omega))
      exact hmul (hmul (by exact_mod_cast logHeight_nat_bound (2 * (k + 2))) h_tendsto_sum) hy
  refine le_trans ?_ log_bound_2
  rw [map_mul _ _ (_ ^ _), map_mul _ _ (α 0 ^ _), map_pow, map_pow _ (α 0)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (w.nonneg _) ideal_restriction_norm_bound _) (w.nonneg _)

end nonarchimedean_root_bounds_2

theorem main_theorem_instance_schannuel_implication_chain : implication_schanuel_to_finite_place_bound := by
  intro _ _ n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  refine ⟨(k + 2) * (k + 3) * ((k + 2) ^ (k + 2)) ^ 2 * (((k + 2) ^ (k + 2)) ^ (k + 2)) ^ (k + 2), by positivity,
    fun E _ _ u α w hu hf => ?_⟩
  have hw : IsNonarchimedean w.1 := fun x y => FinitePlace.add_le w x y
  have ha : w.1 (((k + 2 : ℕ) : E) ^ (k + 2)) ≤ 1 := by
    exact_mod_cast nonarchimedean_integers_bounded hw (((k + 2) ^ (k + 2) : ℕ) : ℤ)
  have h := nonarchimedean_root_bounds_2.nonarchimedean_product_root_bound hw k ha hu hf
  push_cast at h ⊢
  exact h

end bounded_height_framework.height_bound_conjectures_2.adelic_transcendence_setup
