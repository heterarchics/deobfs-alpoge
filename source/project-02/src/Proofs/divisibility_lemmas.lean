module

public import Proofs.coefficient_abs_sum_bounds

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.divisibility_determinant_bounds
open Finset sorting_network_permutation_bounds Classical
open Fintype (card)
noncomputable section

section
variable {k k' : ℤ} {a b : ℚ} {ι : Type}

lemma divisibility_downward_closed (h : dyadic_rational k a) (hk : k' ≤ k) : dyadic_rational k' a := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨n, rfl⟩ := Int.le.dest hk
  exact ⟨2 ^ n * z, by rw [zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring⟩

lemma zero_divisibility : dyadic_rational k 0 := ⟨0, by simp⟩

lemma divisibility_additive (h : dyadic_rational k a) (h' : dyadic_rational k b) : dyadic_rational k (a + b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z + z', by push_cast; ring⟩

lemma divisibility_sub_divisibility_determinant_bounds (h : dyadic_rational k a) (h' : dyadic_rational k b) : dyadic_rational k (a - b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z - z', by push_cast; ring⟩

lemma divisibility_mul_divisibility_determinant_bounds (h : dyadic_rational k a) (h' : dyadic_rational k' b) : dyadic_rational (k + k') (a * b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z * z', by rw [zpow_add₀ two_ne_zero]; push_cast; ring⟩

lemma divisibility_zero_indicator (p : Prop) : dyadic_rational 0 (is_unit_of_is_unit_submodule p) := by
  by_cases hp : p
  exacts [⟨1, by simp [hp]⟩, ⟨0, by simp [hp]⟩]

lemma divisibility_finset_sum_divisibility_determinant_bounds {s : Finset ι} {f : ι → ℚ} (h : ∀ j ∈ s, dyadic_rational k (f j)) : dyadic_rational k (∑ j ∈ s, f j) :=
  sum_induction _ _ (fun _ _ => divisibility_additive) zero_divisibility h

lemma divisibility_finset_prod_divisibility_determinant_bounds (s : Finset ι) {k : ι → ℤ} {f : ι → ℚ} (h : ∀ j, dyadic_rational (k j) (f j)) :
    dyadic_rational (∑ j ∈ s, k j) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j s hj ih => rw [sum_insert hj, prod_insert hj]; exact divisibility_mul_divisibility_determinant_bounds (h j) ih
end

lemma ev_indicator_eq (p : Prop) : ev (is_unit_of_is_unit_submodule p) = is_unit_of_is_unit_submodule p := by
  by_cases hp : p
  · simpa [hp] using ev_int_cast 1
  · simpa [hp] using ev_int_cast 0

lemma ev_finset_prod {ι : Type} (s : Finset ι) (f : ι → nnreal_weighted_index) : ev (∏ j ∈ s, f j) = ∏ j ∈ s, ev (f j) := by
  induction s using Finset.induction_on with
  | empty => simpa using ev_int_cast 1
  | insert j s hj ih => rw [prod_insert hj, prod_insert hj, val_X_multiplicative, ih]

variable {U : Type} [Fintype U] {σ : ℕ}

lemma option_sum_decomposition_divisibility_determinant_bounds {K : Type} [AddCommMonoid K] (f : optional_bool → K) :
    ∑ t, f t = f none + (f (some true) + f (some false)) := by
  rw [Fintype.sum_option, Fintype.sum_bool]

lemma bool_option_sum_exchange (w : (U → Bool) → ℚ) (g : U → optional_bool → ℚ) :
    ∑ st : U → optional_bool, w (fun u => decide (st u = some false)) * ∏ u, g u (st u) =
      ∑ S : U → Bool, w S * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) := by
  have hfac : ∀ (u : U) (v : Bool), cond v (g u (some false)) (∑ t, g u t - g u (some false)) =
      ∑ t, is_unit_of_is_unit_submodule (v = decide (t = some false)) * g u t := fun u v => by
    rw [option_sum_decomposition_divisibility_determinant_bounds, option_sum_decomposition_divisibility_determinant_bounds]
    cases v
    · simp [← add_assoc]
    · simp
  simp only [hfac, ← sum_prod_distrib_finite, prod_mul_distrib, prod_ite_eq_ite_all, ← funext_iff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp only [mul_left_comm (w _), sum_ite_eq_right]

lemma indicator_sum_bound_divisibility_determinant_bounds {e : ℕ} (g : U → optional_bool → ℚ) (hI : ∀ u, |∑ t, g u t| ≤ 1)
    (hE : ∀ u, |g u (some false)| ≤ 1 / 2 ^ e) :
    |∑ st : U → optional_bool, is_unit_of_is_unit_submodule (σ < #{u | st u = some false}) * ∏ u, g u (st u)| ≤ 2 ^ (2 * card U) / 2 ^ (e * σ) := by
  have he : (1 : ℚ) / 2 ^ e ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)
  have hS := bool_option_sum_exchange (fun S => is_unit_of_is_unit_submodule (σ < #{u | S u = true})) g
  simp only [decide_eq_true_eq] at hS
  have log_height_bound : ∀ S : U → Bool, |is_unit_of_is_unit_submodule (σ < #{u | S u = true}) *
      ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| ≤ 2 ^ card U * (1 / 2 ^ e) ^ σ := by
    intro S
    by_cases hσ : σ < #{u | S u = true}
    swap
    · rw [indicator_of_false hσ, zero_mul, abs_zero]; positivity
    rw [indicator_of_true hσ, one_mul, abs_prod]
    calc _ ≤ ∏ u, 2 * (if S u = true then (1 : ℚ) / 2 ^ e else 1) := by
          refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun u _ => ?_
          have h1 := hI u
          have h2 := hE u
          have h3 := abs_nonneg (g u (some false))
          cases S u
          · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
            linarith [abs_sub (∑ t, g u t) (g u (some false))]
          · simp only [Bool.cond_true, ite_true]
            linarith
      _ = 2 ^ card U * (1 / 2 ^ e) ^ #{u | S u = true} := by
          rw [prod_mul_distrib, prod_const, card_univ, ← prod_filter, prod_const]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) he hσ.le) (by positivity)
  rw [hS]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun S _ => log_height_bound S).trans_eq ?_)
  have hcard : card (U → Bool) = 2 ^ card U := by simp
  rw [card_univ, hcard, nsmul_eq_mul, two_mul, pow_add, pow_mul, one_div_pow]
  push_cast
  ring

lemma divisibility_product_lower_bound {b ζ : ℕ} (g : U → optional_bool → ℚ) (hI : ∀ u, dyadic_rational 0 (∑ t, g u t))
    (hE : ∀ u, dyadic_rational (-b) (g u (some false))) (morphism_evaluation_at_points : ∀ u, dyadic_rational ζ (g u (some true))) (st : U → optional_bool)
    (hσ : σ < #{u | st u = some true}) : dyadic_rational (ζ * σ - b * card U) (∏ u, g u (st u)) := by
  have hX : ∀ u, dyadic_rational (-b) (g u none) := fun u => by
    have := divisibility_sub_divisibility_determinant_bounds (divisibility_downward_closed (hI u) (by omega)) (divisibility_additive (divisibility_downward_closed (morphism_evaluation_at_points u) (by omega)) (hE u))
    rwa [option_sum_decomposition_divisibility_determinant_bounds, add_sub_cancel_right] at this
  have hfac : ∀ u, dyadic_rational ((if st u = some true then (ζ : ℤ) else 0) - b) (g u (st u)) := fun u => by
    rcases st u with _ | _ | _
    · simpa using hX u
    · simpa using hE u
    · exact divisibility_downward_closed (morphism_evaluation_at_points u) (by simp)
  refine divisibility_downward_closed (divisibility_finset_prod_divisibility_determinant_bounds univ hfac) ?_
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_comm _ (b : ℤ),
    mul_comm _ (ζ : ℤ)]
  gcongr

lemma bool_case_partition (n : Bool → ℕ) :
    (1 : ℚ) = is_unit_of_is_unit_submodule (∀ b, n b ≤ σ) + is_unit_of_is_unit_submodule (σ < n false) + is_unit_of_is_unit_submodule (n false ≤ σ ∧ σ < n true) := by
  rw [Bool.forall_bool]
  simp only [← not_le]
  by_cases h : n false ≤ σ <;> by_cases h' : n true ≤ σ <;> simp [h, h', -not_le]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.divisibility_determinant_bounds
