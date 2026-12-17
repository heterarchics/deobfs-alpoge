module
public import Proofs.finsupp_weight_norm

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.divisibility_determinant_bounds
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

lemma denom_zero_is (p : Prop) : dyadic_rational 0 (of_submodule p) := by
  by_cases hp : p
  · exact ⟨1, by simp [positive_eq_one hp]⟩
  · exact ⟨0, by simp [negative_eq_zero hp]⟩

lemma sum_divisibility_determinant_bounds {s : Finset ι} {f : ι → ℚ} (h : ∀ j ∈ s, dyadic_rational k (f j)) : dyadic_rational k (∑ j ∈ s, f j) :=
  sum_induction f (dyadic_rational k) (fun _ _ => divisibility_additive) zero_divisibility h

lemma prod_divisibility_determinant_bounds (s : Finset ι) {k : ι → ℤ} {f : ι → ℚ} (h : ∀ j, dyadic_rational (k j) (f j)) :
    dyadic_rational (∑ j ∈ s, k j) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j s hj ih => rw [prod_insert hj, sum_insert hj]; exact divisibility_mul_divisibility_determinant_bounds (h j) ih
end

private lemma evaluation_map_sends_one_to_one : ev 1 = 1 := by exact_mod_cast evaluation_int_cast 1

private lemma map_zero_index_is_bot : ev 0 = 0 := by exact_mod_cast evaluation_int_cast 0

lemma ev_of (p : Prop) : ev (of_submodule p) = of_submodule p := by
  by_cases hp : p
  · rw [positive_eq_one hp, positive_eq_one hp, evaluation_map_sends_one_to_one]
  · rw [negative_eq_zero hp, negative_eq_zero hp, map_zero_index_is_bot]

lemma ev_prod_divisibility_determinant_bounds {ι : Type} (s : Finset ι) (f : ι → valuation_and_derivative_properties) : ev (∏ j ∈ s, f j) = ∏ j ∈ s, ev (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [evaluation_map_sends_one_to_one]
  | insert j s hj ih => rw [prod_insert hj, prod_insert hj, evaluation_mul_circuit_complexity_encoding, ih]

variable {U : Type} [Fintype U] {σ : ℕ}

lemma option_sum_decomposition_divisibility_determinant_bounds {K : Type} [AddCommMonoid K] (f : optional_bool → K) :
    ∑ t, f t = f none + (f (some true) + f (some false)) := by
  rw [Fintype.sum_option, Fintype.sum_bool]

lemma sum_over_states_expansion (w : (U → Bool) → ℚ) (g : U → optional_bool → ℚ) :
    ∑ st : U → optional_bool, w (fun u => decide (st u = some false)) * ∏ u, g u (st u) =
      ∑ S : U → Bool, w S * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) := by
  have key : ∀ S : U → Bool, ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) =
      ∑ st : U → optional_bool, of_submodule (S = fun u => decide (st u = some false)) * ∏ u, g u (st u) := by
    intro S
    have hf : ∀ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) =
        ∑ t, of_submodule (S u = decide (t = some false)) * g u t := by
      intro u
      rw [option_sum_decomposition_divisibility_determinant_bounds, option_sum_decomposition_divisibility_determinant_bounds (fun t => of_submodule (S u = decide (t = some false)) * g u t)]
      cases S u <;> simp; ring
    simp_rw [hf]
    rw [← sum_prod_distrib_finite]
    refine sum_congr rfl fun st _ => ?_
    rw [prod_mul_distrib, indicator_prod_eq_forall]
    congr 1
    exact prop_to_field_indicator_iff funext_iff.symm
  symm
  simp_rw [key, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp_rw [mul_left_comm (w _)]
  exact indicator_delta_right _ (fun S => w S * ∏ u, g u (st u))

lemma bounded_state_sum_inequality {e : ℕ} (g : U → optional_bool → ℚ) (hI : ∀ u, |∑ t, g u t| ≤ 1)
    (hE : ∀ u, |g u (some false)| ≤ 1 / 2 ^ e) :
    |∑ st : U → optional_bool, of_submodule (σ < #{u | st u = some false}) * ∏ u, g u (st u)| ≤ 2 ^ (2 * card U) / 2 ^ (e * σ) := by
  have hw := sum_over_states_expansion (fun S : U → Bool => (of_submodule (σ < #{u | S u = true}) : ℚ)) g
  simp only [decide_eq_true_eq] at hw
  rw [hw]
  set ε : ℚ := 1 / 2 ^ e with hε
  have hε0 : 0 ≤ ε := by positivity
  have epsilon_minus_one_mem : ε ≤ 1 := by rw [hε]; exact div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  have hfac : ∀ (S : U → Bool) u,
      |cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| ≤ 2 * cond (S u) ε 1 := by
    intro S u
    cases S u
    · simp only [cond_false, mul_one]
      linarith [abs_sub (∑ t, g u t) (g u (some false)), hI u, hE u]
    · simp only [cond_true]
      linarith [hE u]
  have log_height_bound : ∀ S : U → Bool,
      |(of_submodule (σ < #{u | S u = true}) : ℚ) * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))|
        ≤ 2 ^ card U * ε ^ σ := by
    intro S
    by_cases h : σ < #{u | S u = true}
    · rw [positive_eq_one h, one_mul, abs_prod]
      calc ∏ u, |cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))|
          ≤ ∏ u, 2 * cond (S u) ε 1 := by gcongr with u; exact hfac S u
        _ = 2 ^ card U * ε ^ #{u | S u = true} := by
          rw [prod_mul_distrib, prod_const, card_univ]
          congr 1
          simp [cond_eq_ite, prod_ite, prod_const]
        _ ≤ 2 ^ card U * ε ^ σ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0 epsilon_minus_one_mem h.le) (by positivity)
    · rw [negative_eq_zero h, zero_mul, abs_zero]
      positivity
  calc _ ≤ ∑ S : U → Bool,
        |(of_submodule (σ < #{u | S u = true}) : ℚ) * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S : U → Bool, 2 ^ card U * ε ^ σ := sum_le_sum fun S _ => log_height_bound S
    _ = 2 ^ (2 * card U) / 2 ^ (e * σ) := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, hε,
        show 2 * card U = card U + card U by ring, pow_add, pow_mul]
      push_cast
      ring

lemma product_lower_bound_via_valuations {b ζ : ℕ} (g : U → optional_bool → ℚ) (hI : ∀ u, dyadic_rational 0 (∑ t, g u t))
    (hE : ∀ u, dyadic_rational (-b) (g u (some false))) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ u, dyadic_rational ζ (g u (some true))) (st : U → optional_bool)
    (hσ : σ < #{u | st u = some true}) : dyadic_rational (ζ * σ - b * card U) (∏ u, g u (st u)) := by
  have hk : ∀ u, dyadic_rational ((if st u = some true then (ζ : ℤ) else 0) - b) (g u (st u)) := by
    intro u
    have hZ' : dyadic_rational (-b) (g u (some true)) := divisibility_downward_closed (one_point_weighted_sum_probabilistic_independence_bounds u) (by omega)
    have hI' : dyadic_rational (-b) (∑ t, g u t) := divisibility_downward_closed (hI u) (by omega)
    match h : st u with
    | none =>
      rw [if_neg (by simp), zero_sub]
      have hn : g u none = ∑ t, g u t - (g u (some true) + g u (some false)) := by
        rw [option_sum_decomposition_divisibility_determinant_bounds]; ring
      rw [hn]
      exact divisibility_sub_divisibility_determinant_bounds hI' (divisibility_additive hZ' (hE u))
    | some false =>
      rw [if_neg (by simp), zero_sub]
      exact hE u
    | some true =>
      rw [if_pos rfl]
      exact divisibility_downward_closed (one_point_weighted_sum_probabilistic_independence_bounds u) (by omega)
  refine divisibility_downward_closed (prod_divisibility_determinant_bounds univ hk) ?_
  rw [sum_sub_distrib, sum_const, card_univ, ← sum_filter, sum_const]
  have : (σ : ℤ) ≤ #{u | st u = some true} := by exact_mod_cast hσ.le
  simp only [nsmul_eq_mul]
  nlinarith

lemma boolean_count_partition (n : Bool → ℕ) :
    (1 : ℚ) = of_submodule (∀ b, n b ≤ σ) + of_submodule (σ < n false) + of_submodule (n false ≤ σ ∧ σ < n true) := by
  rw [Bool.forall_bool]
  unfold of_submodule
  split_ifs <;> first | (exfalso; omega) | norm_num

end
end entropy_decomposition_determinant.circuit_complexity_encoding.divisibility_determinant_bounds
