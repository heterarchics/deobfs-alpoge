import Proofs.integer_approximation_bounds

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
open NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure.basis_decomposition_exists

variable {F : Type} [Field F] [NumberField F]

private theorem discr_nonneg : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem height_one_eq_zero_main_estimates_and_descent : log_house (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [log_house, h]

private theorem height_zero_eq_zero_main_estimates_and_descent : log_house (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [log_house, h]

private theorem house_le_exp_weight (x : 𝓞 F) : house (x : F) ≤ Real.exp (log_house x) := by
  rw [log_house, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem weight_le_log_house_bound {a : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (a : F) ≤ B) :
    log_house a ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB h)

private theorem embedding_into_finite_subsets {ι : Type} [Fintype ι] {r : ℕ} (h : Fintype.card ι + 1 ≤ 2 ^ r) :
    ∃ e : Option ι ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option ι ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩

private theorem clog_two_pow_bound (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (2 * d + 1) ≤ 8 * d := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := 2 * d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (2 * d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (2 * d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < 2 * d + 1 at h
  omega

theorem main_result_implies_four_condition_conjunction : conjunction_of_four_conditions := by
  intro hR h_finite_dim h_finite_int_field reduced F _ _ n hn
  classical
  have hd : 1 ≤ finrank ℚ F := finrank_pos
  obtain ⟨δ, h_dist_bound_4, h_delta_nonneg, h_delta_witness⟩ := exists_small_house_different_ideal_element (F := F)
  set Δ : 𝓞 F := δ ^ n ^ 3 with delta_def
  have h_ne_zero_right : Δ ≠ 0 := pow_ne_zero _ h_delta_nonneg
  have h_discriminant_3 : ∀ t : 𝓞 F, approximation_by_surjective_eval n (Δ * t) := fun t => h_finite_dim F n δ t h_dist_bound_4
  obtain ⟨k, β, factorial_divisibility_preservation, term_nduwfk, quot_bound, h_beta_bound_2⟩ := lattice_basis_height_bound hR reduced n h_ne_zero_right h_discriminant_3
  set d := finrank ℚ F with iterated_deriv_eq
  set l := normalized_log_discriminant_algebraic_number_theory_minkowski F with hl
  have h_last_bound : 0 ≤ l := discr_nonneg
  set K : ℝ := (d : ℝ) ^ (Nat.clog 2 d + 3) with h_k_def_2
  set H : ℝ := max 1 (house (Δ : F)) with hH
  set G : ℝ := 32 * K * Real.exp l * H with hG
  have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK : 1 ≤ K := one_le_pow₀ moller_column_decomposition
  have one_le_h : 1 ≤ H := le_max_left _ _
  have hE : 1 ≤ Real.exp l := Real.one_le_exp h_last_bound
  have one_le_k_exp_h : 1 ≤ K * Real.exp l * H :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hE) one_le_h
  have wronskian_valuation_bounds : 1 ≤ G := by
    have : G = 32 * (K * Real.exp l * H) := by rw [hG]; ring
    linarith
  have hframe : 16 * d * approximation_constant F * house (Δ : F) ≤ G := by
    have h3 : (d : ℝ) ^ 3 ≤ K := pow_le_pow_right₀ moller_column_decomposition (by omega)
    calc 16 * (d : ℝ) * approximation_constant F * house (Δ : F) = 32 * (d : ℝ) ^ 3 * Real.exp l * house (Δ : F) := by
          rw [approximation_constant]
          ring
      _ ≤ 32 * K * Real.exp l * H :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) (le_max_right _ _)
            (house_nonneg _) (by positivity)
  obtain ⟨monomial_power_basis, hbf, h_monomial_power_basis⟩ := h_finite_int_field F Δ G h_ne_zero_right hframe
  have derivation_vanishing_3 : ∀ i, approximation_by_surjective_eval n (monomial_power_basis i) := fun i => by
    obtain ⟨t, ht⟩ := h_monomial_power_basis i
    rw [ht]
    exact h_discriminant_3 t
  set x := Real.log (2 * G) with hx
  have hx0 : 0 ≤ x := Real.log_nonneg (by linarith)
  set r := Nat.clog 2 (2 * d + 1) with hr
  obtain ⟨e, he⟩ := embedding_into_finite_subsets (ι := Fin d ⊕ Fin k) (r := r) (by
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (2 * d + 1)
    have h2 : k ≤ d := factorial_divisibility_preservation
    simp only [Fintype.card_sum, Fintype.card_fin]
    show d + k + 1 ≤ 2 ^ Nat.clog 2 (2 * d + 1)
    omega)
  set m : Option (Fin d ⊕ Fin k) → 𝓞 F := fun o => o.elim 1 (Sum.elim monomial_power_basis β) with hm
  have h_vanishing_condition : approximation_by_surjective_eval n (1 : 𝓞 F) := by simpa using (hR (𝓞 F) n).1 1
  have h_spec_flat : approximation_by_surjective_eval n (0 : 𝓞 F) := by simpa using (hR (𝓞 F) n).1 0
  have h_vanishing_cond : ∀ o, approximation_by_surjective_eval n (m o) := by
    rintro (_ | i | j)
    · exact h_vanishing_condition
    · exact derivation_vanishing_3 i
    · exact term_nduwfk j
  have h_log_house_bound_7 : ∀ o, log_house (m o) ≤ x := by
    rintro (_ | i | j)
    · exact height_one_eq_zero_main_estimates_and_descent.trans_le hx0
    · exact weight_le_log_house_bound (by linarith) (hbf.1 i)
    · refine weight_le_log_house_bound (by linarith) ((quot_bound j).trans ?_)
      have h_log_le_sub_one_2 : (k : ℝ) ^ (Nat.clog 2 k + 2) ≤ K :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast factorial_divisibility_preservation) _).trans
          (pow_le_pow_right₀ moller_column_decomposition (by have := Nat.clog_mono_right 2 factorial_divisibility_preservation; omega))
      have h1 : (k : ℝ) ^ (Nat.clog 2 k + 2) * (house (Δ : F) * Real.exp l) ≤ K * (H * Real.exp l) :=
        mul_le_mul h_log_le_sub_one_2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
          (mul_nonneg (house_nonneg _) (Real.exp_pos _).le) (by linarith)
      have h2 : 0 ≤ K * (H * Real.exp l) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (Real.exp_pos _).le)
      have h3 : 2 * G = 64 * (K * (H * Real.exp l)) := by rw [hG]; ring
      linarith
  have h_log_bound_8 : Real.log H ≤ (n : ℝ) ^ 3 * (3 * Real.log 2 + 2 * Real.log d + 2 * l) := by
    set B : ℝ := 8 * (d : ℝ) ^ 2 * Real.exp (2 * l) with hB
    have hB1 : 1 ≤ B := by
      have : 1 ≤ (d : ℝ) ^ 2 * Real.exp (2 * l) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ moller_column_decomposition) (Real.one_le_exp (by linarith))
      linarith
    have h_coefficient_3 : house (δ : F) ≤ B := h_delta_witness.trans (by
      have : 0 ≤ (d : ℝ) ^ 2 * Real.exp (2 * l) := by positivity
      linarith)
    have h_house_bound_4 : house (Δ : F) ≤ B ^ (n ^ 3) := by
      have hc : ((Δ : 𝓞 F) : F) = (δ : F) ^ (n ^ 3) := by rw [delta_def]; push_cast; rfl
      rw [hc]
      exact (NumberField.house_pow_le _ _).trans (pow_le_pow_left₀ (house_nonneg _) h_coefficient_3 _)
    have sum_nonneg_3 : H ≤ B ^ (n ^ 3) := max_le (one_le_pow₀ hB1) h_house_bound_4
    calc Real.log H ≤ Real.log (B ^ (n ^ 3)) := Real.log_le_log (by linarith) sum_nonneg_3
      _ = (n : ℝ) ^ 3 * (3 * Real.log 2 + 2 * Real.log d + 2 * l) := by
        rw [Real.log_pow, hB, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp,
          show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        push_cast
        ring
  refine ⟨⟨r, clog_two_pow_bound d hd, Function.extend e m 0, x, ?_, fun I => ?_, ⟨fun I => ?_, ?_⟩, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact h_vanishing_cond o
    · rw [Function.extend_apply' _ _ _ h]
      exact h_spec_flat
  · by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact h_log_house_bound_7 o
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, height_zero_eq_zero_main_estimates_and_descent]
      exact hx0
  · have := size_le_iff (d := d) hd hn h_last_bound one_le_h h_log_bound_8
    simpa [m3_bound_coefficient] using this
  · intro y z hy hyz hxz
    have hpos : 0 ≤ Real.exp (z + constant_log_degree_bound F - x) := (Real.exp_pos _).le
    by_cases hy0 : y = 0
    · subst hy0
      refine ⟨0, by simp, fun _ => rfl, fun I => by simpa using hpos⟩
    obtain ⟨a, ha, lin_diff_eq⟩ := integer_coefficient_approximation_bound wronskian_valuation_bounds hbf (y : F)
    set rem : 𝓞 F := y - ∑ i, (a i : 𝓞 F) * monomial_power_basis i with remainder_def
    have h_rem_expansion : ((rem : 𝓞 F) : F) = (y : F) - ∑ i, (a i : F) * (monomial_power_basis i : F) := by
      rw [remainder_def]
      push_cast
      rfl
    have derivation_vanishing_exists : approximation_by_surjective_eval n rem := by
      have hyL : y ∈ level_m_submodule hR n := hy
      have hs : ∑ i, (a i : 𝓞 F) * monomial_power_basis i ∈ level_m_submodule hR n :=
        Submodule.sum_mem _ fun i _ => by
          rw [← zsmul_eq_mul]
          exact Submodule.smul_mem _ _ (show monomial_power_basis i ∈ level_m_submodule hR n from derivation_vanishing_3 i)
      exact (level_m_submodule hR n).sub_mem hyL hs
    have house_bound : house ((rem : 𝓞 F) : F) ≤ 2 * d * G := h_rem_expansion ▸ lin_diff_eq
    obtain ⟨c', hc', c_norm_bound⟩ := h_beta_bound_2 rem derivation_vanishing_exists
    set cc : Option (Fin d ⊕ Fin k) → ℤ := fun o => o.elim 0 (Sum.elim a c') with hcc
    refine ⟨Function.extend e cc 0, ?_, fun h => absurd h hy0, fun I => ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option, Fintype.sum_sum_type]
      · simp only [e.injective.extend_apply]
        change y = ((0 : ℤ) : 𝓞 F) * 1 + (∑ i, (a i : 𝓞 F) * monomial_power_basis i + ∑ j, (c' j : 𝓞 F) * β j)
        rw [← hc', remainder_def]
        ring
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        rcases o with _ | i | j
        · simpa [hcc] using hpos
        · show |(a i : ℝ)| ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G))
          exact (ha i).trans (exp_lower_bound_with_log_dim hd wronskian_valuation_bounds hxz
            ((house_le_exp_weight y).trans (Real.exp_le_exp.2 hyz)))
        · show |(c' j : ℝ)| ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G))
          exact (c_norm_bound j).trans (mixed_exponential_inequality hd factorial_divisibility_preservation wronskian_valuation_bounds hxz (house_nonneg _) house_bound)
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
