module
public import Proofs.dual_derivations_polynomial

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_derivations_frobenius
open MvPolynomial
open scoped NNReal

variable {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F]

theorem valuation_nat_bounded_by_one (s : ultrametric_data) (n : ℕ) : s.v n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (s.v.map_add _ _).trans (max_le ih (by simp))

theorem valuation_int_bounded_by_one (s : ultrametric_data) (n : ℤ) : s.v n ≤ 1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [Int.cast_natCast]; exact valuation_nat_bounded_by_one s k
  · rw [Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact valuation_nat_bounded_by_one s k

theorem valuation_eq_one_when_coprime (s : ultrametric_data) {n : ℕ} (h : ¬ s.p ∣ n) : s.v n = 1 := by
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd s.prime).2 h)
  have h1 : (u : dual_algebraic_closure_Q) * s.p + (w : dual_algebraic_closure_Q) * n = 1 := by exact_mod_cast congrArg (Int.cast (R := dual_algebraic_closure_Q)) huw
  refine le_antisymm (valuation_nat_bounded_by_one s n) (not_lt.1 fun hlt => ?_)
  have h_valuation_bound_13 : s.v ((u : dual_algebraic_closure_Q) * s.p + (w : dual_algebraic_closure_Q) * n) < 1 := by
    refine lt_of_le_of_lt (s.v.map_add _ _) (max_lt ?_ ?_) <;> rw [map_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_int_bounded_by_one s u)) s.lt
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_int_bounded_by_one s w)) hlt
  rw [h1, map_one] at h_valuation_bound_13
  exact lt_irrefl _ h_valuation_bound_13

theorem derivation_commutes_with_aeval {g : ℕ} (D : Derivation dual_algebraic_closure_Q F F) (T : Fin g → F) (j : Fin g)
    (hD : ∀ i, D (T i) = if i = j then 1 else 0) (P : MvPolynomial (Fin g) dual_algebraic_closure_Q) :
    D (aeval T P) = aeval T (pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, hD, Derivation.leibniz, pderiv_X]
    by_cases h : i = j
    · subst h; simp [Pi.single_apply, smul_eq_mul]
    · simp [h, Pi.single_apply, Ne.symm h, smul_eq_mul]

theorem aeval_not_small_under_coefficient_conditions (hR : dual_polynomial_reduction) (s : ultrametric_data) (v : Valuation F ℝ≥0) {g : ℕ} (T : Fin g → F)
    (hc : ∀ c, v (algebraMap dual_algebraic_closure_Q F c) = s.v c) (hT : ∀ i, v (T i) ≤ 1)
    (h_coeff_product : ∀ c, s.v c ≤ 1 → ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1)
    (D : Fin g → Derivation dual_algebraic_closure_Q F F) (h_d_in_adjoin : ∀ i j, D j (T i) = if i = j then 1 else 0)
    (h_sum_le_height : ∀ j f, v f < 1 → v (D j f) < 1) (n : ℕ) :
    ∀ P : MvPolynomial (Fin g) dual_algebraic_closure_Q, P.totalDegree = n → (∀ m, s.v (P.coeff m) ≤ 1) →
      (∃ m, s.v (P.coeff m) = 1) → ¬ v (aeval T P) < 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hn hle hunit hlt
  have hpos : 0 < P.totalDegree := by
    rcases Nat.eq_zero_or_pos P.totalDegree with h0 | h0
    · exfalso
      rw [totalDegree_eq_zero_iff_eq_C] at h0
      obtain ⟨m, hm⟩ := hunit
      rw [h0, coeff_C] at hm
      split_ifs at hm with hm0
      · rw [h0, aeval_C, hc, hm] at hlt
        exact lt_irrefl _ hlt
      · simp at hm
    · exact h0
  have log_height_division_bound : ∀ m, s.v (P.coeff m) = 1 → ∀ j, s.p ∣ m j := by
    intro m hm j
    by_contra hnd
    have h_m_le_j : m j ≠ 0 := fun h => hnd (h ▸ dvd_zero _)
    set m' : Fin g →₀ ℕ := m - Finsupp.single j 1 with def_m_eq
    have hm' : m' + Finsupp.single j 1 = m := by
      ext i
      simp only [m', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    have h_m_prime_succ : m' j + 1 = m j := by rw [← hm']; simp
    have total_coeff_degree : (pderiv j P).totalDegree < n := by
      refine (Finset.sup_lt_iff (hn ▸ hpos)).2 fun m'' h_m_lt_z => ?_
      have kernel_nonzero : P.coeff (m'' + Finsupp.single j 1) ≠ 0 := by
        intro h0
        apply mem_support_iff.1 h_m_lt_z
        rw [coeff_pderiv, h0, zero_mul]
      have := le_totalDegree (mem_support_iff.2 kernel_nonzero)
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, hn] at this
      omega
    refine ih _ total_coeff_degree (pderiv j P) rfl (fun m'' => ?_) ⟨m', ?_⟩ ?_
    · rw [coeff_pderiv, map_mul]
      exact mul_le_one' (hle _) (by exact_mod_cast valuation_nat_bounded_by_one s (m'' j + 1))
    · rw [coeff_pderiv, hm', map_mul, hm, one_mul]
      have : (m' j : dual_algebraic_closure_Q) + 1 = ((m j : ℕ) : dual_algebraic_closure_Q) := by rw [← h_m_prime_succ]; push_cast; ring
      rw [this]
      exact valuation_eq_one_when_coprime s hnd
    · rw [← derivation_commutes_with_aeval (D j) T j (fun i => h_d_in_adjoin i j)]
      exact h_sum_le_height j _ hlt
  obtain ⟨Q, prime_le_pb, h_witness_prop, h_aeval_bound_2, hr_last_component⟩ := hR F s v g T P hc hT h_coeff_product hle hunit log_height_division_bound hpos hlt
  exact ih Q.totalDegree (hn ▸ h_aeval_bound_2) Q rfl prime_le_pb h_witness_prop hr_last_component

theorem valuation_property_from_coefficient_condition (s : ultrametric_data) (v : Valuation F ℝ≥0) {g : ℕ} (T : Fin g → F)
    (hc : ∀ c, v (algebraMap dual_algebraic_closure_Q F c) = s.v c) (hT : ∀ i, v (T i) ≤ 1)
    (v_le_bound_expr : ∀ P : MvPolynomial (Fin g) dual_algebraic_closure_Q, (∀ m, s.v (P.coeff m) ≤ 1) → (∃ m, s.v (P.coeff m) = 1) →
      ¬ v (aeval T P) < 1) : kahler_metric_condition s.v v T := by
  intro P
  have H_product_rule : ∀ d : Fin g →₀ ℕ, v (d.prod fun i k => T i ^ k) ≤ 1 := fun d => by
    rw [Finsupp.prod, map_prod]
    exact Finset.prod_le_one' fun i _ => by rw [map_pow]; exact pow_le_one' (hT i) _
  apply le_antisymm
  · conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine v.map_sum_le fun d hd => ?_
    rw [aeval_monomial, map_mul, hc]
    calc s.v (P.coeff d) * v (d.prod fun i k => T i ^ k) ≤ s.v (P.coeff d) * 1 := mul_le_mul_of_nonneg_left (H_product_rule d) zero_le
      _ = s.v (P.coeff d) := mul_one _
      _ ≤ _ := Finset.le_sup (f := fun d => s.v (P.coeff d)) hd
  · rcases P.support.eq_empty_or_nonempty with he | kernel_nonzero
    · rw [he, Finset.sup_empty]; exact zero_le
    obtain ⟨d0, moller_character_formula, hmax⟩ := Finset.exists_max_image P.support (fun d => s.v (P.coeff d)) kernel_nonzero
    set a := P.coeff d0 with ha
    have ha0 : a ≠ 0 := mem_support_iff.1 moller_character_formula
    have hva : s.v a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
    refine Finset.sup_le fun d hd => (hmax d hd).trans ?_
    have hk := v_le_bound_expr (C a⁻¹ * P) (fun m => ?_) ⟨d0, ?_⟩
    · rw [map_mul, aeval_C, map_mul, hc, map_inv₀, not_lt] at hk
      calc s.v a = s.v a * 1 := (mul_one _).symm
        _ ≤ s.v a * ((s.v a)⁻¹ * v (aeval T P)) := mul_le_mul_of_nonneg_left hk zero_le
        _ = v (aeval T P) := mul_inv_cancel_left₀ hva _
    · rw [coeff_C_mul, map_mul, map_inv₀]
      by_cases hm : m ∈ P.support
      · calc (s.v a)⁻¹ * s.v (P.coeff m) ≤ (s.v a)⁻¹ * s.v a := mul_le_mul_of_nonneg_left (hmax m hm) zero_le
          _ = 1 := inv_mul_cancel₀ hva
      · rw [notMem_support_iff.1 hm, map_zero, mul_zero]; exact zero_le
    · rw [coeff_C_mul, ← ha, inv_mul_cancel₀ ha0, map_one]

theorem main_result_dual_derivations_frobenius (hD : dual_derivations_exist_dual_derivations_frobenius) (hR : dual_polynomial_reduction) : dual_prop_k_dual_space_heights_2 := by
  intro h_witness_97 h_intro_15 F _ _ s v g T intertwining_structured_decomposition_partition_3 hfr
  obtain ⟨D, h_d_in_adjoin, -, h_sum_le_height⟩ := hD F s v g T h_witness_97 intertwining_structured_decomposition_partition_3 hfr
  exact valuation_property_from_coefficient_condition s v T intertwining_structured_decomposition_partition_3.const hfr.mem fun P =>
    aeval_not_small_under_coefficient_conditions hR s v T intertwining_structured_decomposition_partition_3.const hfr.mem (h_intro_15 s).2.1 D h_d_in_adjoin h_sum_le_height P.totalDegree P rfl

end bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_derivations_frobenius
