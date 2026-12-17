module
public import Proofs.algebraic_independence_bounding_2
public import Proofs.bounded_poly_cardinality

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.height_bound_absolute_values
open NumberField MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding Height schanuel_main_existence_2.bounded_polynomial_finset

section Values
variable {K F γ : Type} [Field K] [Field F]

theorem maps_to_val_eq (z : bounded_height_framework.V.pointed_stalk_hom K F) {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [bounded_height_framework.V.pointed_stalk_hom.val, hx]

theorem valuation_preserves_multiplication_algebraic_independence_derivations_2 (z : bounded_height_framework.V.pointed_stalk_hom K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [maps_to_val_eq z (mul_mem ha hb), maps_to_val_eq z ha, maps_to_val_eq z hb, ← map_mul]
  rfl

theorem valuation_commutes_with_aeval_algebraic_independence_derivations_2 (z : bounded_height_framework.V.pointed_stalk_hom K F) {c : γ → K} (hc : ∀ j, c j ∈ z.A) (P : MvPolynomial γ ℤ) :
    aeval c P ∈ z.A ∧ z.val (aeval c P) = aeval (fun j => z.val (c j)) P := by
  induction P using MvPolynomial.induction_on with
  | C m =>
    have hm : (m : K) ∈ z.A := intCast_mem _ m
    refine ⟨by simpa using hm, ?_⟩
    show z.val (aeval c (C m)) = aeval (fun j => z.val (c j)) (C m)
    rw [aeval_C, aeval_C, algebraMap_int_eq, algebraMap_int_eq, eq_intCast, eq_intCast, maps_to_val_eq z hm]
    have e : (⟨(m : K), hm⟩ : z.A) = (m : z.A) := Subtype.ext (by simp)
    rw [e, map_intCast]
  | add p q hp hq =>
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := hq
    refine ⟨by rw [map_add]; exact add_mem hp1 integral_valued_implies_bounded_denominator, ?_⟩
    rw [map_add, map_add, maps_to_val_eq z (add_mem hp1 integral_valued_implies_bounded_denominator)]
    have e : (⟨aeval c p + aeval c q, add_mem hp1 integral_valued_implies_bounded_denominator⟩ : z.A) = ⟨aeval c p, hp1⟩ + ⟨aeval c q, integral_valued_implies_bounded_denominator⟩ := rfl
    rw [e, map_add, ← maps_to_val_eq z hp1, ← maps_to_val_eq z integral_valued_implies_bounded_denominator, hp2, norm_inv_two_rat_le_one]
  | mul_X p j hp =>
    obtain ⟨hp1, hp2⟩ := hp
    refine ⟨by rw [map_mul, aeval_X]; exact mul_mem hp1 (hc j), ?_⟩
    rw [map_mul, map_mul, aeval_X, aeval_X, valuation_preserves_multiplication_algebraic_independence_derivations_2 z hp1 (hc j), hp2]

end Values

section valuation_transfer_main
variable {F : Type} [Field F] [NumberField F]

theorem poslog_finite_sum_le_finite_support (x : F) (V : Finset (FinitePlace F)) :
    ∑ w ∈ V, Real.posLog (w x) ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w x) := by
  classical
  by_cases hx : x = 0
  · simp [hx]
  have hfin : (Function.support fun w : FinitePlace F => Real.posLog (w x)).Finite :=
    (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => by
      simp only [Function.mem_support] at hw
      simp only [Function.mem_mulSupport]
      intro h1
      rw [h1, Real.posLog_one] at hw
      exact hw rfl
  rw [finsum_eq_sum_of_support_subset _ (s := V ∪ hfin.toFinset)
    fun w hw => Finset.mem_coe.2 (Finset.mem_union_right _ (hfin.mem_toFinset.2 hw))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun w _ _ => Real.posLog_nonneg

theorem partial_height_bound (x : F) (V : Finset (FinitePlace F)) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v.1 x) + ∑ w ∈ V, Real.posLog (w.1 x) ≤ logHeight₁ x := by
  have h := NumberField.logHeight₁_eq x
  have h2 := poslog_finite_sum_le_finite_support x V
  change ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x) + ∑ w ∈ V, Real.posLog (w x) ≤ _
  linarith

end valuation_transfer_main

theorem iterate_growth_bound_height_bound_absolute_values {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (n m : ℕ) :
    ((2 ^ (n + 1) + 1) ^ (n + 1) ^ m) ^ 2 * G n ≤ G^[3] (n + m) := by
  set b := n + m
  have hb := hG.2 b
  have h1 : 2 ^ (n + 1) + 1 ≤ G b := by
    have := Nat.one_le_two_pow (n := n + 1)
    have h3 : 2 ^ (n + 2) ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right two_pos (by omega)
    have h4 : 2 ^ (b + 2) ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_left (by omega) _
    rw [pow_succ 2 (n + 1)] at h3
    omega
  have h2 : (n + 1) ^ m ≤ G b :=
    ((Nat.pow_le_pow_left (by omega : n + 1 ≤ b + 2) m).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans hb
  have approx_comap_prop : b < G b := by
    have : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    omega
  have hN : (2 ^ (n + 1) + 1) ^ (n + 1) ^ m ≤ G (G b) :=
    calc (2 ^ (n + 1) + 1) ^ (n + 1) ^ m ≤ G b ^ G b :=
          (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by omega) h2)
      _ ≤ (G b + 2) ^ (G b + 2) :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G b) := hG.2 _
  have h_gap_strict : G n ≤ G (G b) := hG.1 (by omega)
  have hY : 1 ≤ G (G b) := le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 (G b))
  calc ((2 ^ (n + 1) + 1) ^ (n + 1) ^ m) ^ 2 * G n ≤ G (G b) ^ 2 * G (G b) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hN 2) h_gap_strict
    _ = G (G b) ^ 3 := by ring
    _ ≤ (G (G b) + 2) ^ (G (G b) + 2) :=
        (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G (G (G b)) := hG.2 _
    _ = G^[3] b := rfl

theorem height_bound_with_absolute_values {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hq : height_bound_from_witness G) {K F γ : Type} [Field K] [Field F]
    [NumberField F] [Fintype γ] (n : ℕ) (c : γ → K) (z : bounded_height_framework.V.pointed_stalk_hom K F) (hc : ∀ j, c j ∈ z.A)
    (hden : ∀ b : MvPolynomial γ ℤ, bounded_height_number_field_structure n b → aeval c b ≠ 0 → z.val (aeval c b) ≠ 0) :
    ∃ ν : AbsoluteValue F ℝ → ℝ, (∀ v, 1 ≤ ν v) ∧ (∀ v a, bounded_rational_expression n c a → a ∈ z.A → v (z.val a) ≤ ν v) ∧
      ∀ V : Finset (FinitePlace F), ∑ v : InfinitePlace F, v.mult * Real.log (ν v.1) + ∑ w ∈ V, Real.log (ν w.1) ≤
        G^[3] (n + Fintype.card γ) * (finrank ℚ F + ∑ j, logHeight₁ (z.val (c j))) := by
  classical
  set char_zero_extension : γ → F := fun j => z.val (c j) with hcz
  set height_data_structure_ultrafilter_limit_independence := ((bounded_coefficient_monomial_finset γ n) ×ˢ (bounded_coefficient_monomial_finset γ n)).filter
    (fun p : MvPolynomial γ ℤ × MvPolynomial γ ℤ => bounded_height_number_field_structure n p.1 ∧ bounded_height_number_field_structure n p.2 ∧ aeval c p.2 ≠ 0) with h_pair_height
  set q : MvPolynomial γ ℤ × MvPolynomial γ ℤ → F := fun p => aeval char_zero_extension p.1 / aeval char_zero_extension p.2 with hq_def
  refine ⟨fun u => ∏ p ∈ height_data_structure_ultrafilter_limit_independence, max 1 (u (q p)), fun u => Finset.one_le_prod₀ fun p _ => le_max_left _ _, ?_, ?_⟩
  · rintro u a ⟨A, B, hA, hB, hB0, he⟩ ha
    have hp : (A, B) ∈ height_data_structure_ultrafilter_limit_independence :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨bounded_poly_membership_bounded_polynomial_finset hA, bounded_poly_membership_bounded_polynomial_finset hB⟩, hA, hB, hB0⟩
    have hAv := valuation_commutes_with_aeval_algebraic_independence_derivations_2 z hc A
    have h_special_eigvec := valuation_commutes_with_aeval_algebraic_independence_derivations_2 z hc B
    have hmul : z.val (aeval c B) * z.val a = z.val (aeval c A) := by
      rw [← valuation_preserves_multiplication_algebraic_independence_derivations_2 z h_special_eigvec.1 ha, he]
    have hva : z.val a = q (A, B) := by
      show _ = aeval char_zero_extension A / aeval char_zero_extension B
      rw [← hAv.2, ← h_special_eigvec.2, eq_div_iff (hden B hB hB0), mul_comm]
      exact hmul
    rw [hva]
    calc u (q (A, B)) ≤ max 1 (u (q (A, B))) := le_max_right _ _
      _ = ∏ p ∈ {(A, B)}, max 1 (u (q p)) := (Finset.prod_singleton _ _).symm
      _ ≤ ∏ p ∈ height_data_structure_ultrafilter_limit_independence, max 1 (u (q p)) :=
          Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.singleton_subset_iff.2 hp)
            (fun _ _ => zero_le_one.trans (le_max_left _ _)) (fun _ _ _ => le_max_left _ _)
  · intro V
    have nonvanishing_log_representation : ∀ u : AbsoluteValue F ℝ,
        Real.log (∏ p ∈ height_data_structure_ultrafilter_limit_independence, max 1 (u (q p))) = ∑ p ∈ height_data_structure_ultrafilter_limit_independence, Real.posLog (u (q p)) := by
      intro u
      rw [Real.log_prod (fun p _ => (zero_lt_one.trans_le (le_max_left _ _)).ne')]
      exact Finset.sum_congr rfl fun p _ => (Real.posLog_eq_log_max_one (u.nonneg _)).symm
    simp only [nonvanishing_log_representation]
    have hswap : ∑ v : InfinitePlace F, (v.mult : ℝ) * ∑ p ∈ height_data_structure_ultrafilter_limit_independence, Real.posLog (v.1 (q p)) +
        ∑ w ∈ V, ∑ p ∈ height_data_structure_ultrafilter_limit_independence, Real.posLog (w.1 (q p)) =
        ∑ p ∈ height_data_structure_ultrafilter_limit_independence, (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v.1 (q p)) +
          ∑ w ∈ V, Real.posLog (w.1 (q p))) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · simp only [Finset.mul_sum]
        exact Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap]
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have e1 : ∀ x : F, logHeight₁ x = finrank ℚ F * diophantine_approximation_height_bounds.ht x := fun x => by
      show _ = _ * (logHeight₁ x / finrank ℚ F)
      field_simp
    set X : ℝ := finrank ℚ F + ∑ j, logHeight₁ (char_zero_extension j) with hX
    have h_log_height_nonneg_4 : 0 ≤ X := add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _)
    have h_choose_q : ∀ p ∈ height_data_structure_ultrafilter_limit_independence, logHeight₁ (q p) ≤ G n * X := by
      intro p hp
      obtain ⟨-, hb1, hb2, corollary_Q⟩ := Finset.mem_filter.1 hp
      have global_presentation_existence_conjecture_trivial := valuation_commutes_with_aeval_algebraic_independence_derivations_2 z hc p.2
      have kernel_nonzero : aeval char_zero_extension p.2 ≠ 0 := by rw [← global_presentation_existence_conjecture_trivial.2]; exact hden p.2 hb2 corollary_Q
      have h_approx_bound_12 := hq n F γ char_zero_extension (q p) ⟨p.1, p.2, hb1, hb2, kernel_nonzero, by simp only [hq_def]; field_simp⟩
      calc logHeight₁ (q p) = finrank ℚ F * diophantine_approximation_height_bounds.ht (q p) := e1 _
        _ ≤ finrank ℚ F * (G n * (1 + ∑ l, diophantine_approximation_height_bounds.ht (char_zero_extension l))) := mul_le_mul_of_nonneg_left h_approx_bound_12 hd.le
        _ = G n * (finrank ℚ F + ∑ l, finrank ℚ F * diophantine_approximation_height_bounds.ht (char_zero_extension l)) := by rw [← Finset.mul_sum]; ring
        _ = G n * X := by simp only [hX, e1]
    have card_bound_10 : height_data_structure_ultrafilter_limit_independence.card ≤ ((2 ^ (n + 1) + 1) ^ (n + 1) ^ Fintype.card γ) ^ 2 :=
      (Finset.card_filter_le _ _).trans (by
        rw [Finset.card_product, sq]
        exact Nat.mul_le_mul bounded_polynomial_card_bound bounded_polynomial_card_bound)
    have power_series_homogenized_eval : height_data_structure_ultrafilter_limit_independence.card * G n ≤ G^[3] (n + Fintype.card γ) :=
      (Nat.mul_le_mul_right _ card_bound_10).trans (iterate_growth_bound_height_bound_absolute_values hG n _)
    calc _ ≤ ∑ p ∈ height_data_structure_ultrafilter_limit_independence, logHeight₁ (q p) := Finset.sum_le_sum fun p _ => partial_height_bound (q p) V
      _ ≤ ∑ _p ∈ height_data_structure_ultrafilter_limit_independence, (G n * X : ℝ) := Finset.sum_le_sum h_choose_q
      _ = ((height_data_structure_ultrafilter_limit_independence.card * G n : ℕ) : ℝ) * X := by rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
      _ ≤ G^[3] (n + Fintype.card γ) * X := mul_le_mul_of_nonneg_right (by exact_mod_cast power_series_homogenized_eval) h_log_height_nonneg_4

end valuation_height_bounds_4.derivation_height_main.height_bound_absolute_values
