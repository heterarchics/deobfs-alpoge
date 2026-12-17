module

public import Proofs.complexity_bound_helpers
public import Proofs.quadratic_field_height

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.quadratic_field_height_bounds

open NumberField Module Real diophantine_approximation_height_bounds Height valuation_height_bounds_4.mordell_heights_and_laurent_derivatives valuation_height_bounds_4.collinear_cospherical_decomposition

variable {K : Type} [Field K] [NumberField K] {M : ℕ}

private lemma height_subtriangle_inequality (x y : K) : ht (x - y) ≤ ht x + ht y + 1 :=
  (ht_sub_le x y).trans (by linarith [log_two_lt_d9])

private lemma pairwise_height_sum_bound_quadratic_field_height_bounds (f : Fin M → K) :
    ∑ p : Fin M × Fin M, ht (f p.1 - f p.2) ≤ 2 * M * sum_of_heights_height_bounds_special_sets f + M ^ 2 := by
  calc ∑ p : Fin M × Fin M, ht (f p.1 - f p.2)
      ≤ ∑ p : Fin M × Fin M, (ht (f p.1) + ht (f p.2) + 1) :=
        Finset.sum_le_sum fun p _ ↦ height_subtriangle_inequality _ _
    _ = 2 * M * sum_of_heights_height_bounds_special_sets f + M ^ 2 := by
        simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
          sum_of_heights_height_bounds_special_sets, ← Finset.mul_sum]
        ring

private lemma difference_height_sum_bound (e e' : Fin M → K) :
    ∑ j, ht (difference_map_on_sum_type e e' j) ≤
      (2 * M + 1) * (sum_of_heights_height_bounds_special_sets e + sum_of_heights_height_bounds_special_sets e') + 2 * M ^ 2 := by
  simp only [difference_map_on_sum_type, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have h := pairwise_height_sum_bound_quadratic_field_height_bounds e
  have h' := pairwise_height_sum_bound_quadratic_field_height_bounds e'
  simp only [sum_of_heights_height_bounds_special_sets] at h h' ⊢
  linarith

private lemma scalar_multiple_height_sum_bound (e : Fin M → K) (x : K) :
    ∑ l, ht (shifted_vector_map e x l) ≤ (M + 1) * ht x + sum_of_heights_height_bounds_special_sets e + M := by
  simp only [shifted_vector_map, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_unique, Finset.sum_singleton]
  calc ht x + ∑ a, ht (x - e a) ≤ ht x + ∑ a, (ht x + ht (e a) + 1) := by
        gcongr with a
        exact height_subtriangle_inequality _ _
    _ = (M + 1) * ht x + sum_of_heights_height_bounds_special_sets e + M := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, sum_of_heights_height_bounds_special_sets]
        ring

private lemma discriminant_log_nonneg_valuation_height_bounds_5 : 0 ≤ log |(discr K : ℝ)| :=
  log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

theorem main_hypothesis_conjunction_quadratic_field_height_bounds_2 : main_hypothesis_conjunction_quadratic_field_height_bounds_3 := by
  intro last_component h_j_bound_2 G M t hM hG K _ _ e e' T hK he coroot_commutes_with_other_e hT
  have h_vec_mul_zero_2 : 2 * M ^ 2 + 3 * M + 2 ≤ quadratic_in_m_t M t := Nat.le_add_left _ _
  obtain ⟨x, h_prod_ne_zero, hx, hS⟩ :=
    last_component G (quadratic_in_m_t M t) M K e e' T hG h_vec_mul_zero_2 (by rw [hK]; omega) hT
  refine ⟨x, h_prod_ne_zero, hx, ?_⟩
  have hE := h_j_bound_2 M K e e' x _ hM he coroot_commutes_with_other_e hx hS
  have nonvanishing_log_representation : ∀ y : K, logHeight₁ y = 2 * ht y := fun y ↦ by
    rw [ht, hK, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
  simp only [nonvanishing_log_representation, ← Finset.mul_sum, hK, Nat.cast_ofNat] at hE
  have hP := difference_height_sum_bound e e'
  have hQ := scalar_multiple_height_sum_bound e x
  set S := ht x + sum_of_heights_height_bounds_special_sets e + sum_of_heights_height_bounds_special_sets e'
  set A := ∑ j, ht (difference_map_on_sum_type e e' j) + ∑ l, ht (shifted_vector_map e x l)
  set L := log |(discr K : ℝ)|
  have hL : 0 ≤ L := discriminant_log_nonneg_valuation_height_bounds_5
  have hS0 : 0 ≤ S := by
    have := height_nonneg_height_reduction_main_theorem x
    have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ height_nonneg_height_reduction_main_theorem (e a)
    have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ height_nonneg_height_reduction_main_theorem (e' a)
    simp only [S, sum_of_heights_height_bounds_special_sets]
    linarith
  have hA : A ≤ (2 * M + 2) * S + (2 * M ^ 2 + M) := by
    have := height_nonneg_height_reduction_main_theorem x
    have : 0 ≤ sum_of_heights_height_bounds_special_sets e' := Finset.sum_nonneg fun a _ ↦ height_nonneg_height_reduction_main_theorem (e' a)
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    nlinarith
  have hg : (quadratic_in_m_t M t : ℝ) = (2 * M + 2) * (t + 1) + (2 * M ^ 2 + 3 * M + 2) := by
    simp [quadratic_in_m_t]
  have height_eq_one_when_in_ring : (0 : ℝ) < t + 1 := by positivity
  have hg1 : (0 : ℝ) < quadratic_in_m_t M t + 1 := by positivity
  have h1 : A / (quadratic_in_m_t M t + 1) ≤ S / (t + 1) + 1 := by
    rw [div_le_iff₀ hg1]
    have hSt : S / (t + 1) * ((2 * M + 2) * (t + 1)) = (2 * M + 2) * S := by
      field_simp
    have : S / (t + 1) * ((2 * M + 2) * (t + 1)) ≤ S / (t + 1) * (quadratic_in_m_t M t + 1) :=
      mul_le_mul_of_nonneg_left (by rw [hg]; nlinarith) (by positivity)
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    nlinarith
  have h2 : L / (quadratic_in_m_t M t + 1) ≤ L / (t + 1) :=
    div_le_div_of_nonneg_left hL height_eq_one_when_in_ring (by rw [hg]; nlinarith [(M.cast_nonneg : (0 : ℝ) ≤ M)])
  have hsplit : 1 / ((quadratic_in_m_t M t : ℝ) + 1) * (2 * ∑ j, ht (difference_map_on_sum_type e e' j) +
      2 * ∑ l, ht (shifted_vector_map e x l)) = 2 * (A / (quadratic_in_m_t M t + 1)) := by
    simp only [A]; ring
  have hgoal : 1 / ((t : ℝ) + 1) * (ht x + sum_of_heights_height_bounds_special_sets e + sum_of_heights_height_bounds_special_sets e' + L) =
      S / (t + 1) + L / (t + 1) := by
    simp only [S]; ring
  have h_thousand_le : (0 : ℝ) ≤ G (quadratic_in_m_t M t) := Nat.cast_nonneg _
  have hL' : 0 ≤ L / (t + 1) := div_nonneg hL height_eq_one_when_in_ring.le
  rw [hgoal]
  push_cast
  linarith

end valuation_height_bounds_4.quadratic_field_height_bounds
