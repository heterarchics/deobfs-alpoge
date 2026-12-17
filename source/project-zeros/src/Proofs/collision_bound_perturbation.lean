module
public import Proofs.perturbation_separation_bound
public import Proofs.modular_shift_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.valid_modular_assignment

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

variable {κ m N : ℕ} {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]

omit [∀ i, NeZero (Q i)] in
private theorem last_index_minimizes_Q {ρ : ℝ} (hρ : 1 ≤ ρ) (hF : modulus_growth_condition_sieve_constructions ρ Q) (j : Fin (m + 1)) :
    (Q (Fin.last m) : ℝ) ≤ Q j := by
  by_cases hj : j = Fin.last m
  · rw [hj]
  · have hlt : j < Fin.last m := lt_of_le_of_ne (Fin.le_last j) hj
    have h := hF j
    have hmem : Fin.last m ∈ Finset.univ.filter (fun l : Fin (m + 1) => j < l) := by simp [hlt]
    have sieve_exists := Finset.single_le_sum (f := fun l : Fin (m + 1) =>
      ((l : ℕ).choose j : ℝ) * 3 ^ ((l : ℕ) - j) * Q l * ρ)
      (fun l _ => by positivity) hmem
    have h1 : (1 : ℝ) ≤ ((Fin.last m : ℕ).choose j : ℝ) := by
      exact_mod_cast Nat.choose_pos (by exact_mod_cast hlt.le)
    have h2 : (1 : ℝ) ≤ 3 ^ ((Fin.last m : ℕ) - j) := one_le_pow₀ (by norm_num)
    have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q (Fin.last m) := by positivity
    have : (Q (Fin.last m) : ℝ) ≤ ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) *
        Q (Fin.last m) * ρ := by
      have h12 : (1 : ℝ) ≤ ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) := by nlinarith
      have h3 := le_mul_of_one_le_left h_log_height_nonneg_2 h12
      have h4 : ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) * Q (Fin.last m) ≤
          ((Fin.last m : ℕ).choose j : ℝ) * 3 ^ ((Fin.last m : ℕ) - j) * Q (Fin.last m) * ρ :=
        le_mul_of_one_le_right (by positivity) hρ
      linarith
    linarith

private theorem expansion_formula_sieve_main_bound (a : ℤ) (Z : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    binomial_power_matrix a Z i = Z i + ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
      ((l : ℕ).choose i : ℤ) * a ^ ((l : ℕ) - i) * Z l := by
  classical
  simp only [binomial_power_matrix, binomial_lower_triangular_matrix, Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul]
  congr 1
  refine (Finset.sum_subset (fun l hl => ?_) (fun l hl hl' => ?_)).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact Finset.mem_erase.2 ⟨ne_of_gt hl, Finset.mem_univ _⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hl'
    have kernel_nonzero_2 := (Finset.mem_erase.1 hl).1
    have hlt : (l : ℕ) < i := lt_of_le_of_ne (by exact_mod_cast hl') (fun h => kernel_nonzero_2 (Fin.ext h))
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

omit [∀ i, NeZero (Q i)] in
private theorem bound_sieve_main_bound {ρ pairwise_ord_bounded : ℝ} (hρ : 1 ≤ ρ) (hF : modulus_growth_condition_sieve_constructions ρ Q) (a b : ℤ) (ha : |a| ≤ 2)
    (Z : Fin (m + 1) → ℤ) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ l, |(Z l : ℝ)| ≤ pairwise_ord_bounded) (hb : |(b : ℝ)| * pairwise_ord_bounded * ρ ≤ Q (Fin.last m))
    (i : Fin (m + 1)) : |((b * binomial_power_matrix a Z i : ℤ) : ℝ)| ≤ 2 * Q i / ρ := by
  have h_delta_bound_3 : 0 < ρ := lt_of_lt_of_le one_pos hρ
  have r_nonneg : 0 ≤ pairwise_ord_bounded := le_trans (abs_nonneg _) (one_point_weighted_sum_probabilistic_independence_bounds 0)
  have h_ceil_bound_13 : ∀ l, |(b : ℝ)| * pairwise_ord_bounded ≤ Q l / ρ := fun l => by
    rw [le_div_iff₀ h_delta_bound_3]; exact hb.trans (last_index_minimizes_Q hρ hF l)
  have abs_bounded_product : 0 ≤ |(b : ℝ)| * pairwise_ord_bounded := mul_nonneg (abs_nonneg _) r_nonneg
  set s := Finset.univ.filter (fun l : Fin (m + 1) => i < l) with hs
  have hsum := hF i
  rw [expansion_formula_sieve_main_bound]
  push_cast
  rw [abs_mul]
  have ha' : |(a : ℝ)| ≤ 2 := by exact_mod_cast ha
  have log_height_bound : ∀ l ∈ s, |(b : ℝ)| * |((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| ≤
      ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l / ρ := by
    intro l _
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    have h1 : |(a : ℝ)| ^ ((l : ℕ) - i) ≤ 3 ^ ((l : ℕ) - i) :=
      pow_le_pow_left₀ (abs_nonneg _) (ha'.trans (by norm_num)) _
    have h2 : |(b : ℝ)| * |(Z l : ℝ)| ≤ Q l / ρ :=
      (mul_le_mul_of_nonneg_left (one_point_weighted_sum_probabilistic_independence_bounds l) (abs_nonneg _)).trans (h_ceil_bound_13 l)
    have hc0 : (0 : ℝ) ≤ ((l : ℕ).choose i : ℝ) := by positivity
    calc |(b : ℝ)| * (((l : ℕ).choose i : ℝ) * |(a : ℝ)| ^ ((l : ℕ) - i) * |(Z l : ℝ)|)
        = ((l : ℕ).choose i : ℝ) * |(a : ℝ)| ^ ((l : ℕ) - i) * (|(b : ℝ)| * |(Z l : ℝ)|) := by ring
      _ ≤ ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * (Q l / ρ) := by
        gcongr
      _ = ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l / ρ := by ring
  have hS : |(b : ℝ)| * |∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| ≤
      Q i / ρ := by
    calc |(b : ℝ)| * |∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)|
        ≤ |(b : ℝ)| * ∑ l ∈ s, |((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ = ∑ l ∈ s, |(b : ℝ)| * |((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)| := by
          rw [Finset.mul_sum]
      _ ≤ ∑ l ∈ s, ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l / ρ := Finset.sum_le_sum log_height_bound
      _ = (∑ l ∈ s, ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l * ρ) / ρ ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun l _ => ?_
          field_simp
      _ ≤ Q i / ρ ^ 2 := by gcongr
      _ ≤ Q i / ρ := by
          gcongr
          · exact le_self_pow₀ hρ (by norm_num)
  have hI : |(b : ℝ)| * |(Z i : ℝ)| ≤ Q i / ρ := (mul_le_mul_of_nonneg_left (one_point_weighted_sum_probabilistic_independence_bounds i) (abs_nonneg _)).trans (h_ceil_bound_13 i)
  calc |(b : ℝ)| * |(Z i : ℝ) + ∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)|
      ≤ |(b : ℝ)| * (|(Z i : ℝ)| + |∑ l ∈ s, ((l : ℕ).choose i : ℝ) * (a : ℝ) ^ ((l : ℕ) - i) * (Z l : ℝ)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    _ ≤ Q i / ρ + Q i / ρ := by rw [mul_add]; exact add_le_add hI hS
    _ = 2 * Q i / ρ := by ring

theorem collision_bound_single_term [NeZero N] {ρ pairwise_ord_bounded : ℝ} (hρ : 1 ≤ ρ) (hF : modulus_growth_condition_sieve_constructions ρ Q) (b : ℤ)
    (hT : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) (hb : |(b : ℝ)| * pairwise_ord_bounded * ρ ≤ Q (Fin.last m))
    (A : product_finite_type → ultrametric_germ_davenport (κ := κ) Q) (X : product_finite_type → lifted_state 𝓔 N) (h_mul_le_16 : uniform_random_variable (shifted_pair A X)) (α : is_norm_on_R2 κ m) :
    probability_x (fun o => lift_vec_to_O (fun o => zmod_tuple_reverse_index (A o) α +
                   ((b * lifted_eval 𝓔 N (X o) (α.1, Fin.rev α.2) : ℤ) : ZMod (Q (Fin.rev α.2)))) o ≠
      b * lifted_eval 𝓔 N (X o) (α.1, Fin.rev α.2) + lift_vec_to_O (fun o => zmod_tuple_reverse_index (A o) α) o) ≤ 1 / ρ := by
  obtain ⟨hA, -, h_bounds⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_mul_le_16
  have h_delta_bound_3 : 0 < ρ := lt_of_lt_of_le one_pos hρ
  have hY : uniform_random_variable (fun o => A o (α.1, Fin.rev α.2)) :=
    ((indep_pi_iff (E := fun β o => A o β)).1 hA).1 (α.1, Fin.rev α.2)
  have hI : Indep (fun o => A o (α.1, Fin.rev α.2)) (fun o => b * lifted_eval 𝓔 N (X o) (α.1, Fin.rev α.2)) :=
    h_bounds.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  have hV : ∀ o, |((b * lifted_eval 𝓔 N (X o) (α.1, Fin.rev α.2) : ℤ) : ℝ)| ≤ |(b : ℝ)| * pairwise_ord_bounded := by
    intro o; push_cast; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hT _ _) (abs_nonneg _)
  have hw := exceptional_set_degree_bound hY hI hV
  have q_pos_3 : (0 : ℝ) < Q (Fin.rev α.2) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hQ := last_index_minimizes_Q hρ hF (Fin.rev α.2)
  refine le_trans (le_of_eq ?_) (hw.trans ?_)
  · congr 1
    funext o
    simp only [lift_vec_to_O, shift_label, zmod_tuple_reverse_index, add_comm]
  · rw [div_le_div_iff₀ q_pos_3 h_delta_bound_3, one_mul]
    linarith

theorem collision_bound_term [NeZero N] {ρ pairwise_ord_bounded : ℝ} (hρ : 1 ≤ ρ) (hF : modulus_growth_condition_sieve_constructions ρ Q) (a b : ℤ) (ha : |a| ≤ 2)
    (hT : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) (hb : |(b : ℝ)| * pairwise_ord_bounded * ρ ≤ Q (Fin.last m))
    (A : product_finite_type → ultrametric_germ_davenport (κ := κ) Q) (X : product_finite_type → lifted_state 𝓔 N) (h_mul_le_16 : uniform_random_variable (shifted_pair A X)) (α : is_norm_on_R2 κ m) :
    probability_x (fun o => lift_vec_to_O (fun o => zmod_polynomial_update a (A o) α +
                   ((b * binomial_power_matrix a (fun l => lifted_eval 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2))) o ≠
      b * binomial_power_matrix a (fun l => lifted_eval 𝓔 N (X o) (α.1, l)) α.2 + lift_vec_to_O (fun o => zmod_polynomial_update a (A o) α) o) ≤ 2 / ρ := by
  obtain ⟨hA, -, h_bounds⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_mul_le_16
  have h_delta_bound_3 : 0 < ρ := lt_of_lt_of_le one_pos hρ
  have hC : uniform_random_variable (fun o => zmod_polynomial_update a (A o)) :=
    matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid (Equiv.ofBijective _ (zmod_polynomial_update_bijective (κ := κ) (Q := Q) a))) A hA
  have hY : uniform_random_variable (fun o => zmod_polynomial_update a (A o) α) :=
    ((indep_pi_iff (E := fun β o => zmod_polynomial_update a (A o) β)).1 hC).1 α
  have hI : Indep (fun o => zmod_polynomial_update a (A o) α) (fun o => b * binomial_power_matrix a (fun l => lifted_eval 𝓔 N (X o) (α.1, l)) α.2) :=
    h_bounds.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  have hV : ∀ o, |((b * binomial_power_matrix a (fun l => lifted_eval 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ℝ)| ≤ 2 * Q α.2 / ρ :=
    fun o => bound_sieve_main_bound hρ hF a b ha _ (fun l => hT _ _) hb α.2
  have hw := exceptional_set_degree_bound hY hI hV
  have q_pos_3 : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  refine le_trans (le_of_eq ?_) (hw.trans ?_)
  · congr 1
    funext o
    simp only [lift_vec_to_O, shift_label, add_comm]
  · rw [div_div, mul_comm ρ, ← div_div, mul_div_assoc, div_self q_pos_3.ne', mul_one]

theorem collision_bound_composed_perturbation [NeZero N] {ρ pairwise_ord_bounded : ℝ} (hρ : 1 ≤ ρ) (hF : modulus_growth_condition_sieve_constructions ρ Q) (a b : ℤ) (ha : |a| ≤ 2)
    (hT : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) (hb : |(b : ℝ)| * pairwise_ord_bounded * ρ ≤ Q (Fin.last m))
    (A : product_finite_type → ultrametric_germ_davenport (κ := κ) Q) (X : product_finite_type → lifted_state 𝓔 N) (h_mul_le_16 : uniform_random_variable (shifted_pair A X)) (α : is_norm_on_R2 κ m) :
    probability_x (fun o => lift_vec_to_O (fun o => zmod_polynomial_update a (shift_by_integer_modulus b (A o) (X o)) α) o ≠
      lift_vec_to_O (fun o => zmod_polynomial_update a (A o) α +
        ((b * binomial_power_matrix a (fun l => lifted_eval 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2))) o) ≤ m / ρ := by
  classical
  obtain ⟨hA, -, h_bounds⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_mul_le_16
  have h_delta_bound_3 : 0 < ρ := lt_of_lt_of_le one_pos hρ
  set s := Finset.univ.filter (fun l : Fin (m + 1) => α.2 < l) with hs
  let W : Fin (m + 1) → product_finite_type → Prop := fun l o =>
    (((A o (α.1, l) + ((b * lifted_eval 𝓔 N (X o) (α.1, l) : ℤ) : ZMod (Q l))).val : ℕ) : ℤ) ≠
      (((A o (α.1, l)).val : ℕ) : ℤ) + b * lifted_eval 𝓔 N (X o) (α.1, l)
  have valuation_bound_2 : ∀ o, (∀ l ∈ s, ¬ W l o) → zmod_polynomial_update a (shift_by_integer_modulus b (A o) (X o)) α =
      zmod_polynomial_update a (A o) α + ((b * binomial_power_matrix a (fun l => lifted_eval 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2)) := by
    intro o h
    have hsum : (∑ l ∈ s, ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) *
        (((A o (α.1, l) + ((b * lifted_eval 𝓔 N (X o) (α.1, l) : ℤ) : ZMod (Q l))).val : ℕ) : ℤ)) =
        (∑ l ∈ s, ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * (((A o (α.1, l)).val : ℕ) : ℤ)) +
        b * ∑ l ∈ s, ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * lifted_eval 𝓔 N (X o) (α.1, l) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := not_not.1 (h l hl)
      rw [hl']
      ring
    simp only [zmod_polynomial_update, shift_by_integer_modulus]
    rw [hsum, expansion_formula_sieve_main_bound]
    push_cast
    ring
  have hW : ∀ l ∈ s, probability_x (W l) ≤ 1 / ρ := by
    intro l _
    have hY : uniform_random_variable (fun o => A o (α.1, l)) := ((indep_pi_iff (E := fun β o => A o β)).1 hA).1 (α.1, l)
    have hI : Indep (fun o => A o (α.1, l)) (fun o => b * lifted_eval 𝓔 N (X o) (α.1, l)) :=
      h_bounds.mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
    have hV : ∀ o, |((b * lifted_eval 𝓔 N (X o) (α.1, l) : ℤ) : ℝ)| ≤ |(b : ℝ)| * pairwise_ord_bounded := by
      intro o; push_cast; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hT _ _) (abs_nonneg _)
    have hw := modular_update_probability.exceptional_set_degree_bound hY hI hV
    have q_pos_3 : (0 : ℝ) < Q l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hQ := last_index_minimizes_Q hρ hF l
    refine hw.trans ?_
    rw [div_le_div_iff₀ q_pos_3 h_delta_bound_3, one_mul]
    linarith
  have hcard : (s.card : ℝ) ≤ m := by
    have h1 : s ⊆ Finset.univ.erase α.2 := fun l hl => by
      simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      exact Finset.mem_erase.2 ⟨ne_of_gt hl, Finset.mem_univ _⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
    exact_mod_cast (by omega : s.card ≤ m)
  calc probability_x (fun o => lift_vec_to_O (fun o => zmod_polynomial_update a (shift_by_integer_modulus b (A o) (X o)) α) o ≠
        lift_vec_to_O (fun o => zmod_polynomial_update a (A o) α +
          ((b * binomial_power_matrix a (fun l => lifted_eval 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (Q α.2))) o)
      ≤ well_typed_assignment.real (⋃ l ∈ s, {o | W l o}) := by
        unfold probability_x
        refine measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)
        simp only [Set.mem_ofPred_eq] at ho
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        by_contra hno
        push Not at hno
        exact ho (by simp only [lift_vec_to_O]; rw [valuation_bound_2 o hno])
    _ ≤ ∑ l ∈ s, well_typed_assignment.real {o | W l o} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ l ∈ s, (1 / ρ) := Finset.sum_le_sum fun l hl => hW l hl
    _ = s.card / ρ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ m / ρ := by gcongr


omit [∀ i, NeZero (Q i)] in
private theorem determines_value (a : ℤ) {B B' : ultrametric_germ_davenport (κ := κ) Q} (α : is_norm_on_R2 κ m)
    (hhi : ∀ l : Fin (m + 1), α.2 < l → B (α.1, l) = B' (α.1, l)) (h : zmod_polynomial_update a B α = zmod_polynomial_update a B' α) :
    B α = B' α := by
  unfold zmod_polynomial_update at h
  have hs := Finset.sum_congr (s₁ := Finset.univ.filter (fun l : Fin (m + 1) => α.2 < l)) rfl
    (f := fun l => ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * ((B (α.1, l)).val : ℤ))
    (g := fun l => ((l : ℕ).choose α.2 : ℤ) * a ^ ((l : ℕ) - α.2) * ((B' (α.1, l)).val : ℤ))
    (fun l hl => by simp only [hhi l (Finset.mem_filter.1 hl).2])
  rw [hs] at h
  exact add_right_cancel h

theorem injective_composed (a b : ℤ) (S : Finset (is_norm_on_R2 κ m)) (x : lifted_state 𝓔 N) :
    Function.Injective fun A : ultrametric_germ_davenport (κ := κ) Q => partial_action_rewrite (zmod_polynomial_update a) (shift_by_integer_modulus (𝓔 := 𝓔) (N := N) b) S A x := by
  intro A A' h
  have hc : ∀ α, partial_action_rewrite (zmod_polynomial_update a) (shift_by_integer_modulus (𝓔 := 𝓔) (N := N) b) S A x α =
      partial_action_rewrite (zmod_polynomial_update a) (shift_by_integer_modulus (𝓔 := 𝓔) (N := N) b) S A' x α := fun α => congrFun h α
  have key : ∀ d : ℕ, ∀ (φ : Fin κ) (l : Fin (m + 1)), m + 1 - d ≤ (l : ℕ) → A (φ, l) = A' (φ, l) := by
    intro d
    induction d with
    | zero => intro φ l hl; exfalso; have := l.2; omega
    | succ d ih =>
      intro φ l hl
      by_cases hl' : m + 1 - d ≤ (l : ℕ)
      · exact ih φ l hl'
      · have hhi : ∀ l' : Fin (m + 1), l < l' → A (φ, l') = A' (φ, l') := fun l' hll' =>
          ih φ l' (by have : (l : ℕ) < l' := hll'; omega)
        have hα := hc (φ, l)
        unfold partial_action_rewrite at hα
        split_ifs at hα with hS
        · have h1 := determines_value (B := shift_by_integer_modulus (𝓔 := 𝓔) (N := N) b A x)
            (B' := shift_by_integer_modulus (𝓔 := 𝓔) (N := N) b A' x) a (φ, l)
            (fun l' hll' => by simp only [shift_by_integer_modulus, hhi l' hll']) hα
          simp only [shift_by_integer_modulus] at h1
          exact add_right_cancel h1
        · exact determines_value a (φ, l) hhi hα
  funext α
  exact key (m + 1) α.1 α.2 (by omega)

theorem injective_sieve_main_bound (b : ℤ) (S : Finset (is_norm_on_R2 κ m)) (x : lifted_state 𝓔 N) :
    Function.Injective fun A : ultrametric_germ_davenport (κ := κ) Q => partial_action_rewrite zmod_tuple_reverse_index (shift_by_integer_modulus (𝓔 := 𝓔) (N := N) b) S A x := by
  intro A A' h
  funext β
  obtain ⟨φ, i⟩ := β
  obtain ⟨j, rfl⟩ : ∃ j, i = Fin.rev j := ⟨Fin.rev i, (Fin.rev_rev i).symm⟩
  have hα := congrFun h (φ, j)
  simp only [partial_action_rewrite, zmod_tuple_reverse_index, shift_by_integer_modulus] at hα
  split_ifs at hα
  · exact add_right_cancel hα
  · exact hα

end spectral_character_approximation.valid_modular_assignment
