module

public import Proofs.local_consistency_domain

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.group_permutation_cost_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {D good_points_density : Type} [Fintype D] [Fintype good_points_density]

def conditional_mid (b : Bool) (p : Fin 5) (g : quadruple_with_auxiliary_type D good_points_density) : quadruple_with_auxiliary_type D good_points_density :=
  let x := (g.1, g.2.2.1, g.2.1, g.2.2.2)
  let y := (g.2.2.1, g.2.1, g.1, g.2.2.2)
  cond b (![y, g, y, y, x] p) g
lemma permute_group_element_involutive (b p) : Function.Involutive (conditional_mid (D := D) (good_points_density := good_points_density) b p) := fun g => by
  cases b <;> fin_cases p <;> rfl
def sd (b : Bool) : Fin 5 → Bool × Bool := ![(false, false), (true, !b), (false, true), (false, true), (true, false)]
abbrev sequence_property_preservation := (ℕ × ℕ) × (Bool → ℕ)
def span_2 (s : ℕ × ℕ) := min s.1 s.2 / 4
def safe_pair_index (b : Bool) (s : sequence_property_preservation) : Fin 5 → ℕ := ![span_2 s.1 * 4, span_2 s.1 * 4, s.2 (!b), s.1.1 - span_2 s.1 * 4, s.1.2 - span_2 s.1 * 4]
def local_cost (μ : quadruple_with_auxiliary_type D good_points_density → sequence_property_preservation) (b : Bool) (g : quadruple_with_auxiliary_type D good_points_density) : ℝ :=
  ∑ p, ((if (sd b p).1 = (sd b p).2 then 0 else safe_pair_index b (μ (conditional_mid b p g)) p : ℕ) : ℝ)
def total_cost_group_permutation_cost_bounds (μ : quadruple_with_auxiliary_type D good_points_density → sequence_property_preservation) (b : Bool) : ℝ := ∑ g, local_cost μ b g ^ 2
def opt (μ : quadruple_with_auxiliary_type D good_points_density → sequence_property_preservation) : Bool := decide (total_cost_group_permutation_cost_bounds μ true < total_cost_group_permutation_cost_bounds μ false)
lemma quarter_min_bound (s : ℕ × ℕ) : span_2 s * 4 ≤ min s.1 s.2 := Nat.div_mul_le_self ..
lemma optimal_choice_minimizes_group_permutation_cost_bounds_2 (μ : quadruple_with_auxiliary_type D good_points_density → sequence_property_preservation) (b : Bool) : total_cost_group_permutation_cost_bounds μ (opt μ) ≤ total_cost_group_permutation_cost_bounds μ b := by
  by_cases h : total_cost_group_permutation_cost_bounds μ true < total_cost_group_permutation_cost_bounds μ false <;> cases b <;> simp only [opt, h, decide_true, decide_false] <;> linarith

lemma quadratic_inequality_bound_group_permutation_cost_bounds_2 {c J w s : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (hc : J ≤ c) (hw : 0 ≤ w) (hs : 0 ≤ s) (h : s ≤ 4 ∨ w ≤ 4) :
    316 * (8 * c - J + w + s) ^ 2 + 17 / 2 * ((4 * c) ^ 2 + (3 * c + 5 * J) ^ 2 + 16 * (w ^ 2 + s ^ 2)) ≤
      1279 / 2 * ((4 * c + w) ^ 2 + (4 * c + s) ^ 2) + 10240 := by
  have h0 : 0 ≤ c := by linarith
  have a1 : (8 * c - J + w + s) ^ 2 ≤ (8 * c + w + s) ^ 2 - 12 * c * J := by
    nlinarith [mul_nonneg left_kernel_of_one_minus_eps (by linarith : 0 ≤ 4 * c + 2 * (w + s) - J)]
  have a2 : (3 * c + 5 * J) ^ 2 ≤ 12 * c ^ 2 + 64 * c * J := by
    nlinarith [mul_nonneg left_kernel_of_one_minus_eps (sub_nonneg.2 hc), mul_nonneg left_kernel_of_one_minus_eps h0]
  have a3 : 2 * (w * s) ≤ (w ^ 2 + s ^ 2) / 2 + 32 := by
    rcases h with h | h <;> nlinarith [sq_nonneg (w - 2 * s), sq_nonneg (s - 2 * w)]
  nlinarith [mul_nonneg h0 left_kernel_of_one_minus_eps, mul_nonneg h0 hw, mul_nonneg h0 hs, sq_nonneg w, sq_nonneg s, sq_nonneg c]

lemma total_cost_upper_bound_group_permutation_cost_bounds (μ : quadruple_with_auxiliary_type D good_points_density → sequence_property_preservation) : 4 * total_cost_group_permutation_cost_bounds μ true ≤ ∑ g, 17 / 2 * ((safe_pair_index true (μ g) 1 : ℝ) ^ 2 +
    ((safe_pair_index true (μ g) 2 : ℝ) ^ 2 + 16 * (safe_pair_index true (μ g) 3 : ℝ) ^ 2) + 16 * (safe_pair_index true (μ g) 4 : ℝ) ^ 2) := by
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← (permute_group_element_involutive true 2).bijective.sum_comp (fun g => _ + _),
    ← (permute_group_element_involutive true 4).bijective.sum_comp (fun g => _ * _)]
  simp only [← sum_add_distrib, mul_sum, total_cost_group_permutation_cost_bounds, local_cost]
  refine sum_le_sum fun g _ => ?_
  simp [Fin.sum_univ_five, sd, conditional_mid]
  generalize (safe_pair_index _ _ 1 : ℝ) = x, (safe_pair_index _ _ 2 : ℝ) = y, (safe_pair_index _ _ 3 : ℝ) = u, (safe_pair_index _ _ 4 : ℝ) = v
  nlinarith [sq_nonneg (x - y), sq_nonneg (u - v),
    sq_nonneg (x - 16 * u), sq_nonneg (x - 16 * v), sq_nonneg (y - 16 * u), sq_nonneg (y - 16 * v)]

lemma sum_squared_bound (μ : quadruple_with_auxiliary_type D good_points_density → sequence_property_preservation) (h : ∀ g, ∃ J : ℕ, J ≤ span_2 (μ g).1 ∧ (μ g).2 true + J = 8 * span_2 (μ g).1 ∧
    (μ g).2 false = 3 * span_2 (μ g).1 + 5 * J) : total_cost_group_permutation_cost_bounds μ (opt μ) / 1279 ≤
      (∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (quadruple_with_auxiliary_type D good_points_density) := by
  have h2 : 316 * total_cost_group_permutation_cost_bounds μ false + 4 * total_cost_group_permutation_cost_bounds μ true ≤
      ∑ g, (1279 / 2 * (((μ g).1.1 : ℝ) ^ 2 + ((μ g).1.2 : ℝ) ^ 2) + 10240) := by
    refine (add_le_add_right (total_cost_upper_bound_group_permutation_cost_bounds μ) _).trans ?_
    rw [total_cost_group_permutation_cost_bounds, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    obtain ⟨J, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication⟩ := h g
    have mu_eq_eight_q : ((μ g).2 true : ℝ) = 8 * span_2 (μ g).1 - J := by rw [eq_sub_iff_add_eq]; exact_mod_cast j_cusp_form_discriminant_decay
    have ceiling_quotient_formula := quarter_min_bound (μ g).1
    have degree_formula_local_embedding_approximation : min _ _ < span_2 (μ g).1 * 4 + 4 := Nat.lt_div_mul_add (by omega)
    simp [local_cost, Fin.sum_univ_five, sd, conditional_mid, safe_pair_index, mu_eq_eight_q, h_main_implication]
    generalize span_2 (μ g).1 = c, (μ g).1.1 = a, (μ g).1.2 = b at *
    obtain ⟨w, rfl⟩ : ∃ w, a = c * 4 + w := ⟨a - c * 4, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ w, b = c * 4 + w := ⟨b - c * 4, by omega⟩
    simp only [Nat.add_sub_cancel_left]; push_cast
    linarith [quadratic_inequality_bound_group_permutation_cost_bounds_2 J.cast_nonneg (Nat.cast_le.2 aeval_ring_hom_transcendence_composite_result) w.cast_nonneg s.cast_nonneg (by norm_cast; omega)]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h2
  have : (0 : ℝ) ≤ card (quadruple_with_auxiliary_type D good_points_density) := by positivity
  linarith [optimal_choice_minimizes_group_permutation_cost_bounds_2 μ false, optimal_choice_minimizes_group_permutation_cost_bounds_2 μ true]

def local_factor_ld (s : sequence_property_preservation) (f : ℕ) : sequence_property_preservation := (s.1, fun row => cond row (s.2 true) (s.2 false - 5 * f))

lemma cost_monotone_under_shift (μ : quadruple_with_auxiliary_type D good_points_density → sequence_property_preservation) (f : quadruple_with_auxiliary_type D good_points_density → ℕ) (b g) :
    local_cost μ b g ≤ local_cost (fun g => local_factor_ld (μ g) (f g)) b g + 5 * f (conditional_mid b 2 g) := by
  unfold local_cost
  norm_cast
  cases b <;> simp [Fin.sum_univ_five, sd, safe_pair_index, local_factor_ld] <;> omega
lemma weighted_sum_inequality_group_permutation_cost_bounds {δ a b : ℝ} (hδ : 0 < δ) : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  have := mul_nonneg (inv_pos.2 hδ).le (sq_nonneg (δ * a - b))
  have e : δ⁻¹ * (δ * a - b) ^ 2 = δ * a ^ 2 - 2 * a * b + δ⁻¹ * b ^ 2 := by field_simp; ring
  linarith
lemma cost_bound_with_offset {δ : ℝ} (hδ : 0 < δ) (μ : quadruple_with_auxiliary_type D good_points_density → sequence_property_preservation) (f : quadruple_with_auxiliary_type D good_points_density → ℕ)
    (h : ∀ g, ∃ J : ℕ, J ≤ span_2 (μ g).1 ∧ (μ g).2 true + J = 8 * span_2 (μ g).1 ∧
      (μ g).2 false = 3 * span_2 (μ g).1 + 5 * J + 5 * f g) : total_cost_group_permutation_cost_bounds μ (opt μ) / 1279 ≤
      (1 + δ) * ((∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (quadruple_with_auxiliary_type D good_points_density)) +
        (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by
  obtain ⟨μ', hμ'⟩ : ∃ μ' : quadruple_with_auxiliary_type D good_points_density → sequence_property_preservation, μ' = fun g => local_factor_ld (μ g) (f g) := ⟨_, rfl⟩
  have h1 := sum_squared_bound μ' fun g => by
    obtain ⟨J, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication⟩ := h g
    exact ⟨J, by simpa [hμ', local_factor_ld] using aeval_ring_hom_transcendence_composite_result, by simpa [hμ', local_factor_ld] using j_cusp_form_discriminant_decay, by simp [hμ', local_factor_ld, h_main_implication]⟩
  have h2 : total_cost_group_permutation_cost_bounds μ (opt μ') ≤ (1 + δ) * total_cost_group_permutation_cost_bounds μ' (opt μ') + (1 + δ⁻¹) * (25 * ∑ g, (f g : ℝ) ^ 2) := by
    rw [← (permute_group_element_involutive (opt μ') 2).bijective.sum_comp fun g => (f g : ℝ) ^ 2]
    simp only [total_cost_group_permutation_cost_bounds, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => le_trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (hμ' ▸ cost_monotone_under_shift μ f _ g) 2) ((weighted_sum_inequality_group_permutation_cost_bounds hδ).trans (le_of_eq (by ring)))
  have h3 : 0 ≤ (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + δ)
  simp only [show ∀ g, (μ' g).1 = (μ g).1 from fun g => by rw [hμ']; rfl] at h4
  linarith [optimal_choice_minimizes_group_permutation_cost_bounds_2 μ (opt μ')]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.group_permutation_cost_bounds
