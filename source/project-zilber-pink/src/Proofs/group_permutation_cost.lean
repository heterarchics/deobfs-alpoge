module

public import Proofs.local_consistency_domain

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.germ_abbrev
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {D automorphic_data_structure_automorphic_equivariance_bounds : Type} [Fintype D] [Fintype automorphic_data_structure_automorphic_equivariance_bounds]

def conditional_mid (b : Bool) (p : Fin 5) (g : hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) : hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds :=
  let x := (g.1, g.2.2.1, g.2.1, g.2.2.2)
  let y := (g.2.2.1, g.2.1, g.1, g.2.2.2)
  cond b (![y, g, y, y, x] p) g
lemma is_involutive (b p) : Function.Involutive (conditional_mid (D := D) (automorphic_data_structure_automorphic_equivariance_bounds := automorphic_data_structure_automorphic_equivariance_bounds) b p) := by
  intro g; cases b <;> fin_cases p <;> rfl
def sd (b : Bool) : Fin 5 → Bool × Bool :=
  ![(false, false), (true, !b), (false, true), (false, true), (true, false)]
abbrev is_homomorphism_on := (ℕ × ℕ) × (Bool → ℕ)
def quarter_min (s : ℕ × ℕ) := min s.1 s.2 / 4
def closure_implies_universe_membership (b : Bool) (s : is_homomorphism_on) : Fin 5 → ℕ :=
  ![quarter_min s.1 * 4, quarter_min s.1 * 4, s.2 (!b), s.1.1 - quarter_min s.1 * 4, s.1.2 - quarter_min s.1 * 4]
def local_cost (μ : hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds → is_homomorphism_on) (b : Bool) (g : hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) : ℝ :=
  ∑ p, ((if (sd b p).1 = (sd b p).2 then 0 else closure_implies_universe_membership b (μ (conditional_mid b p g)) p : ℕ) : ℝ)
def score_function (μ : hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds → is_homomorphism_on) (b : Bool) : ℝ := ∑ g, local_cost μ b g ^ 2
def opt (μ : hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds → is_homomorphism_on) : Bool := decide (score_function μ true < score_function μ false)
lemma times_four_le_min (s : ℕ × ℕ) : quarter_min s * 4 ≤ min s.1 s.2 := by
  exact Nat.div_mul_le_self _ _
lemma optimal_choice_minimizes_group_permutation_cost_bounds_3 (μ : hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds → is_homomorphism_on) (b : Bool) : score_function μ (opt μ) ≤ score_function μ b := by
  by_cases h : score_function μ true < score_function μ false <;> cases b <;> simp [opt, h] <;> linarith
lemma quadratic_inequality_bound_group_permutation_cost_bounds_3 {c J w s : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (hc : J ≤ c) (hw : 0 ≤ w) (hs : 0 ≤ s) (h : s ≤ 4 ∨ w ≤ 4) :
    316 * (8 * c - J + w + s) ^ 2 +
      17 / 2 * ((4 * c) ^ 2 + (3 * c + 5 * J) ^ 2 + 16 * (w ^ 2 + s ^ 2)) ≤
      1279 / 2 * ((4 * c + w) ^ 2 + (4 * c + s) ^ 2) + 10240 := by
  rcases h with h | h <;>
    nlinarith [mul_nonneg left_kernel_of_one_minus_eps (sub_nonneg.2 hc), mul_nonneg left_kernel_of_one_minus_eps hw, mul_nonneg left_kernel_of_one_minus_eps hs,
    mul_nonneg (left_kernel_of_one_minus_eps.trans hc) left_kernel_of_one_minus_eps, mul_nonneg (left_kernel_of_one_minus_eps.trans hc) hw, mul_nonneg (left_kernel_of_one_minus_eps.trans hc) hs,
    mul_nonneg (sub_nonneg.2 h) hw, mul_nonneg (sub_nonneg.2 h) hs, sq_nonneg (w - 8),
    sq_nonneg (s - 8),
    sq_nonneg c, sq_nonneg w, sq_nonneg s]
lemma bounded_by_sum_of_squares (μ : hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds → is_homomorphism_on) :
    4 * score_function μ true ≤ ∑ g, 17 / 2 * ((closure_implies_universe_membership true (μ g) 1 : ℝ) ^ 2 +
      ((closure_implies_universe_membership true (μ g) 2 : ℝ) ^ 2 + 16 * (closure_implies_universe_membership true (μ g) 3 : ℝ) ^ 2) +
      16 * (closure_implies_universe_membership true (μ g) 4 : ℝ) ^ 2) := by
  have cs (a b c d x : ℝ) (h : x = a + b + c + d) :
      4 * x ^ 2 ≤ 17 / 2 * (a ^ 2 + b ^ 2 + 16 * c ^ 2 + 16 * d ^ 2) := by
    subst h
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - 16 * c), sq_nonneg (a - 16 * d),
      sq_nonneg (b - 16 * c), sq_nonneg (b - 16 * d), sq_nonneg (c - d)]
  rw [score_function, Finset.mul_sum]
  refine (Finset.sum_le_sum fun g _ => cs (closure_implies_universe_membership true (μ g) 1) (closure_implies_universe_membership true (μ (conditional_mid true 2 g)) 2)
    (closure_implies_universe_membership true (μ (conditional_mid true 3 g)) 3) (closure_implies_universe_membership true (μ (conditional_mid true 4 g)) 4) _ ?_).trans_eq ?_
  · simp [local_cost, Fin.sum_univ_five, sd, conditional_mid]
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc,
      fun p => (is_involutive (D := D) (automorphic_data_structure_automorphic_equivariance_bounds := automorphic_data_structure_automorphic_equivariance_bounds) true p).bijective.sum_comp
        fun g => (closure_implies_universe_membership true (μ g) p : ℝ) ^ 2]
lemma optimal_upper_bound (μ : hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds → is_homomorphism_on)
    (h : ∀ g, ∃ J : ℕ, J ≤ quarter_min (μ g).1 ∧ (μ g).2 true + J = 8 * quarter_min (μ g).1 ∧
    (μ g).2 false = 3 * quarter_min (μ g).1 + 5 * J) : score_function μ (opt μ) / 1279 ≤
      (∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) := by
  have matrix_left_inverse : 316 * score_function μ false + 4 * score_function μ true ≤
      ∑ g, (1279 / 2 * (((μ g).1.1 : ℝ) ^ 2 + ((μ g).1.2 : ℝ) ^ 2) + 10240) := by
    refine (add_le_add le_rfl (bounded_by_sum_of_squares μ)).trans ?_
    rw [score_function, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    obtain ⟨J, left_kernel_of_one_minus_eps, h1, h2⟩ := h g
    have := quadratic_inequality_bound_group_permutation_cost_bounds_3 (c := quarter_min (μ g).1) (J := J) (w := ((μ g).1.1 - quarter_min (μ g).1 * 4 : ℕ))
      (s := ((μ g).1.2 - quarter_min (μ g).1 * 4 : ℕ)) (by positivity) (by exact_mod_cast left_kernel_of_one_minus_eps) (by positivity)
      (by positivity) (by unfold quarter_min; norm_cast; omega)
    simp [local_cost, Fin.sum_univ_five, sd, closure_implies_universe_membership, conditional_mid, h2, show (μ g).2 true = 8 * quarter_min (μ g).1 - J by omega,
      Nat.cast_sub (by omega : J ≤ 8 * quarter_min (μ g).1),
      Nat.cast_sub ((times_four_le_min (μ g).1).trans (min_le_left _ _)),
      Nat.cast_sub ((times_four_le_min (μ g).1).trans (min_le_right _ _))] at this ⊢
    linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at matrix_left_inverse
  linarith [optimal_choice_minimizes_group_permutation_cost_bounds_3 μ true, optimal_choice_minimizes_group_permutation_cost_bounds_3 μ false, (by positivity : (0 : ℝ) ≤ card (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds))]
def local_factor_ld (s : is_homomorphism_on) (f : ℕ) : is_homomorphism_on := (s.1, fun row => cond row (s.2 true) (s.2 false - 5 * f))

lemma triangle_inequality_group_permutation_cost_bounds (μ : hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds → is_homomorphism_on) (f : hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds → ℕ) (b g) :
    local_cost μ b g ≤ local_cost (fun g => local_factor_ld (μ g) (f g)) b g + 5 * f (conditional_mid b 2 g) := by
  unfold local_cost
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  norm_cast
  cases b <;> simp [Fin.sum_univ_five, sd, closure_implies_universe_membership, local_factor_ld] <;> omega
lemma weighted_amgm_inequality {δ a b : ℝ} (hδ : 0 < δ) : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  nlinarith [mul_nonneg (inv_pos.2 hδ).le (sq_nonneg (δ * a - b)), (by
    linear_combination (δ * a ^ 2 - 2 * a * b) * inv_mul_cancel₀ hδ.ne' :
      δ⁻¹ * (δ * a - b) ^ 2 = δ * a ^ 2 - 2 * a * b + δ⁻¹ * b ^ 2)]
lemma approximation_ratio_bound_group_permutation_cost_bounds {δ : ℝ} (hδ : 0 < δ) (μ : hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds → is_homomorphism_on) (f : hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds → ℕ)
    (h : ∀ g, ∃ J : ℕ, J ≤ quarter_min (μ g).1 ∧ (μ g).2 true + J = 8 * quarter_min (μ g).1 ∧
      (μ g).2 false = 3 * quarter_min (μ g).1 + 5 * J + 5 * f g) : score_function μ (opt μ) / 1279 ≤
      (1 + δ) * ((∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds)) +
        (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by
  have matrix_right_inverse := optimal_upper_bound (fun g => local_factor_ld (μ g) (f g)) fun g => by
    obtain ⟨J, h1, h2, h3⟩ := h g
    exact ⟨J, h1, h2, by simp only [local_factor_ld, cond_false]; omega⟩
  have matrix_left_inverse := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => (pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (triangle_inequality_group_permutation_cost_bounds μ f (opt fun g => local_factor_ld (μ g) (f g)) g) 2).trans
    (weighted_amgm_inequality hδ)
  have unit_shift_lemma := optimal_choice_minimizes_group_permutation_cost_bounds_3 μ (opt fun g => local_factor_ld (μ g) (f g))
  simp only [score_function, local_factor_ld, Finset.sum_add_distrib, ← Finset.mul_sum, mul_pow,
    fun b => (is_involutive (D := D) (automorphic_data_structure_automorphic_equivariance_bounds := automorphic_data_structure_automorphic_equivariance_bounds) b 2).bijective.sum_comp fun g => (f g : ℝ) ^ 2]
    at matrix_right_inverse matrix_left_inverse unit_shift_lemma ⊢
  nlinarith [matrix_left_inverse, mul_le_mul_of_nonneg_left matrix_right_inverse (by linarith : (0 : ℝ) ≤ 1 + δ),
    mul_nonneg (by linarith [inv_pos.2 hδ] : (0 : ℝ) ≤ 1 + δ⁻¹)
      (by positivity : (0 : ℝ) ≤ ∑ g, (f g : ℝ) ^ 2)]
end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.germ_abbrev
