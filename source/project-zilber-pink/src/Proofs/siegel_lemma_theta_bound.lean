import Proofs.norm_split_lower_bound
import Proofs.gaussian_sum_bounds_2

set_option autoImplicit false

noncomputable section
namespace number_field_height_bounds
open bounded_height_framework.gaussian_theta_transformations Matrix Complex matrix_quadratic_form_bounds theta_series_lie_algebra theta_series_lie_algebra.B

def genus_discriminant_bound (g D : ℕ) : ℕ := 1 + 4 * g * D ^ 2 + 4 * 3 ^ (g + 16 * g * D ^ 2) * D ^ 2
def exponential_growth_factor (g D : ℕ) : ℕ := (6 * D ^ 2) ^ g + 4 * (g * D) + 1
def norm_decay_condition_definition (g M : ℕ) (c C : ℝ) : Prop := ∀ τ : triplet_structure g, hermite_reduction_conditions c τ → ∀ y,
  Real.exp (-(C * (1 + sum_of_diagonal_imaginary_parts τ))) ≤ ‖box_sum_over_finite_set M τ y‖ ∧ ‖box_sum_over_finite_set M τ y‖ ≤ C

theorem term_norm_identity {g : ℕ} (τ : triplet_structure g) (b u : Fin g → ℝ) :
    ‖gaussian_exponential_summand τ (fun j => (b j : ℂ)) u‖ = Real.exp (-(Real.pi * (u ⬝ᵥ τ.map im *ᵥ u))) := by
  have h1 : ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)).im = u ⬝ᵥ τ.map im *ᵥ u := by
    simp [dotProduct, mulVec, im_sum, Finset.mul_sum]
  have h2 : ((fun j => (u j : ℂ)) ⬝ᵥ fun j => (b j : ℂ)).im = 0 := by simp [dotProduct, im_sum]
  rw [gaussian_exponential_summand, norm_exp, ← h1]
  simp [h2]

theorem moment_bound_simplified {g D : ℕ} (hD : 0 < D) {τ : triplet_structure g} (hτ : hermite_reduction_conditions (1 / D) τ) (a b : Fin g → ℝ) :
    ‖shifted_lattice_sum 0 τ a fun j => (b j : ℂ)‖ ≤ (6 * (D : ℝ) ^ 2) ^ g := by
  rw [show a = fun j => Int.fract (a j) + (⌊a j⌋ : ℤ) from funext fun j => (Int.fract_add_floor _).symm,
    integer_shift_first_arg, shifted_lattice_sum]
  have c0 : (0 : ℝ) < 1 / D := by positivity
  have k := gaussian_sum_bounds.gaussian_sum_alternative_bound (g := g) hD (a := Real.pi * (1 / (D : ℝ)) ^ 2) (α := fun j => Int.fract (a j))
    (by have : 0 ≤ Real.pi * (1 / (D : ℝ)) ^ 2 := by positivity
        linarith) (fun _ => Int.fract_nonneg _) fun _ => (Int.fract_lt_one _).le
  refine (tsum_of_norm_bounded (summable_of_sum_le (fun _ => (Real.exp_pos _).le) k).hasSum fun n => ?_).trans
    (tsum_le_of_sum_le' (by positivity) k)
  rw [multiset_product_of_reals, Multiset.map_zero, Multiset.prod_zero, one_mul, term_norm_identity, Real.exp_le_exp, neg_le_neg_iff,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (hτ.2.2.2.1 _)) Real.pi_pos.le
  rw [sq, mul_assoc, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hτ.2.1 i) (sq_nonneg _)) c0.le

theorem main_siegel_lemma {g D M : ℕ} {C : ℝ} (hD : 0 < D) (hd : genus_discriminant_bound g D ≤ M) (hC : (exponential_growth_factor g D : ℝ) ≤ C) :
    norm_decay_condition_definition g M (1 / D) C := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hc : (0 : ℝ) < 1 / D := by positivity
  have hdc_2 : 1 / (D : ℝ) ≤ 1 / D := le_rfl
  have hM : 0 < M := lt_of_lt_of_le (by unfold genus_discriminant_bound; positivity) hd
  rw [exponential_growth_factor] at hC
  push_cast at hC
  have p1 : (0 : ℝ) ≤ (6 * (D : ℝ) ^ 2) ^ g := by positivity
  have p2 : (0 : ℝ) ≤ g * D := by positivity
  have h0 : (6 * (D : ℝ) ^ 2) ^ g ≤ C := by linarith
  have h5 : Real.pi * (g * D) + 1 ≤ C := by nlinarith [Real.pi_lt_four]
  have hR := rational_simplified_lattice_bound (g := g) hD hd
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hp : 0 ≤ Real.pi * (g * D) := by positivity
  refine fun τ ⟨hτ, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ y => ⟨?_, ?_⟩
  · have hY : ∀ i, 0 ≤ (τ i i).im := fun i => hc.le.trans (r1 i)
    have det_map_eq : ∀ i j, 1 / (D : ℝ) * |(τ i j).im| ≤ (τ i i).im := fun i j =>
      (mul_le_mul_of_nonneg_right hdc_2 (abs_nonneg _)).trans (r2 i j)
    choose a p hk using fun j => extended_scheme_height_properties.int_mod_decomposition hM ⌊-(M * y (.inr j))⌋
    let u : Fin g → ℝ := fun j => -y (.inr j) - (⌊-(M * y (.inr j))⌋ : ℝ) / M
    have hu : ∀ j, |(M : ℝ) * u j| ≤ 1 := fun j => by
      have e : (M : ℝ) * u j = Int.fract (-(M * y (.inr j))) := by simp only [u, Int.fract]; field_simp
      rw [e, abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le
    have hu' : ∀ j, |u j| ≤ 1 := fun j => by
      have := hu j
      rw [abs_mul, abs_of_nonneg (by linarith)] at this
      nlinarith [abs_nonneg (u j)]
    have h1 := hR τ ⟨hτ, fun x => (mul_le_mul_of_nonneg_right hdc_2
      (Finset.sum_nonneg fun i _ => mul_nonneg (hY i) (sq_nonneg _))).trans (minimum_exponential_sum_implies_zero_derivative x), fun j => hdc_2.trans (r1 j), det_map_eq⟩
      u (fun j => y (.inl j)) hu
    have h2 : ‖scaled_lattice_sum 0 M τ u fun j => (y (.inl j) : ℂ)‖ ≤ ‖box_sum_over_finite_set M τ y‖ := by
      rw [multiset_sum_exp_shift_identity 0 hM hτ, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
        inv_mul_le_iff₀ (by positivity)]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖box_sum_over_finite_set M τ y‖ fun b _ => ?_).trans (by simp))
      refine le_trans (le_of_eq ?_) (norm_le_pi_norm (box_sum_over_finite_set M τ y) (Sum.elim b a))
      have e1 : (fun j => -((((Sum.elim b a : separating_model_data g M) (.inr j) : ℕ) : ℝ) / M + y (.inr j))) = fun j => u j + p j := by
        funext j
        have : (⌊-(M * y (.inr j))⌋ : ℝ) = (a j : ℕ) + M * p j := by exact_mod_cast hk j
        simp only [u, this, Sum.elim_inr]
        field_simp; ring
      have e2 : ‖exp (-(2 * Real.pi * I * ∑ j, (u j : ℂ) * ((b j : ℕ) : ℂ) / M))‖ = 1 := by
        have := exp_norm_one (-∑ j, u j * ((b j : ℕ) : ℝ) / M)
        rw [ex] at this
        push_cast at this
        rwa [mul_neg] at this
      rw [norm_identity_split_real_complex, e1, integer_shift_first_arg, norm_mul, e2, one_mul]
      congr 2
      funext j
      simp [add_comm]
    have h3 : ‖gaussian_exponential_summand τ 0 u‖ = Real.exp (-(Real.pi * ∑ i, ∑ j, u i * ((τ i j).im * u j))) := by
      have : ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)).im = ∑ i, ∑ j, u i * ((τ i j).im * u j) := by
        simp [dotProduct, mulVec, im_sum, Finset.mul_sum]
      rw [gaussian_exponential_summand, norm_exp, ← this]
      simp
    have h4 : ∑ i, ∑ j, u i * ((τ i j).im * u j) ≤ g * D * sum_of_diagonal_imaginary_parts τ := by
      rw [sum_of_diagonal_imaginary_parts, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => (Finset.sum_le_card_nsmul _ _ (D * (τ i i).im) fun j _ => ?_).trans
        (by simp [mul_assoc])
      have k := det_map_eq i j
      rw [one_div, inv_mul_le_iff₀ hD'] at k
      refine (le_abs_self _).trans (le_trans ?_ k)
      rw [abs_mul, abs_mul]
      exact (mul_le_of_le_one_left (by positivity) (hu' i)).trans (mul_le_of_le_one_right (abs_nonneg _) (hu' j))
    have ht : 0 ≤ sum_of_diagonal_imaginary_parts τ := Finset.sum_nonneg fun i _ => hY i
    refine le_trans ?_ (h1.trans h2)
    have reduction_coordinate_height_dichotomy : Real.exp (-(C * (1 + sum_of_diagonal_imaginary_parts τ))) ≤ ‖gaussian_exponential_summand τ 0 u‖ * Real.exp (-1) := by
      rw [h3, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left h4 Real.pi_pos.le, mul_le_mul_of_nonneg_right h5 ht]
    nlinarith [Real.exp_neg_one_lt_d9, norm_nonneg (gaussian_exponential_summand τ 0 u)]
  · refine (pi_norm_le_iff_of_nonneg (le_trans (by positivity) h0)).2 fun k => ?_
    rw [norm_identity_split_real_complex]
    exact (moment_bound_simplified hD ⟨hτ, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ _ _).trans h0

end number_field_height_bounds
