module

public import Proofs.lipschitz_sieve_bounds
public import Proofs.cone_construction_error_bound
public import Proofs.upper_triangular_shear
import Proofs.large_sieve_inequality
import Proofs.cone_update_independence
import Proofs.prime_integral_sieve
import Proofs.cone_module_rational_approx

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.tower_evaluation_and_smoothed_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

variable (w : main_construction_data_additive_combinatorics_sieve) {ω : prime_weight_structure} {n : ℕ} {T poly_bounded_at lo hi h_lo_nonneg τ tau_val ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → saturation_set → ℤ) (c : Fin k → ℤ) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k)

private theorem matrix_cast_to_field {K : Type} [Field K] (t : Matrix (Fin 2) (Fin 2) ℤ) (i l : Fin 2) :
    matrix_map_int_to_ring K t i l = (t i l : K) := by
  simp [matrix_map_int_to_ring]

private def upper_triangular_unipotent_matrix_tower_evaluation_and_smoothed_bounds (u : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -u; 0, 1]

private def construct_bounded_matrix_family (w : main_construction_data_additive_combinatorics_sieve) {k : ℕ} (c : Fin k → ℤ) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k)
    (hg : ∀ v, D.g v = foldr_update (c v)) (hfin : ∀ v, w.A.finite_step_range_condition (D.z v)) : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family w.A k where
  tomatrix_step_function_data_structure := D
  parameterized_level_map v := upper_triangular_unipotent_matrix_tower_evaluation_and_smoothed_bounds (c v)
  cast v := by
    rw [hg v]
    ext i l
    rw [matrix_cast_to_field]
    fin_cases i <;> fin_cases l <;> simp [upper_triangular_unipotent_matrix_tower_evaluation_and_smoothed_bounds, foldr_update]
  one v := by simp [upper_triangular_unipotent_matrix_tower_evaluation_and_smoothed_bounds, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((c v).natAbs + 1)
  bound v := by
    refine le_trans (Finset.sup_le fun q _ => ?_)
      (Finset.single_le_sum (f := fun v => (c v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    rcases q with ⟨i, l⟩
    fin_cases i <;> fin_cases l <;> simp [upper_triangular_unipotent_matrix_tower_evaluation_and_smoothed_bounds]

private theorem measure_bound_for_matrix_family (w : main_construction_data_additive_combinatorics_sieve) {ω : prime_weight_structure} {k : ℕ} (c : Fin k → ℤ) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k)
    (hg : ∀ v, D.g v = foldr_update (c v)) (hfin : ∀ v, w.A.finite_step_range_condition (D.z v)) {T R B : ℝ} (hT : 100 ≤ T)
    (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (nonvanishing_log_representation : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    2 * field_energy_function w.d (construct_bounded_matrix_family w c D hg hfin) / ω.Λ ≤ 1 / 4 := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have transition_matrix_existence : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have h_x_lower_bound_2 : 500 ≤ X := by rw [hX]; nlinarith only [transition_matrix_existence, hS]
  have h_exp_le_x : ∀ y : ℝ, 0 ≤ y → y ≤ R + B + T + 100 → (k : ℝ) * y ≤ X := fun y hy0 hy => by
    rw [hX]
    exact mul_le_mul (by linarith only) hy hy0 (by linarith only [hS])
  have mul_support_subset : T ≤ X := by
    have := h_exp_le_x T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, transition_matrix_existence, hT]
  have k_le_x_pow_nine : (k : ℝ) ≤ X := by
    have := h_exp_le_x 1 zero_le_one (by linarith only [hS]); linarith only [this]
  have h_rank_sum_ne_zero : (0 : ℝ) ≤ (D.is_real_vector : ℝ) := Nat.cast_nonneg _
  have h_matrix_eq : (D.is_real_vector : ℝ) ≤ X := by
    have h1 : (D.is_real_vector : ℝ) ≤ k * R := by
      unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector
      push_cast
      calc ∑ v, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    exact h1.trans (h_exp_le_x R (by linarith only [hR1]) (by linarith only [hB0, hT]))
  have h_sum_nonneg_6 : 0 ≤ ∑ v, w.d.D (D.z v) := Finset.sum_nonneg fun v _ => w.d.D_nonneg_witness_weighted_valuation (hfin v)
  have h_weighted_bound_5 : ∑ v, w.d.D (D.z v) ≤ X := by
    have h1 : ∑ v, w.d.D (D.z v) ≤ k * B := by
      calc ∑ v, w.d.D (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    exact h1.trans (h_exp_le_x B hB0 (by linarith only [hR1, hT]))
  have one_le_h : (1 : ℝ) ≤ ((construct_bounded_matrix_family w c D hg hfin).H : ℝ) := by
    have : 1 ≤ (construct_bounded_matrix_family w c D hg hfin).H :=
      le_trans (by omega) (Finset.single_le_sum (f := fun v => (c v).natAbs + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
    exact_mod_cast this
  have height_bound : ((construct_bounded_matrix_family w c D hg hfin).H : ℝ) ≤ k * Real.exp (T ^ 2) := by
    show (((∑ v, ((c v).natAbs + 1) : ℕ)) : ℝ) ≤ _
    push_cast
    calc ∑ v, (((c v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => by
          have h1 : (0 : ℝ) < 1 + |(c v : ℝ)| := by positivity
          have h2 := (Real.log_le_iff_le_exp h1).1 (nonvanishing_log_representation v)
          rw [Nat.cast_natAbs, Int.cast_abs]
          linarith only [h2]
      _ = k * Real.exp (T ^ 2) := by simp
  have log_bound_10 : Real.log ((construct_bounded_matrix_family w c D hg hfin).H : ℝ) ≤ X + X ^ 2 := by
    have h1 := Real.log_le_log (by linarith only [one_le_h]) height_bound
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) mul_support_subset 2
    linarith only [h1, h2, h3, k_le_x_pow_nine]
  have h_indicator_sum : Real.log (2 * ((construct_bounded_matrix_family w c D hg hfin).H : ℝ) * (D.is_real_vector : ℝ)) ≤ 2 * X ^ 2 := by
    rcases eq_or_lt_of_le h_rank_sum_ne_zero with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      positivity
    · rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) (by linarith only [one_le_h])]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 := Real.log_le_sub_one_of_pos h0
      nlinarith only [h2, h3, log_bound_10, h_matrix_eq, h_x_lower_bound_2]
  have hE : field_energy_function w.d (construct_bounded_matrix_family w c D hg hfin) = 2 * (D.is_real_vector : ℝ) * (∑ v, w.d.D (D.z v) +
      2000 * (D.is_real_vector : ℝ) ^ 2 * Real.log (2 * ((construct_bounded_matrix_family w c D hg hfin).H : ℝ) * (D.is_real_vector : ℝ))) := rfl
  have h_log_height_nonneg_3 : 0 ≤ X := by linarith only [h_x_lower_bound_2]
  have hA : (D.is_real_vector : ℝ) ^ 2 * Real.log (2 * ((construct_bounded_matrix_family w c D hg hfin).H : ℝ) * (D.is_real_vector : ℝ)) ≤
      X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left h_indicator_sum (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_rank_sum_ne_zero h_matrix_eq 2) (by positivity))
  have hI : ∑ v, w.d.D (D.z v) + 2000 * (D.is_real_vector : ℝ) ^ 2 *
      Real.log (2 * ((construct_bounded_matrix_family w c D hg hfin).H : ℝ) * (D.is_real_vector : ℝ)) ≤ X + 4000 * X ^ 4 := by
    nlinarith only [hA, h_weighted_bound_5]
  have hB1 : field_energy_function w.d (construct_bounded_matrix_family w c D hg hfin) ≤ 2 * X * (X + 4000 * X ^ 4) := by
    rw [hE]
    have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ 2 * (D.is_real_vector : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (D.is_real_vector : ℝ) ≤ 2 * X by linarith only [h_matrix_eq])
      (show 0 ≤ X + 4000 * X ^ 4 by positivity)
    linarith only [h1, h2]
  have h_iterate_le_3 : 16 * X ^ 2 + 64000 * X ^ 5 ≤ X ^ 7 := by
    have h5 : 0 ≤ X ^ 5 := by positivity
    have h2 : 64016 ≤ X ^ 2 := by nlinarith only [h_x_lower_bound_2]
    have linear_bound_sq : X ^ 2 ≤ X ^ 5 := pow_le_pow_right₀ (by linarith only [h_x_lower_bound_2]) (by norm_num)
    have e : X ^ 7 = X ^ 2 * X ^ 5 := by ring
    have h3 := mul_le_mul_of_nonneg_right h2 h5
    rw [e]
    linarith only [h3, linear_bound_sq, h5]
  have h_pow_le_pow_21 : X ^ 7 ≤ X ^ 80 := pow_le_pow_right₀ (by linarith only [h_x_lower_bound_2]) (by norm_num)
  rw [div_le_iff₀ ω.h_lambda_positive]
  linarith only [hB1, h_iterate_le_3, h_pow_le_pow_21, hΛ]

theorem main_counting_bound_tower_evaluation_and_smoothed_bounds (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, decreasing_truncated_sequence_prop n (b α))
    (homogeneous_approx_bound : 100 ≤ poly_bounded_at) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ poly_bounded_at) (he₁ : e₁ ≤ poly_bounded_at)
    (approx_bound : poly_bounded_at ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_lo_nonneg)
    (prime_lower_bound : ∀ P ∈ ω.S, h_lo_nonneg ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (sieve_nonzero_cond : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ poly_bounded_at) (hV : ∀ α, Loc (V α))
    (evasion_condition : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V)
    (hτ : 0 ≤ τ) (tau_le_bound : τ ≤ tau_val) (h_bound_11 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * tau_val ≤ 1 / 2)
    (hc : Function.Injective c) (nonvanishing_log_representation : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (injective_mod_p : ω.weight_exception_sum_bound ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = foldr_update (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.finite_step_range_condition (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (almost_every : ∀ v, ω.weight_exception_sum_bound ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V →
      dist (w.A.field_map P (D.z v)) (w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    (k : ℝ) ^ 2 * sum_additive_combinatorics_sieve_2 n b - 2 * k * integrated_difference_real n (b none) (b (some (.inr j))) -
        (error_term_bound_additive_combinatorics_sieve poly_bounded_at T tau_val (Fintype.card (Option (σ₀ ⊕ σ₁))) k +
          100 * k ^ 2 * (e₁ + 3) * poly_bounded_at * T + 10 * poly_bounded_at ^ 2 * T + 1) ≤ p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2 := by
  classical
  have transition_matrix_existence : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h_lambda_pos := ω.h_lambda_positive
  have hB0 : 0 ≤ B := le_trans (w.d.D_nonneg_witness_weighted_valuation (hfin ⟨0, by omega⟩)) (hD _)
  set E := construct_bounded_matrix_family w c D hg hfin with h_e_def_2
  have h_extra_36 : 2 * field_energy_function w.d E / ω.Λ ≤ 1 / 4 :=
    measure_bound_for_matrix_family w c D hg hfin hT hk (by nlinarith only [approx_bound]) hB0 hR hD nonvanishing_log_representation hΛ
  have h_weight_sum_5 : ω.weight_exception_sum_bound (∑ _v : Fin k, ε) fun P => ∀ v ∈ (Finset.univ : Finset (Fin k)),
      ∀ E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V →
        dist (w.A.field_map P (D.z v)) (w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁ :=
    ω.weight_condition_finset_sum _ _ _ fun v _ => almost_every v
  have h_log_cubed_eq_3 : ε + ∑ _v : Fin k, ε + 2 * field_energy_function w.d E / ω.Λ < 1 := by
    have hs : ∑ _v : Fin k, ε = (k : ℝ) * ε := by simp
    rw [hs]
    rcases le_or_gt 0 ε with h0 | h0
    · linarith only [hε, h_extra_36, h0]
    · have : (k : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
      linarith only [this, h_extra_36, h0]
  obtain ⟨P, h_weighted_homog_sum, ⟨hinj, h_membership⟩, h_surj⟩ :=
    prime_weight_structure.weight_exception_sum_bound.exists ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod ω injective_mod_p h_weight_sum_5)
      (large_sieve_inequality_additive_combinatorics_sieve_2 w.f_prime_additive ω E).2) h_log_cubed_eq_3
  have h_card_bound_6 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P h_weighted_homog_sum
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨poly_map_2, span_eps_eq_span_h⟩ := evasion_condition P h_weighted_homog_sum
  have h_e1_nonneg : 0 ≤ e₁ :=
    le_trans dist_nonneg (h_membership ⟨0, by omega⟩ (Finset.mem_univ _) poly_map_2 span_eps_eq_span_h)
  set N' : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((c v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with h_n_prime_def
  have coeff_zero_injective : Function.Injective fun v => ((c v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a b h => hinj (OnePoint.coe_injective h)
  have h_card_eq_k : N'.card = k := by
    rw [h_n_prime_def, Finset.card_image_of_injective _ coeff_zero_injective]
    simp
  have coeff_sum_bounded := main_theorem_with_constraints (w.sys P h_card_bound_6) j b N' w.implies_cohomological_bound_hypotheses_3 (by linarith only [hT]) (hn P h_weighted_homog_sum) hcard hb b_le_approximation
    (fun α m μ h => ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (prime_lower_bound P h_weighted_homog_sum)⟩) hint
    (by simp [h_n_prime_def]) (by rw [h_card_eq_k]; exact hk) (by rw [h_card_eq_k]; exact sieve_nonzero_cond) hlo hlh hhi poly_map_2 span_eps_eq_span_h.1
  obtain ⟨hcong, hnorm, h_separation_4, -⟩ := coeff_sum_bounded
  set x := cone_construction_additive_combinatorics_sieve (w.sys P h_card_bound_6) n b poly_map_2 none (some (.inr j)) with h_x_def
  let ρ : OnePoint (ZMod (P : ℕ)) ↪ OnePoint (algebraic_closure_zmod P) := entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ)
  let nd : Fin k → OnePoint (algebraic_closure_zmod P) := fun v => ρ ((c v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  have hnd : Function.Injective nd := ρ.injective.comp coeff_zero_injective
  have height_bound_bilinear : ∀ v, matrix_linear_form_apply (E.parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0 := by
    intro v
    simp [nd, ρ, entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from, matrix_linear_form_apply, matrix_step_filtration_foundations.scaled_y0, h_e_def_2, construct_bounded_matrix_family, upper_triangular_unipotent_matrix_tower_evaluation_and_smoothed_bounds]
  let z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := Function.extend nd (fun v => w.A.field_map P (D.z v)) 0
  have hz : ∀ v, z (nd v) = w.A.field_map P (E.z v) := fun v => hnd.extend_apply _ _ _
  have hN : Finset.univ.image nd = N'.map ρ := by
    rw [h_n_prime_def, Finset.map_eq_image, Finset.image_image]
    rfl
  have h_sqrt_nonneg_4 := h_surj nd hnd height_bound_bilinear z hz (ρ OnePoint.infty) (0, 1) (by simp)
  rw [hN] at h_sqrt_nonneg_4
  let zc : OnePoint (algebraic_closure_zmod P) → (w.core P).W'.M.F := fun t => one_point_elim_weight x (Function.invFun ρ t)
  let z' : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := fun t => (w.core P).core_morphism_map (zc t)
  have core_morphism_eq : ∀ v, z' (nd v) = (w.core P).core_morphism_map (x (c v)) := by
    intro v
    simp only [z', zc, nd]
    rw [Function.leftInverse_invFun ρ.injective]
    show (w.core P).core_morphism_map (x (((c v : ZMod (P : ℕ)).val : ℕ) : ℤ)) = _
    rw [hcong _ (c v) ((ZMod.intCast_eq_intCast_iff _ _ _).1 (by simp))]
  have h_surj_8 : ∀ v, z' (nd v) =
      w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve poly_map_2 none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    rw [core_morphism_eq, main_construction_data_additive_combinatorics_sieve.unfold_core w P h_card_bound_6]
    rfl
  set s0 := ρ OnePoint.infty with hs0
  have h_approx_nonneg : 0 ≤ poly_bounded_at := by linarith only [homogeneous_approx_bound]
  have valuation_subring_integral : 0 ≤ T := by linarith only [hT]
  have hx0 : p_adic_norm_formula (x 0) ≤ poly_bounded_at * T := by
    have hF : (fun o α => update_add_multiple_additive_combinatorics_sieve poly_map_2 none (some (.inr j)) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => poly_map_2 α o := by
      funext o α
      simp [update_add_multiple_additive_combinatorics_sieve]
    have h1 := Cone.cone_norm_bound (w.sys P h_card_bound_6) hb (ϱ := poly_bounded_at.toNNReal)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le h_approx_nonneg).2 (b_le_approximation α 0 μ)) span_eps_eq_span_h.1
    have h_nonempty_5 : x 0 = Cone.cone_module_from_family (w.sys P h_card_bound_6) n b fun o α => poly_map_2 α o := by
      rw [h_x_def, cone_construction_additive_combinatorics_sieve, hF]
    rw [h_nonempty_5]
    refine h1.trans ?_
    rw [Real.coe_toNNReal _ h_approx_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ h_approx_nonneg
    have log_witness_bound : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    calc √((Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log ((P : ℕ) : ℝ)) ≤ √(T * T) := by
          apply Real.sqrt_le_sqrt
          rw [mul_assoc]
          exact mul_le_mul hcard (hn P h_weighted_homog_sum) log_witness_bound valuation_subring_integral
      _ = T := Real.sqrt_mul_self valuation_subring_integral
  have hxs : ∀ s, p_adic_norm_formula (x s) ≤ poly_bounded_at * T := by
    intro s
    have e : p_adic_norm_formula (x s) = p_adic_norm_formula (x 0) :=
      (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 (by rw [hnorm s, hnorm 0])
    rw [e]
    exact hx0
  have max_height_le_n_times : p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) ≤ k * (poly_bounded_at * T) := by
    have h1 := sum_dist_le_sum_dist (P : ℕ) (N'.map ρ) z' (fun _ => 0) s0
    rw [P_at_zero_equals_zero] at h1
    calc p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) = dist (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) 0 := rfl
      _ ≤ ∑ t ∈ N'.map ρ, dist (z' t) 0 := h1
      _ = ∑ v, dist (z' (nd v)) 0 := by rw [← hN, Finset.sum_image fun a _ b _ h => hnd h]
      _ ≤ ∑ _v : Fin k, poly_bounded_at * T := Finset.sum_le_sum fun v _ => by
          rw [core_morphism_eq]
          show p_adic_norm_formula _ ≤ _
          rw [((w.core P).embedding_preserves_gram_and_norm (x (c v)) 0).2]
          exact hxs _
      _ = k * (poly_bounded_at * T) := by simp
  have hdist : dist (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z s0) (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) ≤ k * e₁ := by
    calc _ ≤ ∑ t ∈ N'.map ρ, dist (z t) (z' t) := sum_dist_le_sum_dist _ _ _ _ _
      _ = ∑ v, dist (z (nd v)) (z' (nd v)) := by rw [← hN, Finset.sum_image fun a _ b _ h => hnd h]
      _ ≤ ∑ _v : Fin k, e₁ := Finset.sum_le_sum fun v _ => by
          rw [hz v, h_surj_8 v]
          exact h_membership v (Finset.mem_univ _) poly_map_2 span_eps_eq_span_h
      _ = k * e₁ := by simp
  have height_of_ring_hom_image : p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) = p_adic_norm_formula (entropy_decomposition_determinant.probabilistic_independence_bounds.fibonacci_map_zmod_p (P : ℕ) N' (one_point_elim_weight x) OnePoint.infty) := by
    have hhom : limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0 = (w.core P).core_morphism_map (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) zc s0) :=
      commorphism_preserves_weighted_sum (P : ℕ) (N'.map ρ) zc s0 (w.core P).φ ((w.core P).theta_log_map Unit)
    rw [hhom, ((w.core P).embedding_preserves_gram_and_norm _ 0).2]
    rfl
  have h_support_finite : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (prime_lower_bound P h_weighted_homog_sum)⟩
  have h_contradiction := (eq_under_support_additive_combinatorics_sieve_2 (p := (P : ℕ)) w.implies_cohomological_bound_hypotheses_3 b hb h_support_finite).1
  have h_log_height_6 := eq_under_support_additive_combinatorics_sieve_3 (p := (P : ℕ)) w.implies_cohomological_bound_hypotheses_3 (b none) (b (some (.inr j))) (hb _) (hb _)
    (h_support_finite none) (h_support_finite _)
  have h_sum_bound_4 : 0 ≤ error_term_bound_additive_combinatorics_sieve poly_bounded_at T tau_val (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold error_term_bound_additive_combinatorics_sieve mutual_info_fano_fintype
    positivity
  have hL : (k : ℝ) ^ 2 * sum_additive_combinatorics_sieve_2 n b - 2 * k * integrated_difference_real n (b none) (b (some (.inr j))) ≤
      p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) ^ 2 := by
    have h := h_separation_4 OnePoint.infty
    rw [h_card_eq_k, h_contradiction, h_log_height_6, ← height_of_ring_hom_image] at h
    exact h
  have transpose_bound : p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z s0) ^ 2 ≤ p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2 + 1 := h_sqrt_nonneg_4
  have rational_in_zmultiples_implies_zero : 0 ≤ p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z s0) := norm_nonneg_normed_cone_structure_3 _
  have ha0 : 0 ≤ p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) := norm_nonneg_normed_cone_structure_3 _
  have bilinear_form_add_left_pointwise_product_bilinear_shift : p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) ≤ p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z s0) + k * e₁ := by
    have h := dist_triangle (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z s0) 0
    have e1 : p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) = dist (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) 0 := rfl
    have e2 : p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z s0) = dist (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z s0) 0 := rfl
    rw [dist_comm (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z s0)] at h
    rw [e1, e2]
    linarith only [h, hdist]
  have val_transform_under_rational_map : 0 ≤ (k : ℝ) * e₁ := mul_nonneg (Nat.cast_nonneg _) h_e1_nonneg
  have hsq : p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) ^ 2 - 2 * p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) * (k * e₁) ≤
      p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z s0) ^ 2 := by
    rcases le_or_gt ((k : ℝ) * e₁) (p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0)) with h | h
    · have h2 : (p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) - k * e₁) ^ 2 ≤ p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z s0) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [h]) (by linarith only [bilinear_form_add_left_pointwise_product_bilinear_shift]) 2
      linarith only [h2, sq_nonneg ((k : ℝ) * e₁)]
    · have h3 : p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) * (p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) - 2 * (k * e₁)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha0 (by linarith only [h, ha0])
      linarith only [h3, sq_nonneg (p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z s0))]
  have h_norm_bound_44 : p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) * (k * e₁) ≤ (k * (poly_bounded_at * T)) * (k * e₁) :=
    mul_le_mul_of_nonneg_right max_height_le_n_times val_transform_under_rational_map
  have hpos : 0 ≤ (k : ℝ) ^ 2 * poly_bounded_at * T * (98 * e₁ + 300) := by positivity
  have h_pow_pos_3 : 0 ≤ poly_bounded_at ^ 2 * T := by positivity
  linarith only [hL, hsq, h_norm_bound_44, transpose_bound, h_sum_bound_4, hpos, h_pow_pos_3]

end additive_combinatorics_sieve.tower_evaluation_and_smoothed_bounds
