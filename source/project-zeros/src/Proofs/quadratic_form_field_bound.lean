module
public import Proofs.weighted_sum_sieve_data
import Proofs.field_energy_height_bound
import Proofs.cone_construction_bound
import Proofs.rat_integral_functional
import Proofs.integral_support_sieve
import Proofs.cone_module_rational_approx

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace eval_data_construction_and_bounds

private theorem scalar_matrix_entries_bounded (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, upper_unipotent_matrix_field_valuation_galois ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [upper_unipotent_matrix_field_valuation_galois], by omega⟩
  · exact ⟨-c, by simp [upper_unipotent_matrix_field_valuation_galois], by simp⟩
  · exact ⟨0, by simp [upper_unipotent_matrix_field_valuation_galois], by omega⟩
  · exact ⟨1, by simp [upper_unipotent_matrix_field_valuation_galois], by omega⟩

private theorem house_of_integer_is_abs (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

private def mk_eval_data_from_coefficients (w : main_construction_data_additive_combinatorics_sieve L) {k : ℕ} (cN : Fin k → ℤ) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k)
    (hg : ∀ v, D.g v = toF (upper_unipotent_matrix_field_valuation_galois ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.finite_step_range_condition (D.z v)) (hk : 1 ≤ k) :
    w.matrix_family_structure k where
  tomatrix_step_function_data_structure := D
  parameterized_level_map v := upper_unipotent_matrix_field_valuation_galois ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [upper_unipotent_matrix_field_valuation_galois, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    obtain ⟨x, hx, hxc⟩ := scalar_matrix_entries_bounded (L := L) (cN v) i l
    rw [hx, house_of_integer_is_abs]
    have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
      (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

private theorem truncation_upper_bound (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {k : ℕ} (E : w.matrix_family_structure k) {T R B : ℝ} (hT : 100 ≤ T) (hk : 3 ≤ k)
    (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (E.R v : ℝ) ≤ R) (hD : ∀ v, w.rat_integral_def (E.z v) ≤ B)
    (supported_by_k_3 : w.supported_by_K_only ≤ T) (h_entropy_bound_8 : (Fintype.card w.D : ℝ) ≤ T) (height_bound : (E.H : ℝ) ≤ k * Real.exp (T ^ 2))
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ) :
    2 * (Fintype.card w.D : ℝ) * field_energy_function w E / ω.Λ ≤ 1 / 4 := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have transition_matrix_existence : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have h_x_lower_bound : 500 ≤ X := by rw [hX]; nlinarith only [transition_matrix_existence, hS]
  have h_exp_le_x : ∀ y : ℝ, 0 ≤ y → y ≤ R + B + T + 100 → (k : ℝ) * y ≤ X := fun y hy0 hy => by
    rw [hX]
    exact mul_le_mul (by linarith only) hy hy0 (by linarith only [hS])
  have mul_support_subset : T ≤ X := by
    have := h_exp_le_x T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, transition_matrix_existence, hT]
  have k_le_x_pow_nine : (k : ℝ) ≤ X := by
    have := h_exp_le_x 1 zero_le_one (by linarith only [hS]); linarith only [this]
  have h_rank_sum_ne_zero : (0 : ℝ) ≤ (E.total_rank_sum : ℝ) := Nat.cast_nonneg _
  have h_matrix_eq : (E.total_rank_sum : ℝ) ≤ X := by
    have h1 : (E.total_rank_sum : ℝ) ≤ k * R := by
      unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum
      push_cast
      calc ∑ v, (E.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    exact h1.trans (h_exp_le_x R (by linarith only [hR1]) (by linarith only [hB0, hT]))
  have h_weighted_bound_4 : ∑ v, w.rat_integral_def (E.z v) ≤ X := by
    have h1 : ∑ v, w.rat_integral_def (E.z v) ≤ k * B := by
      calc ∑ v, w.rat_integral_def (E.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    exact h1.trans (h_exp_le_x B hB0 (by linarith only [hR1, hT]))
  have one_le_h : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have log_bound_30 : Real.log (E.H : ℝ) ≤ X + X ^ 2 := by
    have h1 := Real.log_le_log (by linarith only [one_le_h]) height_bound
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) mul_support_subset 2
    linarith only [h1, h2, h3, k_le_x_pow_nine]
  have h_aux_eq_log : 0 ≤ Real.log (2 * (E.H : ℝ) * (E.total_rank_sum : ℝ)) := by
    rcases eq_or_lt_of_le h_rank_sum_ne_zero with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
    · have h1 : (1 : ℝ) ≤ (E.total_rank_sum : ℝ) := by
        have : 0 < E.total_rank_sum := by exact_mod_cast h0
        exact_mod_cast this
      exact Real.log_nonneg (by nlinarith only [h1, one_le_h])
  have h_indicator_sum : Real.log (2 * (E.H : ℝ) * (E.total_rank_sum : ℝ)) ≤ 2 * X ^ 2 := by
    rcases eq_or_lt_of_le h_rank_sum_ne_zero with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      positivity
    · rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) (by linarith only [one_le_h])]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 := Real.log_le_sub_one_of_pos h0
      nlinarith only [h2, h3, log_bound_30, h_matrix_eq, h_x_lower_bound]
  have h_log_height_nonneg_4 : 0 ≤ X := by linarith only [h_x_lower_bound]
  have h_poly_coeff_nonneg : 0 ≤ (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.total_rank_sum : ℝ)) := by positivity
  have hA : (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.total_rank_sum : ℝ)) ≤ X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left h_indicator_sum (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_rank_sum_ne_zero h_matrix_eq 2) (by positivity))
  have hermitian_matrix_eq : w.supported_by_K_only * (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.total_rank_sum : ℝ)) ≤ X * (2 * X ^ 4) := by
    rw [mul_assoc]
    have h1 := mul_le_mul_of_nonneg_right supported_by_k_3 h_poly_coeff_nonneg
    have h2 := mul_le_mul mul_support_subset (show (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.total_rank_sum : ℝ)) ≤ 2 * X ^ 4 by
      nlinarith only [hA]) h_poly_coeff_nonneg h_log_height_nonneg_4
    linarith only [h1, h2]
  have hI : ∑ v, w.rat_integral_def (E.z v) + w.supported_by_K_only * (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.total_rank_sum : ℝ)) ≤
      X + 2 * X ^ 5 := by nlinarith only [hermitian_matrix_eq, h_weighted_bound_4]
  have hE : field_energy_function w E = 2 * (E.total_rank_sum : ℝ) * (∑ v, w.rat_integral_def (E.z v) +
      w.supported_by_K_only * (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.total_rank_sum : ℝ))) := rfl
  have hB1 : field_energy_function w E ≤ 2 * X * (X + 2 * X ^ 5) := by
    rw [hE]
    have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ 2 * (E.total_rank_sum : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (E.total_rank_sum : ℝ) ≤ 2 * X by linarith only [h_matrix_eq])
      (show 0 ≤ X + 2 * X ^ 5 by positivity)
    linarith only [h1, h2]
  have h_l_nonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have etale_lifting_3 : (Fintype.card w.D : ℝ) * field_energy_function w E ≤ X * (2 * X * (X + 2 * X ^ 5)) :=
    (mul_le_mul_of_nonneg_left hB1 h_l_nonneg).trans
      (mul_le_mul_of_nonneg_right (h_entropy_bound_8.trans mul_support_subset) (by positivity))
  have h_pow_le_bound_2 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) ≤ X ^ 8 := by
    have h7 : 0 ≤ X ^ 7 := by positivity
    have h_fact_dvd : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ (by linarith only [h_x_lower_bound]) (by norm_num)
    have e1 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) = 16 * X ^ 3 + 32 * X ^ 7 := by ring
    have e2 : X ^ 8 = X * X ^ 7 := by ring
    rw [e1, e2]
    nlinarith only [h7, h_fact_dvd, h_x_lower_bound]
  have h_pow_le_pow_30 : X ^ 8 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [h_x_lower_bound]) (by norm_num)
  rw [div_le_iff₀ ω.h_lambda_positive]
  linarith only [etale_lifting_3, h_pow_le_bound_2, h_pow_le_pow_30, hΛ]

end eval_data_construction_and_bounds

variable {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {n : ℕ} {T homogeneous_approximation h_lo_nonneg τ tau_val ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → product_finite_type → 𝓞 L}
  {cN : Fin k → ℤ} {D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k}

open Classical in
theorem quadratic_form_inequality_field_galois_approximation (hI : sieve_data_structure_field_galois_approximation w ω n T homogeneous_approximation h_lo_nonneg τ tau_val ε e₁ R B j approximation_step_frobenius_approximation_convergence b k V cN D) :
    (k : ℝ) ^ 2 * sum_additive_combinatorics_sieve_2 n b - 2 * k * integrated_difference_real n (b (none, approximation_step_frobenius_approximation_convergence)) (b (some (.inr j), approximation_step_frobenius_approximation_convergence)) -
        error_bound_expression_additive_combinatorics_sieve homogeneous_approximation T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      norm_from_origin (D.mk_step_function_data.support_pair (0, 1)) ^ 2 := by
  have hk := hI.hk
  have hT := hI.hT
  have transition_matrix_existence : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hB0 : 0 ≤ B := le_trans (w.functional_nonneg (hI.hfin ⟨0, by omega⟩)) (hI.hD _)
  have c_choice_2 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    have : 0 < Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
    exact_mod_cast this
  have h_l_nonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_entropy_bound_8 : (Fintype.card w.D : ℝ) ≤ T := by
    have := hI.hcard
    nlinarith only [this, c_choice_2, h_l_nonneg]
  have card_aut_eq_card_w : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    have h1 : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      rw [← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ L
    rw [h1, Module.finrank_eq_card_basis w.b]
  have h_is_integral_16 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod]
    push_cast
    rw [card_aut_eq_card_w, mul_comm]
    exact hI.hcard
  set E := eval_data_construction_and_bounds.mk_eval_data_from_coefficients w cN D hI.hg hI.hfin (by omega) with h_e_def_3
  have height_bound : (E.H : ℝ) ≤ k * Real.exp (T ^ 2) := by
    show (((∑ v, ((cN v).natAbs + 1) : ℕ)) : ℝ) ≤ _
    push_cast
    calc ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => by
          have h1 : (0 : ℝ) < 1 + |(cN v : ℝ)| := by positivity
          have h2 := (Real.log_le_iff_le_exp h1).1 (hI.nonvanishing_log_representation v)
          rw [Nat.cast_natAbs, Int.cast_abs]
          linarith only [h2]
      _ = k * Real.exp (T ^ 2) := by simp
  have h_extra_28 : 2 * (Fintype.card w.D : ℝ) * field_energy_function w E / ω.Λ ≤ 1 / 4 :=
    eval_data_construction_and_bounds.truncation_upper_bound w E hT hk (by nlinarith only [hI.approx_bound_2]) hB0 hI.hR hI.hD hI.supported_by_k_3 h_entropy_bound_8 height_bound hI.hΛ
  have h_weight_sum_5 := ω.weight_condition_finset_sum (Finset.univ : Finset (Fin k)) (fun _ => ε) _ fun v _ => hI.almost_every v
  have h_log_cubed_eq_2 : ε + ∑ _v : Fin k, ε + 2 * (Fintype.card w.D : ℝ) * field_energy_function w E / ω.Λ < 1 := by
    have hs : ∑ _v : Fin k, ε = (k : ℝ) * ε := by simp
    have hε := hI.hε
    rw [hs]
    rcases le_or_gt 0 ε with h0 | h0
    · nlinarith only [hε, h_extra_28, h0]
    · have : (k : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
      linarith only [this, h_extra_28, h0]
  obtain ⟨P, h_weighted_homog_sum, ⟨hinj, h_membership⟩, h_surj⟩ :=
    prime_weight_structure.weight_exception_sum_bound.exists ω (prime_weight_structure.weight_exception_sum_bound.and_complexity ω (prime_weight_structure.weight_exception_sum_bound.and_complexity ω hI.injective_mod_p h_weight_sum_5)
      (additive_combinatorics_sieve.Field.field_galois_approximation.large_sieve_inequality_additive_combinatorics_sieve_2 w ω hI.hω E).2) h_log_cubed_eq_2
  have mult_submult_prop : P ∈ w.multiplicative_submultiplicative := hI.hω (Finset.mem_coe.2 h_weighted_homog_sum)
  have h_card_bound_8 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P h_weighted_homog_sum
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨poly_map, span_eps_eq_span_h⟩ := hI.evasion_condition P h_weighted_homog_sum
  have h_e1_nonneg : 0 ≤ e₁ :=
    le_trans dist_nonneg (h_membership ⟨0, by omega⟩ (Finset.mem_univ _) poly_map span_eps_eq_span_h)
  set N' : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with h_n_prime_def
  have coeff_zero_injective : Function.Injective fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a b h => hinj (OnePoint.coe_injective h)
  have h_card_eq_k : N'.card = k := by
    rw [h_n_prime_def, Finset.card_image_of_injective _ coeff_zero_injective]
    simp
  have h_support_finite : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.prime_lower_bound P h_weighted_homog_sum)⟩
  have coeff_sum_bounded := main_construction_bound_field_valuation_galois (w.sys P h_card_bound_8) b N' (i := ((none : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence)) w.rational_linear_map_integrality (by linarith only [hT]) (hI.hn P h_weighted_homog_sum)
    (by simp) h_is_integral_16 hI.hb hI.b_le_approximation h_support_finite hI.hint (by simp [h_n_prime_def]) (by rw [h_card_eq_k]; exact hk)
    (by rw [h_card_eq_k]; exact hI.sieve_nonzero_cond) (by linarith only [hI.homogeneous_approx_bound]) poly_map (by convert span_eps_eq_span_h.1)
  obtain ⟨hcong, hnorm, h_separation_2, -⟩ := coeff_sum_bounded
  set x := cone_construction_additive_combinatorics_sieve (w.sys P h_card_bound_8) n b poly_map ((none : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence)
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence) with h_x_def
  let ρ : OnePoint (ZMod (P : ℕ)) ↪ OnePoint (algebraic_closure_zmod P) := entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ)
  let nd : Fin k → OnePoint (algebraic_closure_zmod P) := fun v => ρ ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  have hnd : Function.Injective nd := ρ.injective.comp coeff_zero_injective
  have height_bound_bilinear : ∀ v, linear_form_apply_field_galois_approximation (w.ι P mult_submult_prop) (E.parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)) = 0 := by
    intro v
    simp [nd, ρ, entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k, linear_form_apply_field_galois_approximation, matrix_step_filtration_foundations.def_height_bounds_and_constructions_3, h_e_def_3, eval_data_construction_and_bounds.mk_eval_data_from_coefficients, upper_unipotent_matrix_field_valuation_galois]
  let z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := Function.extend nd (fun v => w.residual_map P (D.z v)) 0
  have hz : ∀ v, z (nd v) = w.residual_map P (E.z v) := fun v => hnd.extend_apply _ _ _
  have hN : Finset.univ.image nd = N'.map ρ := by
    rw [h_n_prime_def, Finset.map_eq_image, Finset.image_image]
    rfl
  have h_sqrt_nonneg_9 := h_surj mult_submult_prop nd hnd height_bound_bilinear z hz (ρ OnePoint.infty) (0, 1) (by simp)
  rw [hN] at h_sqrt_nonneg_9
  let zc : OnePoint (algebraic_closure_zmod P) → (w.core P).W'.M.F := fun t => one_point_elim_weight x (Function.invFun ρ t)
  let z' : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := fun t => (w.core P).core_morphism_map (zc t)
  have core_morphism_eq : ∀ v, z' (nd v) = (w.core P).core_morphism_map (x (cN v)) := by
    intro v
    simp only [z', zc, nd]
    rw [Function.leftInverse_invFun ρ.injective]
    show (w.core P).core_morphism_map (x (((cN v : ZMod (P : ℕ)).val : ℕ) : ℤ)) = _
    rw [hcong _ (cN v) ((ZMod.intCast_eq_intCast_iff _ _ _).1 (by simp))]
  have h_surj_10 : ∀ v, z' (nd v) = w.omega_is_good.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve poly_map ((none : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence)
      ((some (.inr j) : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence) (cN v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    rw [core_morphism_eq, additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.unfold_core w.omega_is_good P h_card_bound_8]
    rfl
  set s0 := ρ OnePoint.infty with hs0
  have h_approx_nonneg : 0 ≤ homogeneous_approximation := by linarith only [hI.homogeneous_approx_bound]
  have valuation_subring_integral : 0 ≤ T := by linarith only [hT]
  have hx0 : norm_from_origin (x 0) ≤ homogeneous_approximation * T := by
    have hF : (fun o α => update_add_multiple_additive_combinatorics_sieve poly_map ((none : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => poly_map α o := by
      funext o α
      simp [update_add_multiple_additive_combinatorics_sieve]
    have h1 := Cone.cone_norm_bound (w.sys P h_card_bound_8) hI.hb (ϱ := homogeneous_approximation.toNNReal) (F := fun o α => poly_map α o)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le h_approx_nonneg).2 (hI.b_le_approximation α 0 μ)) (by convert span_eps_eq_span_h.1)
    have h_nonempty_3 : x 0 = Cone.cone_module_from_family (w.sys P h_card_bound_8) n b fun o α => poly_map α o := by
      rw [h_x_def, cone_construction_additive_combinatorics_sieve, hF]
    rw [h_nonempty_3]
    refine h1.trans ?_
    rw [Real.coe_toNNReal _ h_approx_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ h_approx_nonneg
    have log_witness_bound : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    calc √((Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log ((P : ℕ) : ℝ)) ≤ √(T * T) := by
          apply Real.sqrt_le_sqrt
          rw [mul_assoc]
          exact mul_le_mul h_is_integral_16 (hI.hn P h_weighted_homog_sum) log_witness_bound valuation_subring_integral
      _ = T := Real.sqrt_mul_self valuation_subring_integral
  have hxs : ∀ s, norm_from_origin (x s) ≤ homogeneous_approximation * T := by
    intro s
    have e : norm_from_origin (x s) = norm_from_origin (x 0) :=
      (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 (by rw [hnorm s, hnorm 0])
    rw [e]
    exact hx0
  have max_height_le_n_times : norm_from_origin (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) ≤ k * (homogeneous_approximation * T) := by
    have h1 := sum_dist_le_sum_dist (P : ℕ) (N'.map ρ) z' (fun _ => 0) s0
    rw [sum_zero_probabilistic_independence_bounds] at h1
    calc norm_from_origin (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) = dist (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) 0 := rfl
      _ ≤ ∑ t ∈ N'.map ρ, dist (z' t) 0 := h1
      _ = ∑ v, dist (z' (nd v)) 0 := by rw [← hN, Finset.sum_image fun a _ b _ h => hnd h]
      _ ≤ ∑ _v : Fin k, homogeneous_approximation * T := Finset.sum_le_sum fun v _ => by
          rw [core_morphism_eq]
          show norm_from_origin _ ≤ _
          rw [((w.core P).embedding_preserves_gram_and_norm (x (cN v)) 0).2]
          exact hxs _
      _ = k * (homogeneous_approximation * T) := by simp
  have hdist : dist (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z s0) (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) ≤ k * e₁ := by
    calc _ ≤ ∑ t ∈ N'.map ρ, dist (z t) (z' t) := sum_dist_le_sum_dist _ _ _ _ _
      _ = ∑ v, dist (z (nd v)) (z' (nd v)) := by rw [← hN, Finset.sum_image fun a _ b _ h => hnd h]
      _ ≤ ∑ _v : Fin k, e₁ := Finset.sum_le_sum fun v _ => by
          rw [hz v, h_surj_10 v]
          exact h_membership v (Finset.mem_univ _) poly_map span_eps_eq_span_h
      _ = k * e₁ := by simp
  have height_of_ring_hom_image : norm_from_origin (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) =
      norm_from_origin (entropy_decomposition_determinant.probabilistic_independence_bounds.fibonacci_map_zmod_p (P : ℕ) N' (one_point_elim_weight x) OnePoint.infty) := by
    have hhom : limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0 = (w.core P).core_morphism_map (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) zc s0) :=
      commorphism_preserves_weighted_sum (P : ℕ) (N'.map ρ) zc s0 (w.core P).φ ((w.core P).is_pow_of_succ Unit)
    rw [hhom, ((w.core P).embedding_preserves_gram_and_norm _ 0).2]
    rfl
  have h_contradiction := (eq_under_support_additive_combinatorics_sieve_2 (p := (P : ℕ)) w.rational_linear_map_integrality b hI.hb h_support_finite).1
  have h_log_height_4 := eq_under_support_additive_combinatorics_sieve_3 (p := (P : ℕ)) w.rational_linear_map_integrality (b ((none : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence))
    (b ((some (.inr j) : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence)) (hI.hb _) (hI.hb _) (h_support_finite _) (h_support_finite _)
  have h_sum_bound_3 : 0 ≤ error_term_bound_additive_combinatorics_sieve homogeneous_approximation T tau_val (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold error_term_bound_additive_combinatorics_sieve entropy_growth_bound
    positivity
  have hL : (k : ℝ) ^ 2 * sum_additive_combinatorics_sieve_2 n b - 2 * k * integrated_difference_real n (b ((none : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence))
      (b ((some (.inr j) : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence)) ≤ norm_from_origin (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) ^ 2 := by
    have h := h_separation_2 OnePoint.infty
    rw [h_card_eq_k, h_contradiction, h_log_height_4, ← height_of_ring_hom_image] at h
    exact h
  have transpose_bound : norm_from_origin (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z s0) ^ 2 ≤ norm_from_origin (D.mk_step_function_data.support_pair (0, 1)) ^ 2 + 1 := h_sqrt_nonneg_9
  have ha0 : 0 ≤ norm_from_origin (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) := norm_nonneg_normed_cone_structure_3 _
  have bilinear_form_add_left_pointwise_product_bilinear_shift : norm_from_origin (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) ≤ norm_from_origin (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z s0) + k * e₁ := by
    have h := dist_triangle (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z s0) 0
    have e1 : norm_from_origin (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) = dist (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) 0 := rfl
    have e2 : norm_from_origin (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z s0) = dist (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z s0) 0 := rfl
    rw [dist_comm (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z s0)] at h
    rw [e1, e2]
    linarith only [h, hdist]
  have val_transform_under_rational_map : 0 ≤ (k : ℝ) * e₁ := mul_nonneg (Nat.cast_nonneg _) h_e1_nonneg
  have hsq : norm_from_origin (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) ^ 2 - 2 * norm_from_origin (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) * (k * e₁) ≤
      norm_from_origin (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z s0) ^ 2 := by
    rcases le_or_gt ((k : ℝ) * e₁) (norm_from_origin (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0)) with h | h
    · have h2 : (norm_from_origin (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) - k * e₁) ^ 2 ≤ norm_from_origin (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z s0) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [h]) (by linarith only [bilinear_form_add_left_pointwise_product_bilinear_shift]) 2
      linarith only [h2, sq_nonneg ((k : ℝ) * e₁)]
    · have h3 : norm_from_origin (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) * (norm_from_origin (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) - 2 * (k * e₁)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha0 (by linarith only [h, ha0])
      linarith only [h3, sq_nonneg (norm_from_origin (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z s0))]
  have h_norm_bound_57 : norm_from_origin (limit_of_frobenius_twists (P : ℕ) (N'.map ρ) z' s0) * (k * e₁) ≤ (k * (homogeneous_approximation * T)) * (k * e₁) :=
    mul_le_mul_of_nonneg_right max_height_le_n_times val_transform_under_rational_map
  have hpos : 0 ≤ (k : ℝ) ^ 2 * homogeneous_approximation * T * (98 * e₁ + 300) := by positivity
  have h_pow_pos_3 : 0 ≤ homogeneous_approximation ^ 2 * T := by positivity
  unfold error_bound_expression_additive_combinatorics_sieve
  linarith only [hL, hsq, h_norm_bound_57, transpose_bound, h_sum_bound_3, hpos, h_pow_pos_3]

end additive_combinatorics_sieve.Field.field_galois_approximation

