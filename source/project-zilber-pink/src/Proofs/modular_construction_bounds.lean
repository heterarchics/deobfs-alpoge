module
public import Proofs.field_sieve_separation
public import Proofs.field_galois_approximation_4
import Proofs.reduction_mod_prime_power

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace modular_construction_bounds

theorem ratio_bound_eight {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 1000 * X ^ 6) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have h_log_height_nonneg_3 : 0 < X := by linarith
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hd : 0 < 1 / (8 * X) * Λ := by positivity
  rw [div_le_iff₀ hd]
  have h3 : (300 : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
  have h7 : 0 < X ^ 7 := by positivity
  have key : 64000 * X ^ 7 ≤ X ^ 10 := by
    have e : X ^ 10 = X ^ 3 * X ^ 7 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) h3) h7.le
  have e2 : 1 / 8 * (1 / (8 * X) * Λ) = Λ / (64 * X) := by field_simp; ring
  rw [e2, le_div_iff₀ (by positivity)]
  have g_inverse_lipschitz : 1000 * X ^ 6 * (64 * X) = 64000 * X ^ 7 := by ring
  have reduction_coordinate_height_dichotomy : N * (64 * X) ≤ 1000 * X ^ 6 * (64 * X) := mul_le_mul_of_nonneg_right hN (by positivity)
  linarith

theorem zmod_val_cast_to_field {K : Type} [Field K] (P : ℕ) [CharP K P] {m : ℕ} (hm : 1 ≤ m) (y : ℕ) :
    (((y : ZMod (P ^ m)).val : ℕ) : K) = (y : K) := by
  rw [ZMod.val_natCast, CharP.natCast_eq_natCast K P]
  exact Nat.mod_mod_of_dvd y (dvd_pow_self P (by omega))

theorem scalar_matrix_entries_bounded (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, modified_weights ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [modified_weights], by omega⟩
  · exact ⟨-c, by simp [modified_weights], by simp⟩
  · exact ⟨0, by simp [modified_weights], by omega⟩
  · exact ⟨1, by simp [modified_weights], by omega⟩

theorem house_of_integer_is_abs (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

theorem matrix_from_integer_explicit (c : ℤ) : modified_weights ((c : ℤ) : 𝓞 L) 0 0 = 1 ∧ modified_weights ((c : ℤ) : 𝓞 L) 0 1 = -(c : 𝓞 L) ∧
    modified_weights ((c : ℤ) : 𝓞 L) 1 0 = 0 ∧ modified_weights ((c : ℤ) : 𝓞 L) 1 1 = 1 := by
  simp [modified_weights]

theorem sqrt_bound_one {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

theorem ring_hom_matrix_determinant_zero {K : Type} [Field K] (f : 𝓞 L →+* K) (c : ℤ) :
    linear_form_apply_field_galois_approximation f (modified_weights ((c : ℤ) : 𝓞 L)) (matrix_step_filtration_foundations.scaled_y0 (((c : K)) : OnePoint K)) = 0 := by
  simp [linear_form_apply_field_galois_approximation, modified_weights, matrix_step_filtration_foundations.scaled_y0]


theorem sequence_selector_def {k auxiliary_structure_analytic_functions_and_graded_rings R B T supported_by_K_only sigma_embedding_s_component c_in_o Hn hu pure_shimura_bounds_composite_structure : ℝ} (hk : 3 ≤ k) (h_integrally_closed : auxiliary_structure_analytic_functions_and_graded_rings = 0 ∨ 1 ≤ auxiliary_structure_analytic_functions_and_graded_rings) (aux_le_r : auxiliary_structure_analytic_functions_and_graded_rings ≤ R)
    (hB0 : 0 ≤ B) (hT : 1 ≤ T) (supported_by_k_3 : supported_by_K_only ≤ T) (h_l_nonneg : 0 ≤ sigma_embedding_s_component) (c_choice_2 : 1 ≤ c_in_o) (hcard : sigma_embedding_s_component * c_in_o ≤ T)
    (hn_ge_one : 1 ≤ Hn) (h_log_bound_48 : Real.log Hn ≤ 2 * T + 1) (hu0 : 0 ≤ hu) (huH : hu ≤ Hn)
    (pure_shimura_hypothesis : pure_shimura_bounds_composite_structure = (k + 2) * (R + B + T + 100)) :
    300 ≤ pure_shimura_bounds_composite_structure ∧ k * auxiliary_structure_analytic_functions_and_graded_rings ≤ pure_shimura_bounds_composite_structure ∧ k * B ≤ pure_shimura_bounds_composite_structure ∧ B ≤ pure_shimura_bounds_composite_structure ∧ supported_by_K_only ≤ pure_shimura_bounds_composite_structure ∧ 2 * R + 1 ≤ pure_shimura_bounds_composite_structure ∧ sigma_embedding_s_component ≤ pure_shimura_bounds_composite_structure ∧
      Real.log (2 * Hn * k * auxiliary_structure_analytic_functions_and_graded_rings) ≤ pure_shimura_bounds_composite_structure ∧ 0 ≤ Real.log (2 * Hn * k * auxiliary_structure_analytic_functions_and_graded_rings) ∧
      Real.log (2 * (Hn + hu) * (k * auxiliary_structure_analytic_functions_and_graded_rings + 1)) ≤ pure_shimura_bounds_composite_structure ∧ 0 ≤ Real.log (2 * (Hn + hu) * (k * auxiliary_structure_analytic_functions_and_graded_rings + 1)) := by
  have r_pow_nonneg : 0 ≤ auxiliary_structure_analytic_functions_and_graded_rings := by rcases h_integrally_closed with h | h <;> linarith
  have r_nonneg : 0 ≤ R := r_pow_nonneg.trans aux_le_r
  have valuation_subring_integral : 0 ≤ T := by linarith
  have h_k_le_d : 0 < k := by linarith
  have from_membership : 1 ≤ k := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = R + B + T + 100 := ⟨_, rfl⟩
  have composite_eq : pure_shimura_bounds_composite_structure = k * A + 2 * A := by rw [pure_shimura_hypothesis, hA]; ring
  have hA1 : 100 ≤ A := by rw [hA]; linarith
  have h_mul_le_mul_21 : k ≤ k * A := le_mul_of_one_le_right h_k_le_d.le (by linarith)
  have a_le_ka : A ≤ k * A := le_mul_of_one_le_left (by linarith) from_membership
  have bound_lower_2 : k * auxiliary_structure_analytic_functions_and_graded_rings ≤ k * A := mul_le_mul_of_nonneg_left (by linarith) h_k_le_d.le
  have h_orthogonal_7 : k * B ≤ k * A := mul_le_mul_of_nonneg_left (by linarith) h_k_le_d.le
  have hTS : T ≤ pure_shimura_bounds_composite_structure := by linarith
  have card_dependent_le_n : sigma_embedding_s_component ≤ T := by
    have := le_mul_of_one_le_right h_l_nonneg c_choice_2
    linarith
  have h_h_pos : 0 < Hn := by linarith
  have nonneg_product_3 : 0 ≤ k * auxiliary_structure_analytic_functions_and_graded_rings := mul_nonneg h_k_le_d.le r_pow_nonneg
  have hX1 : 0 < k * auxiliary_structure_analytic_functions_and_graded_rings + 1 := by linarith
  have h_extra_30 : 1 ≤ Hn + hu := by linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · rcases h_integrally_closed with h0 | h_one_le_aux
    · rw [h0]
      simp only [mul_zero, Real.log_zero]
      linarith
    · rw [Real.log_mul (mul_pos (mul_pos two_pos h_h_pos) h_k_le_d).ne' (by linarith : (0 : ℝ) < auxiliary_structure_analytic_functions_and_graded_rings).ne',
        Real.log_mul (mul_pos two_pos h_h_pos).ne' h_k_le_d.ne', Real.log_mul two_ne_zero h_h_pos.ne']
      have span_of_algebra_map_image := Real.log_le_sub_one_of_pos h_k_le_d
      have left_right_mul := Real.log_le_sub_one_of_pos (show (0 : ℝ) < auxiliary_structure_analytic_functions_and_graded_rings by linarith)
      linarith [Real.log_two_lt_d9]
  · rcases h_integrally_closed with h0 | h_one_le_aux
    · rw [h0]; simp
    · have h2 : (1 : ℝ) ≤ 2 * Hn := by linarith
      exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 from_membership) h_one_le_aux)
  · have hpos : 0 < 2 * (Hn + hu) * (k * auxiliary_structure_analytic_functions_and_graded_rings + 1) := mul_pos (mul_pos two_pos (by linarith)) hX1
    have hle : 2 * (Hn + hu) * (k * auxiliary_structure_analytic_functions_and_graded_rings + 1) ≤ 4 * Hn * (k * auxiliary_structure_analytic_functions_and_graded_rings + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hX1.le
    refine (Real.log_le_log hpos hle).trans ?_
    rw [Real.log_mul (mul_pos (by norm_num) h_h_pos).ne' hX1.ne', Real.log_mul (by norm_num) h_h_pos.ne']
    have choice_cp_log_q_bound : Real.log 4 ≤ 2 := by
      have eventually_property_c_at_top : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      linarith [Real.log_two_lt_d9]
    have left_right_mul := Real.log_le_sub_one_of_pos hX1
    linarith
  · exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))

theorem lift_integer_mod_prime_power (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (n : ℕ) (a : 𝓞 L) :
    ∃ s : ℤ, ((s : ℤ) : ZMod ((P : ℕ) ^ n)) = w.gamma_existence_2 P n a ∧ ((s : ℤ) : algebraic_closure_zmod P) = w.ι P hP a := by
  refine ⟨(((w.ring_hom_map P hP (n + 1) a).val : ℕ) : ℤ), ?_, ?_⟩
  · rw [Int.cast_natCast, w.galois_approximation_bound P hP n a, w.reduction_congruence_equiv hP]
  · rw [w.iota_def P hP a, Int.cast_natCast]
    have key : ∀ m : ℕ, (((w.ring_hom_map P hP (m + 1) a).val : ℕ) : algebraic_closure_zmod P) =
        (((w.ring_hom_map P hP 1 a).val : ℕ) : algebraic_closure_zmod P) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [← ih, ← w.galois_approximation_bound P hP (m + 1) a]
        exact (zmod_val_cast_to_field (P : ℕ) (by omega) _).symm
    exact key n

theorem log_ceil_bound_modular_construction_bounds {h T : ℝ} (h0 : 0 ≤ h) (hT : Real.log (1 + h) ≤ T) :
    Real.log ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ T + 1 := by
  have h1 : ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ 2 * (1 + h) := by
    push_cast
    linarith [Nat.ceil_lt_add_one h0]
  have hpos : (0 : ℝ) < ((⌈h⌉₊ + 1 : ℕ) : ℝ) := by positivity
  calc Real.log ((⌈h⌉₊ + 1 : ℕ) : ℝ) ≤ Real.log (2 * (1 + h)) := Real.log_le_log hpos h1
    _ = Real.log 2 + Real.log (1 + h) := Real.log_mul two_ne_zero (by linarith)
    _ ≤ T + 1 := by linarith [Real.log_two_lt_d9]

theorem log_fin_sup_natAbs_bound {k : ℕ} (hk : 0 < k) (c : Fin k → ℤ) {T : ℝ} (nonvanishing_log_representation : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T) :
    Real.log ((Finset.univ.sup (fun v => (c v).natAbs) + 1 : ℕ) : ℝ) ≤ T := by
  obtain ⟨v, -, boolean_component_weight⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun v => (c v).natAbs)
  have e : ((Finset.univ.sup (fun v => (c v).natAbs) + 1 : ℕ) : ℝ) = 1 + |(c v : ℝ)| := by
    rw [boolean_component_weight]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    ring
  rw [e]
  exact nonvanishing_log_representation v

theorem cube_le_pow_two {c S r X : ℝ} (hc : c ≤ S) (hr0 : 0 ≤ r) (hr : r ≤ S) (h_log_height_nonneg_3 : 0 ≤ X) (hX : X ≤ S) :
    c * r ^ 2 * X ≤ S ^ 4 := by
  have hS : 0 ≤ S := hr0.trans hr
  have hsq : r ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have h1 : r ^ 2 * X ≤ S ^ 2 * S := mul_le_mul hsq hX h_log_height_nonneg_3 (sq_nonneg _)
  have h2 : c * (r ^ 2 * X) ≤ S * (r ^ 2 * X) := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg _) h_log_height_nonneg_3)
  have h3 : S * (r ^ 2 * X) ≤ S * (S ^ 2 * S) := mul_le_mul_of_nonneg_left h1 hS
  have e : S * (S ^ 2 * S) = S ^ 4 := by ring
  have e' : c * r ^ 2 * X = c * (r ^ 2 * X) := by ring
  linarith

end modular_construction_bounds

end additive_combinatorics_sieve.Field.field_galois_approximation
