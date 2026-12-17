module
public import Proofs.vojta_integral_functional
public import Proofs.energy_logarithmic_bound
public import Proofs.matrix_family_finite_step
public import Proofs.height_bound_eventually
public import Proofs.witt_filtration_moves
public import Proofs.log_bound_coprime_matrix

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem eventual_property_h_field_ext_reduction_map_2 : ∃ c : ℝ, ∀ supported_by_K_only ≥ c, h.height_bound_for_special_vectors supported_by_K_only := by
  obtain ⟨c₀, hc₀⟩ := energy_bounds_and_matrix_moves.energy_bound_with_logarithmic_correction h
  have hc0 : 0 ≤ max c₀ 0 := le_max_right _ _
  refine ⟨3 * max c₀ 0, fun supported_by_K_only supported_by_k_3 => ?_⟩
  have base : ∀ {k : ℕ} (E : h.matrix_family_structure k), E.bounded_prime_predicate (0, 1) → h.conductor_sum (E.box_sum_over_finite_set (0, 1)) ≤
      ∑ v, h.conductor_sum (E.z v) + max c₀ 0 * (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * E.H * (E.is_real_vector + 1)) := by
    intro k E hE
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    have hl : 0 ≤ Real.log (2 * E.H * (E.is_real_vector + 1)) := Real.log_nonneg (by nlinarith [E.is_real_vector.cast_nonneg (α := ℝ)])
    have := hc₀ E hE
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left c₀ 0) (sq_nonneg (E.is_real_vector : ℝ))) hl
    linarith
  intro k E
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h_matrix_eq : (0 : ℝ) ≤ E.is_real_vector := E.is_real_vector.cast_nonneg
  have hsq : (0 : ℝ) ≤ (E.is_real_vector : ℝ) ^ 2 := sq_nonneg _
  refine ⟨fun s hs => ⟨energy_bounds_and_matrix_moves.field_element_property h E hs, ?_⟩, fun p hp hoff => ⟨energy_bounds_and_matrix_moves.field_element_property h E hoff, ?_⟩⟩
  ·
    set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![1, s; 0, 1] with h_gcd_def
    have hγ : γ.det = 1 := by simp [γ, Matrix.det_fin_two_of]
    set hs' := NumberField.house (s : L)
    have hs0 : 0 ≤ hs' := NumberField.house_nonneg _
    have e1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
    have e0 : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
    have h_gamma_remainder : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ 1 + hs' := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [γ, hs', e1, e0] <;> linarith
    have h_p_divides : ∀ v i j, NumberField.house (((E.parameterized_level_map v * γ) i j : 𝓞 L) : L) ≤ 2 * E.H * (1 + hs') := by
      intro v i j
      have e : (((E.parameterized_level_map v * γ) i j : 𝓞 L) : L) = ((E.parameterized_level_map v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
          ((E.parameterized_level_map v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans ?_
      refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
      have h1 := E.bound v i 0
      have h2 := E.bound v i 1
      have g1 := h_gamma_remainder 0 j
      have g2 := h_gamma_remainder 1 j
      have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
      have shift_two := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
      have m1 := NumberField.house_nonneg ((E.parameterized_level_map v i 0 : 𝓞 L) : L)
      have double_poly_map := NumberField.house_nonneg ((E.parameterized_level_map v i 1 : 𝓞 L) : L)
      nlinarith [mul_le_mul h1 g1 n1 (by linarith), mul_le_mul h2 g2 shift_two (by linarith)]
    set H' := ⌈2 * (E.H : ℝ) * (1 + hs')⌉₊
    have h_h_pos_2 : 0 < H' := Nat.lt_ceil.mpr (by push_cast; positivity)
    have hb : ∀ v i j, NumberField.house (((E.parameterized_level_map v * γ) i j : 𝓞 L) : L) ≤ H' :=
      fun v i j => (h_p_divides v i j).trans (Nat.le_ceil _)
    have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((s : L), 1) := by simp [γ]
    have h_y_bound_3 : E.bounded_prime_predicate (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by rw [hcol]; exact hs
    have key := base (energy_bounds_and_matrix_moves.move h E γ hγ H' h_h_pos_2 hb) (energy_bounds_and_matrix_moves.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_3 E γ hγ H' h_h_pos_2 hb h_y_bound_3)
    rw [energy_bounds_and_matrix_moves.move_preserves_at_column_energy_bounds_and_matrix_moves_3 E γ hγ H' h_h_pos_2 hb h_y_bound_3, hcol, energy_bounds_and_matrix_moves.move_preserves_z, energy_bounds_and_matrix_moves.move_preserves_energy_bounds_and_matrix_moves,
      energy_bounds_and_matrix_moves.move_H_action] at key
    have nonvanishing_log_representation := energy_bounds_and_matrix_moves.log_bound_with_perturbation (H' := (H' : ℝ)) (b := (E.is_real_vector : ℝ) + 1) hH hs0
      (by linarith) (by have := Nat.ceil_lt_add_one (a := 2 * (E.H : ℝ) * (1 + hs')) (by positivity); linarith)
      (by exact_mod_cast h_h_pos_2)
    have hl : 0 ≤ Real.log (2 * ((E.H : ℝ) + hs') * ((E.is_real_vector : ℝ) + 1)) := Real.log_nonneg (by nlinarith)
    have t1 := mul_le_mul_of_nonneg_left nonvanishing_log_representation (mul_nonneg hc0 hsq)
    have t2 : 3 * max c₀ 0 * (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * ((E.H : ℝ) + hs') * ((E.is_real_vector : ℝ) + 1)) ≤
        supported_by_K_only * (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * ((E.H : ℝ) + hs') * ((E.is_real_vector : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right supported_by_k_3 hsq) hl
    nlinarith
  ·
    obtain ⟨height_zero_one_bound, height_zero_one_bound_2, hd_one_one, differentiability_of_matrix_determinant, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := energy_bounds_and_matrix_moves.coprime_integer_matrix_det_one hp
    set M : ℕ := max p.1.natAbs p.2.natAbs
    have hM1 : 1 ≤ M := by
      by_contra hM
      push_neg at hM
      have ha : p.1 = 0 := by omega
      have corollary_Q : p.2 = 0 := by omega
      rw [ha, corollary_Q] at hp
      exact not_isCoprime_zero_zero hp
    set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := height_zero_one_bound.map (Int.castRingHom (𝓞 L))
    have hγ : γ.det = 1 := by
      rw [show γ = (Int.castRingHom (𝓞 L)).mapMatrix height_zero_one_bound from rfl, ← RingHom.map_det, differentiability_of_matrix_determinant, map_one]
    have h_gamma_remainder : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ (M : ℝ) + 1 := by
      intro i j
      have := homogeneous_poly_eval_bound_galois_valuation_analytic_structure i j
      have e : ((γ i j : 𝓞 L) : L) = ((height_zero_one_bound i j : ℤ) : L) := by simp [γ]
      rw [e, NumberField.house_intCast]
      exact_mod_cast this
    have h_p_divides : ∀ v i j, NumberField.house (((E.parameterized_level_map v * γ) i j : 𝓞 L) : L) ≤ 2 * E.H * (M + 1) := by
      intro v i j
      have e : (((E.parameterized_level_map v * γ) i j : 𝓞 L) : L) = ((E.parameterized_level_map v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
          ((E.parameterized_level_map v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans ?_
      refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
      have h1 := E.bound v i 0
      have h2 := E.bound v i 1
      have g1 := h_gamma_remainder 0 j
      have g2 := h_gamma_remainder 1 j
      have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
      have shift_two := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
      have m1 := NumberField.house_nonneg ((E.parameterized_level_map v i 0 : 𝓞 L) : L)
      have omega1_relation : (0 : ℝ) ≤ M := M.cast_nonneg
      nlinarith [mul_le_mul h1 g1 n1 (by linarith), mul_le_mul h2 g2 shift_two (by linarith)]
    set H' : ℕ := 2 * E.H * (M + 1)
    have h_h_pos_2 : 1 ≤ H' := by
      have := E.one_le
      simp only [H']; nlinarith
    have hb : ∀ v i j, NumberField.house (((E.parameterized_level_map v * γ) i j : 𝓞 L) : L) ≤ H' :=
      fun v i j => (h_p_divides v i j).trans (by simp [H'])
    have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((p.1 : L), (p.2 : L)) := by
      simp [γ, height_zero_one_bound_2, hd_one_one]
    have h_y_bound_3 : E.bounded_prime_predicate (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by rw [hcol]; exact hoff
    have key := base (energy_bounds_and_matrix_moves.move h E γ hγ H' h_h_pos_2 hb) (energy_bounds_and_matrix_moves.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_3 E γ hγ H' h_h_pos_2 hb h_y_bound_3)
    rw [energy_bounds_and_matrix_moves.move_preserves_at_column_energy_bounds_and_matrix_moves_3 E γ hγ H' h_h_pos_2 hb h_y_bound_3, hcol, energy_bounds_and_matrix_moves.move_preserves_z, energy_bounds_and_matrix_moves.move_preserves_energy_bounds_and_matrix_moves,
      energy_bounds_and_matrix_moves.move_H_action] at key
    have h_m_ge_one : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have nonvanishing_log_representation := energy_bounds_and_matrix_moves.log_bound_with_multiplicative_factor (b := (E.is_real_vector : ℝ) + 1) hH h_m_ge_one (by linarith)
    have h_approx_bound_22 : entropy_decomposition_determinant.ht p = Real.log M := by simp [entropy_decomposition_determinant.ht, M]
    have hcast : ((H' : ℕ) : ℝ) = 2 * (E.H : ℝ) * ((M : ℝ) + 1) := by simp [H']
    rw [hcast] at key
    have hl : 0 ≤ Real.log (2 * (E.H : ℝ) * ((E.is_real_vector : ℝ) + 1)) + Real.log M :=
      add_nonneg (Real.log_nonneg (by nlinarith)) (Real.log_nonneg h_m_ge_one)
    have t1 := mul_le_mul_of_nonneg_left nonvanishing_log_representation (mul_nonneg hc0 hsq)
    have t2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right supported_by_k_3 hsq) hl
    rw [h_approx_bound_22]
    nlinarith

theorem eventually_h : ∃ c : ℝ, ∀ supported_by_K_only ≥ c, h.word_height_bound supported_by_K_only :=
  energy_bounds_and_matrix_moves.eventually_h h

end masking_structure

end additive_combinatorics_sieve.Field
