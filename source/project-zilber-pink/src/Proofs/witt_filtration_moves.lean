module
public import Proofs.vojta_integral_functional
public import Proofs.step_function_transforms

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds
namespace energy_bounds_and_matrix_moves
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem det_toF_commutes (t : Matrix (Fin 2) (Fin 2) (𝓞 L)) :
    (toF t : Matrix (Fin 2) (Fin 2) L).det = ((t.det : 𝓞 L) : L) := by
  rw [toF, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

theorem cross_product_nonvanishing {a0 a1 index_three bound_iterated g_leq_g_g indicator_divisor_bounds weight_bound_via_dp_holds parameter_growth_conditions_hold : L} (hc : g_leq_g_g * parameter_growth_conditions_hold - indicator_divisor_bounds * weight_bound_via_dp_holds = 1)
    (hab : a0 * bound_iterated ≠ a1 * index_three) :
    (a0 * g_leq_g_g + a1 * weight_bound_via_dp_holds) * (index_three * indicator_divisor_bounds + bound_iterated * parameter_growth_conditions_hold) ≠ (a0 * indicator_divisor_bounds + a1 * parameter_growth_conditions_hold) * (index_three * g_leq_g_g + bound_iterated * weight_bound_via_dp_holds) := by
  intro hq
  apply hab
  linear_combination hq + (a1 * index_three - a0 * bound_iterated) * hc

def move {k : ℕ} (E : h.matrix_family_structure k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ) (h_apply_11 : 1 ≤ H')
    (hb : ∀ v i j, NumberField.house (((E.parameterized_level_map v * γ) i j : 𝓞 L) : L) ≤ H') : h.matrix_family_structure k where
  g v := toF (E.parameterized_level_map v * γ)
  det v := by
    rw [det_toF_commutes, Matrix.det_mul, E.one, hγ, mul_one]
    exact one_ne_zero
  reduced_matrix_construction := by
    intro v w hvw
    have h1 := E.reduced_matrix_construction hvw
    have hc : (toF γ : Matrix (Fin 2) (Fin 2) L).det = 1 := by
      rw [det_toF_commutes, hγ]; rfl
    rw [Matrix.det_fin_two] at hc
    simp only [E.cast] at h1
    simp only [toF, Matrix.map_mul] at h1 hc ⊢
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact cross_product_nonvanishing hc h1
  z := E.z
  R := E.R
  int := E.int
  parameterized_level_map v := E.parameterized_level_map v * γ
  cast _ := rfl
  one v := by rw [Matrix.det_mul, E.one, hγ, one_mul]
  fin := E.fin
  H := H'
  one_le := h_apply_11
  bound := hb

variable {h}

theorem move_preserves_energy_bounds_and_matrix_moves {k : ℕ} (E : h.matrix_family_structure k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (h_apply_11 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.parameterized_level_map v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' h_apply_11 hb).is_real_vector = E.is_real_vector := rfl

theorem move_preserves_z {k : ℕ} (E : h.matrix_family_structure k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (h_apply_11 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.parameterized_level_map v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' h_apply_11 hb).z = E.z := rfl

theorem move_H_action {k : ℕ} (E : h.matrix_family_structure k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (h_apply_11 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.parameterized_level_map v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' h_apply_11 hb).H = H' := rfl

theorem shift_moves_on_finset_image_scaled_gamma_and_measure_construction_3 {k : ℕ} (E : h.matrix_family_structure k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (h_apply_11 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.parameterized_level_map v * γ) i j : 𝓞 L) : L) ≤ H')
    (hp : E.bounded_prime_predicate (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L))) : (move h E γ hγ H' h_apply_11 hb).bounded_prime_predicate (0, 1) := by
  refine ⟨by simp, fun v => ?_⟩
  have h2 := hp.2 v
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, E.cast] at h2
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, move, toF, Matrix.map_mul, Matrix.mul_apply, Fin.sum_univ_two, mul_zero, zero_add,
    mul_one]
  simpa [Matrix.map_apply] using h2

theorem move_preserves_at_column_energy_bounds_and_matrix_moves_3 {k : ℕ} (E : h.matrix_family_structure k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (h_apply_11 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.parameterized_level_map v * γ) i j : 𝓞 L) : L) ≤ H')
    (hp : E.bounded_prime_predicate (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L))) :
    (move h E γ hγ H' h_apply_11 hb).box_sum_over_finite_set (0, 1) = E.box_sum_over_finite_set (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by
  have hoff := shift_moves_on_finset_image_scaled_gamma_and_measure_construction_3 E γ hγ H' h_apply_11 hb hp
  rw [← matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid _ hoff, ← matrix_step_filtration_foundations.matrix_step_function_data_structure.step_id_on_valid _ hp]
  have differentiability_of_matrix_determinant : (toF γ : Matrix (Fin 2) (Fin 2) L).det ≠ 0 := by
    rw [det_toF_commutes, hγ]; exact one_ne_zero
  rw [matrix_step_filtration_foundations.transforms_under_matrix E.tomatrix_step_function_data_structure (move h E γ hγ H' h_apply_11 hb).tomatrix_step_function_data_structure (toF γ) differentiability_of_matrix_determinant
    (fun v => by simp only [move, E.cast, toF, Matrix.map_mul]) rfl]
  simp [toF, Matrix.map_apply]

end energy_bounds_and_matrix_moves
end additive_combinatorics_sieve.Field
