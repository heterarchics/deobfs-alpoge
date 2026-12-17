module

public import Proofs.step_function_matrix_poly
public import Proofs.matroid_entropy_localization

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.coprime_edge_log_sum_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations normed_smul_metric_space MeasureTheory

theorem summation_by_parts_weighted (V : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), (V j - V (j + 1)) * (j : ℝ) ^ 2 =
      ∑ n ∈ Finset.range M, (2 * (n : ℝ) + 1) * V (n + 1) - (M : ℝ) ^ 2 * V (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    push_cast
    ring

theorem step_function_weighted_sum_bound {A : matroid_structure_entropy_decomposition_determinant_3} {z : A.M.F} {R₀ : ℕ} (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R₀) (hf : A.finite_step_range_condition z) :
    ∑ j : Fin (2 * R₀), ((2 * R₀ - j : ℕ) : ℝ) * finite_strict_complete_distance.is_pow_of_succ (z.step ((R₀ : ℝ) - j)) ≤
      1 / 2 * norm_from_origin (z.translate_step R₀) ^ 2 + R₀ := by
  have reduce_polynomial_identity_to_S : ∀ a : ℝ, (z.translate_step R₀).step a = z.step (((⌈a⌉ - R₀ : ℤ)) : ℝ) := fun a => by
    rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, hz.1, Int.ceil_sub_natCast]
  have heq : ∀ {a b : ℝ}, ⌈a⌉ = ⌈b⌉ → (z.translate_step R₀).step a = (z.translate_step R₀).step b := fun h => by
    rw [reduce_polynomial_identity_to_S, reduce_polynomial_identity_to_S, h]
  have h_val_top_for_nonpos : ∀ {a : ℝ}, a ≤ 0 → val ((z.translate_step R₀).step a) = val (⊤ : A.M.Sub Unit) := fun {a} ha => by
    have hc : ⌈a⌉ ≤ 0 := Int.ceil_le.2 (by simpa using ha)
    have hle : (((⌈a⌉ - R₀ : ℤ)) : ℝ) ≤ -(R₀ : ℝ) := by
      have : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hc
      push_cast; linarith
    have h1 := z.anti hle
    rw [hz.2.1] at h1
    rw [reduce_polynomial_identity_to_S, top_unique h1]
  have hlt : ∀ {a : ℝ}, 2 * (R₀ : ℝ) < a → val ((z.translate_step R₀).step a) = 0 := fun {a} ha => by
    have hc : 2 * (R₀ : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; exact ha)
    have hle : (R₀ : ℝ) + 1 ≤ (((⌈a⌉ - R₀ : ℤ)) : ℝ) := by
      have : (2 * (R₀ : ℤ) + 1 : ℤ) ≤ ⌈a⌉ := hc
      have h' : ((2 * (R₀ : ℤ) + 1 : ℤ) : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h' ⊢; linarith
    have h1 := z.anti hle
    rw [hz.2.2] at h1
    rw [reduce_polynomial_identity_to_S, le_bot_iff.1 h1]
    first | exact valued_complete_lattice.val_bot | exact valued_lattice.val_bot | simp [valued_complete_lattice.val_bot]
  have padic_val_bound : ∀ a : ℝ, val ((z.translate_step R₀).step a) ≤ 1 := fun a => by
    rw [← A.mass, ← finite_strict_complete_distance.val_eq_M_val]
    exact step_function_structure_entropy_decomposition_determinant.val_le_diameter _
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ, V = fun j : ℕ => val ((z.translate_step R₀).step (j : ℝ)) := ⟨_, rfl⟩
  have hw : ∀ j : ℕ, 0 ≤ V j - V (j + 1) := fun j => by
    rw [hV]
    dsimp only
    push_cast
    exact sub_nonneg.2 (step_function_structure_entropy_decomposition_determinant.val_monotone_orthogonal_pair_lattice_steps_3 ((z.translate_step R₀).anti (by linarith)))
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure ℝ,
      μ = ∑ j ∈ Finset.range (2 * R₀ + 1), ENNReal.ofReal (V j - V (j + 1)) • Measure.dirac (j : ℝ) :=
    ⟨_, rfl⟩
  haveI : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.2 fun j _ => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have analyticity_hyp : (z.translate_step R₀).pushforward_measure = μ := by
    refine step_function_structure_entropy_decomposition_determinant.marginal_measure_uniqueness _ fun a => ?_
    have log_height_bound : ∀ j ∈ Finset.range (2 * R₀ + 1),
        (ENNReal.ofReal (V j - V (j + 1)) • Measure.dirac (j : ℝ)) (Set.Ici a) =
          ENNReal.ofReal (val ((z.translate_step R₀).step (max a (j : ℝ))) -
            val ((z.translate_step R₀).step (max a ((j + 1 : ℕ) : ℝ)))) := by
      intro j _
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ici, hV]
      dsimp only
      push_cast
      by_cases haj : a ≤ (j : ℝ)
      · rw [Set.indicator_of_mem (show (j : ℝ) ∈ Set.Ici a from haj), Pi.one_apply, mul_one,
          max_eq_right haj, max_eq_right (by linarith)]
      · push_neg at haj
        rw [Set.indicator_of_notMem (show (j : ℝ) ∉ Set.Ici a from not_le.2 haj), mul_zero,
          max_eq_left haj.le]
        by_cases imaginary_part_inequality : a ≤ (j : ℝ) + 1
        · have h1 : ⌈a⌉ = (j : ℤ) + 1 := by
            rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
          have h2 : ⌈(j : ℝ) + 1⌉ = (j : ℤ) + 1 := by rw [Int.ceil_add_one, Int.ceil_natCast]
          rw [max_eq_right imaginary_part_inequality, heq (h1.trans h2.symm), sub_self, ENNReal.ofReal_zero]
        · push_neg at imaginary_part_inequality
          rw [max_eq_left imaginary_part_inequality.le, sub_self, ENNReal.ofReal_zero]
    have hnn : ∀ j ∈ Finset.range (2 * R₀ + 1),
        0 ≤ val ((z.translate_step R₀).step (max a (j : ℝ))) -
          val ((z.translate_step R₀).step (max a ((j + 1 : ℕ) : ℝ))) := fun j _ =>
      sub_nonneg.2 (step_function_structure_entropy_decomposition_determinant.val_monotone_orthogonal_pair_lattice_steps_3 ((z.translate_step R₀).anti
        (max_le_max le_rfl (by push_cast; linarith))))
    rw [measureReal_def, hμ, Measure.finsetSum_apply, Finset.sum_congr rfl log_height_bound,
      ← ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]
    have h_telescope_result := Finset.sum_range_sub'
      (fun j : ℕ => val ((z.translate_step R₀).step (max a (j : ℝ)))) (2 * R₀ + 1)
    rw [h_telescope_result, hlt (a := max a ((2 * R₀ + 1 : ℕ) : ℝ))
      (lt_of_lt_of_le (by push_cast; linarith) (le_max_right _ _)), sub_zero]
    by_cases ha : a ≤ 0
    · rw [Nat.cast_zero, max_eq_right ha, h_val_top_for_nonpos le_rfl, h_val_top_for_nonpos ha]
    · push_neg at ha
      rw [Nat.cast_zero, max_eq_left ha.le]
  have h_red : norm_from_origin (z.translate_step R₀) ^ 2 = ∑ n ∈ Finset.range (2 * R₀), (2 * (n : ℝ) + 1) * V (n + 1) := by
    rw [step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, analyticity_hyp, hμ,
      integral_finsetSum_measure (fun j _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
    rw [Finset.sum_congr rfl fun j _ => by
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw j), smul_eq_mul]]
    rw [summation_by_parts_weighted V (2 * R₀)]
    have hV0 : V (2 * R₀ + 1) = 0 := by
      rw [hV]
      exact hlt (by push_cast; linarith)
    rw [hV0, mul_zero, sub_zero]
  have hlhs : ∑ j : Fin (2 * R₀), ((2 * R₀ - j : ℕ) : ℝ) * finite_strict_complete_distance.is_pow_of_succ (z.step ((R₀ : ℝ) - j)) =
      ∑ n ∈ Finset.range (2 * R₀), ((n : ℝ) + 1) * V (n + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ((2 * R₀ - j : ℕ) : ℝ) * finite_strict_complete_distance.is_pow_of_succ (z.step ((R₀ : ℝ) - j))) (2 * R₀),
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_range.1 hn
    have e1 : 2 * R₀ - (2 * R₀ - 1 - n) = n + 1 := by omega
    rw [e1, hV]
    dsimp only
    rw [← finite_strict_complete_distance.val_unfold, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]
    have e2 : (R₀ : ℝ) - ((2 * R₀ - 1 - n : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) - R₀ := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e2]
    push_cast
    ring
  have h_sum_in_v : ∑ n ∈ Finset.range (2 * R₀), V (n + 1) ≤ 2 * R₀ := by
    calc ∑ n ∈ Finset.range (2 * R₀), V (n + 1) ≤ ∑ _n ∈ Finset.range (2 * R₀), (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => by rw [hV]; exact padic_val_bound _
      _ = 2 * R₀ := by simp
  have hsplit : ∑ n ∈ Finset.range (2 * R₀), ((n : ℝ) + 1) * V (n + 1) =
      1 / 2 * ∑ n ∈ Finset.range (2 * R₀), (2 * (n : ℝ) + 1) * V (n + 1) +
        1 / 2 * ∑ n ∈ Finset.range (2 * R₀), V (n + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [hlhs, h_red, hsplit]
  linarith

end spectral_character_approximation.arithmetic_geometry_heights.coprime_edge_log_sum_bounds
