module
public import Proofs.approximation_transfer_2
public import Proofs.sup_convolution_approximation

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.step_function_convolution_height

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

section step_function_structure_entropy_decomposition_determinant

variable {L : Type*} [valued_complete_lattice L]

theorem sup_convolution_step_integer_shift (x y : step_function_structure_entropy_decomposition_determinant L) (hx : ∀ a, x.step a = x.step (⌈a⌉ : ℤ))
    (hy : ∀ a, y.step a = y.step (⌈a⌉ : ℤ)) (c : ℝ) :
    (⨆ a, x.step a ⊓ y.step (c - a)) = ⨆ a, x.step a ⊓ y.step ((⌈c⌉ : ℤ) - a) := by
  apply le_antisymm
  · refine iSup_le fun a => le_iSup_of_le ((⌈a⌉ : ℤ) : ℝ) ?_
    rw [hx a]
    refine inf_le_inf_left _ ?_
    have h1 : y.step (c - a) ≤ y.step (c - (⌈a⌉ : ℤ)) := y.anti (by linarith [Int.le_ceil a])
    have h2 : y.step (c - (⌈a⌉ : ℤ)) = y.step ((⌈c⌉ : ℤ) - (⌈a⌉ : ℤ)) := by
      rw [hy (c - (⌈a⌉ : ℤ)), Int.ceil_sub_intCast]
      push_cast
      rfl
    exact h1.trans h2.le
  · exact iSup_le fun a => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [Int.le_ceil c])))

theorem convolution_step_integer_valued (x y : step_function_structure_entropy_decomposition_determinant L) (hx : ∀ a, x.step a = x.step (⌈a⌉ : ℤ))
    (hy : ∀ a, y.step a = y.step (⌈a⌉ : ℤ)) (c : ℝ) : (x ⊞₂ y).step c = (x ⊞₂ y).step (⌈c⌉ : ℤ) := by
  apply le_antisymm
  · rw [step_function_structure_entropy_decomposition_determinant.add_step_in_D x y ((⌈c⌉ : ℤ) : ℝ)]
    refine le_iInf₂ fun c'' h_constant_bound_2 => ?_
    rcases lt_or_ge c'' c with h | h
    · rw [step_function_structure_entropy_decomposition_determinant.add_step_in_D]
      exact iInf₂_le c'' h
    · have hc1 : ((⌈c⌉ : ℤ) : ℝ) < c + 1 := Int.ceil_lt_add_one c
      have h_constant_bound_2 : (c'' : ℝ) < (⌈c⌉ : ℤ) := h_constant_bound_2
      set c' : ℝ := (c + (((⌈c⌉ : ℤ) : ℝ) - 1)) / 2 with h_def_c
      have h_bound_92 : c' < c := by rw [h_def_c]; linarith
      have e1 : ⌈c'⌉ = ⌈c⌉ := by
        rw [Int.ceil_eq_iff]
        constructor
        · rw [h_def_c]; linarith
        · rw [h_def_c]; linarith [Int.le_ceil c]
      have e2 : ⌈c''⌉ = ⌈c⌉ := by
        rw [Int.ceil_eq_iff]
        exact ⟨by linarith, h_constant_bound_2.le⟩
      have f1 := sup_convolution_step_integer_shift x y hx hy c''
      have f2 := sup_convolution_step_integer_shift x y hx hy c'
      rw [e2] at f1
      rw [e1] at f2
      rw [f1, ← f2, step_function_structure_entropy_decomposition_determinant.add_step_in_D]
      exact iInf₂_le c' h_bound_92
  · exact (x ⊞₂ y).anti (Int.le_ceil c)

end step_function_structure_entropy_decomposition_determinant

variable {K : Type} [Field K] {M : finite_strict_complete_distance K}

theorem convolution_preserves_rank_bound {x y : M.F} {R R' : ℕ} (hx : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations x R) (hy : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R') :
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (x ⊞₂ y) (R + R') := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, h_recursion_snd⟩ := hy
  refine ⟨convolution_step_integer_valued x y hx1 hy1, ?_, ?_⟩
  · apply le_antisymm le_top
    rw [step_function_structure_entropy_decomposition_determinant.add_step_in_D]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (-(R : ℝ)) ?_
    have h_constant_bound_2 : c' < -((R + R' : ℕ) : ℝ) := hc'
    push_cast at h_constant_bound_2
    rw [hx2]
    refine le_inf le_rfl ?_
    rw [← hy2]
    exact y.anti (by linarith)
  · apply le_antisymm _ bot_le
    rw [step_function_structure_entropy_decomposition_determinant.add_step_in_D]
    have hlt : ((R + R' : ℕ) : ℝ) + 1 / 2 < ((R + R' : ℕ) : ℝ) + 1 := by linarith
    have hmem : ((R + R' : ℕ) : ℝ) + 1 / 2 ∈ Set.Iio (((R + R' : ℕ) : ℝ) + 1) := hlt
    refine (iInf₂_le _ hmem).trans ?_
    refine iSup_le fun a => ?_
    push_cast
    rcases le_or_gt a R with ha | ha
    · refine inf_le_right.trans ?_
      rw [hy1]
      have h_max_lt : (R' : ℤ) < ⌈(R : ℝ) + R' + 1 / 2 - a⌉ := by
        rw [Int.lt_ceil]
        push_cast
        linarith
      rw [← h_recursion_snd]
      refine y.anti ?_
      have : ((R' : ℤ) + 1 : ℤ) ≤ ⌈(R : ℝ) + R' + 1 / 2 - a⌉ := h_max_lt
      exact_mod_cast this
    · refine inf_le_left.trans ?_
      rw [hx1]
      have h_max_lt : (R : ℤ) < ⌈a⌉ := by
        rw [Int.lt_ceil]
        exact_mod_cast ha
      rw [← hx3]
      refine x.anti ?_
      have : ((R : ℤ) + 1 : ℤ) ≤ ⌈a⌉ := h_max_lt
      exact_mod_cast this

end spectral_character_approximation.step_function_convolution_height
