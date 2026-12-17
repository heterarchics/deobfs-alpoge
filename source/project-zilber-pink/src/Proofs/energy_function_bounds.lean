module
public import Proofs.vojta_integral_functional

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

def commutator_preserves_commuting {k : ℕ} (E : h.matrix_family_structure k) (Hp : ℕ) : ℝ :=
  ∑ v, h.conductor_sum (E.z v) + ((E.is_real_vector : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.is_real_vector : ℝ) + 1)) +
    ((E.is_real_vector : ℝ) + 1) * Real.log Hp

def scaled_energy_function (c : ℝ) {k : ℕ} (E : h.matrix_family_structure k) (Hp : ℕ) : ℝ :=
  c * ((E.is_real_vector : ℝ) + 1) * (∑ v, h.conductor_sum (E.z v) +
    ((E.is_real_vector : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.is_real_vector : ℝ) + 1)) + ((E.is_real_vector : ℝ) + 1) * Real.log Hp)

def energy_plus_log_correction (c : ℝ) {k : ℕ} (E : h.matrix_family_structure k) : ℝ :=
  ∑ v, h.conductor_sum (E.z v) + c * ((E.is_real_vector : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.is_real_vector : ℝ) + 1))

theorem vertex_sum_nonneg {k : ℕ} (E : h.matrix_family_structure k) : 0 ≤ ∑ v, h.conductor_sum (E.z v) :=
  Finset.sum_nonneg fun v _ => h.functional_nonneg (E.fin v)

theorem log_term_nonneg {k : ℕ} (E : h.matrix_family_structure k) : 0 ≤ Real.log (2 * E.H * ((E.is_real_vector : ℝ) + 1)) := by
  apply Real.log_nonneg
  have h1 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h2 : (0 : ℝ) ≤ E.is_real_vector := Nat.cast_nonneg _
  nlinarith

theorem nonneg_energy_function_bounds_and_decay {k : ℕ} (E : h.matrix_family_structure k) {Hp : ℕ} (hHp : 1 ≤ Hp) : 0 ≤ commutator_preserves_commuting h E Hp := by
  have h0 := vertex_sum_nonneg h E
  have h1 := log_term_nonneg h E
  have h2 : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
  have h3 : (0 : ℝ) ≤ E.is_real_vector := Nat.cast_nonneg _
  unfold commutator_preserves_commuting
  positivity

theorem factorization_energy_function_bounds_and_decay (c : ℝ) {k : ℕ} (E : h.matrix_family_structure k) (Hp : ℕ) :
    scaled_energy_function h c E Hp = c * ((E.is_real_vector : ℝ) + 1) * commutator_preserves_commuting h E Hp := rfl

theorem monotone_in_c_energy_function_bounds_and_decay {c c' : ℝ} (hc : c ≤ c') {k : ℕ} (E : h.matrix_family_structure k) {Hp : ℕ} (hHp : 1 ≤ Hp) :
    scaled_energy_function h c E Hp ≤ scaled_energy_function h c' E Hp := by
  rw [factorization_energy_function_bounds_and_decay, factorization_energy_function_bounds_and_decay]
  have := nonneg_energy_function_bounds_and_decay h E hHp
  have h3 : (0 : ℝ) ≤ E.is_real_vector := Nat.cast_nonneg _
  have : 0 ≤ ((E.is_real_vector : ℝ) + 1) * commutator_preserves_commuting h E Hp := by positivity
  nlinarith

theorem monotone_in_Hp {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (E : h.matrix_family_structure k) {Hp : ℕ} (hHp : 1 ≤ Hp) :
    scaled_energy_function h c E 1 ≤ scaled_energy_function h c E Hp := by
  rw [factorization_energy_function_bounds_and_decay, factorization_energy_function_bounds_and_decay]
  have h2 : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
  have h3 : (0 : ℝ) ≤ E.is_real_vector := Nat.cast_nonneg _
  have : commutator_preserves_commuting h E 1 ≤ commutator_preserves_commuting h E Hp := by
    unfold commutator_preserves_commuting
    simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
    nlinarith
  have : 0 ≤ c * ((E.is_real_vector : ℝ) + 1) := by positivity
  exact mul_le_mul_of_nonneg_left ‹_› this

theorem additive_in_c (c c' : ℝ) {k : ℕ} (E : h.matrix_family_structure k) (Hp : ℕ) :
    scaled_energy_function h c E Hp + scaled_energy_function h c' E Hp = scaled_energy_function h (c + c') E Hp := by
  rw [factorization_energy_function_bounds_and_decay, factorization_energy_function_bounds_and_decay, factorization_energy_function_bounds_and_decay]; ring

theorem energy_upper_bound_energy_function_bounds_and_decay {c : ℝ} {k : ℕ} (E : h.matrix_family_structure k) {Hp : ℕ} (hHp : 1 ≤ Hp) :
    (2 * (E.is_real_vector : ℝ) + 1) * energy_plus_log_correction h c E ≤ scaled_energy_function h (2 * max 1 c) E Hp := by
  rw [factorization_energy_function_bounds_and_decay]
  have h0 := vertex_sum_nonneg h E
  have h1 := log_term_nonneg h E
  have h2 : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
  have h3 : (0 : ℝ) ≤ E.is_real_vector := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ max 1 c := le_max_left _ _
  have unitary_inverse_product : c ≤ max 1 c := le_max_right _ _
  have hg : energy_plus_log_correction h c E ≤ max 1 c * commutator_preserves_commuting h E Hp := by
    unfold energy_plus_log_correction commutator_preserves_commuting
    have a1 : ∑ v, h.conductor_sum (E.z v) ≤ max 1 c * ∑ v, h.conductor_sum (E.z v) := by nlinarith
    have a2 : c * ((E.is_real_vector : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.is_real_vector : ℝ) + 1)) ≤
        max 1 c * (((E.is_real_vector : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.is_real_vector : ℝ) + 1))) := by
      have : 0 ≤ ((E.is_real_vector : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.is_real_vector : ℝ) + 1)) := by positivity
      nlinarith
    have a3 : 0 ≤ max 1 c * (((E.is_real_vector : ℝ) + 1) * Real.log Hp) := by positivity
    nlinarith
  have hb := nonneg_energy_function_bounds_and_decay h E hHp
  have hg0 : 0 ≤ energy_plus_log_correction h c E ∨ energy_plus_log_correction h c E < 0 := le_or_gt _ _
  rcases hg0 with hg0 | hg0
  · calc (2 * (E.is_real_vector : ℝ) + 1) * energy_plus_log_correction h c E ≤ (2 * ((E.is_real_vector : ℝ) + 1)) * energy_plus_log_correction h c E := by nlinarith
      _ ≤ (2 * ((E.is_real_vector : ℝ) + 1)) * (max 1 c * commutator_preserves_commuting h E Hp) := by
          apply mul_le_mul_of_nonneg_left hg; positivity
      _ = 2 * max 1 c * ((E.is_real_vector : ℝ) + 1) * commutator_preserves_commuting h E Hp := by ring
  · have : 0 ≤ 2 * max 1 c * ((E.is_real_vector : ℝ) + 1) * commutator_preserves_commuting h E Hp := by positivity
    nlinarith

end additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay
