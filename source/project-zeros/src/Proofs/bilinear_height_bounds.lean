module

public import Proofs.elliptic_height_prime_bounds
public import Proofs.coprime_matrix_submodule
public import Proofs.step_shift_energy_bounds
public import Proofs.padic_log_valuation_bounds
public import Proofs.height_step_submodule_bounds
public import Proofs.adjugate_matrix_submodule
public import Proofs.projection_orth_decomp
public import Proofs.entropy_energy_height_bound

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 normed_smul_metric_space

theorem integer_bilinear_bound {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  have h0 : 0 ≤ H := le_trans (abs_nonneg _) ha
  calc |a * b + c * e| ≤ |a * b| + |c * e| := abs_add_le _ _
    _ = |a| * |b| + |c| * |e| := by rw [abs_mul, abs_mul]
    _ ≤ H * N + H * N := add_le_add (mul_le_mul ha hb (abs_nonneg _) h0) (mul_le_mul hc he (abs_nonneg _) h0)
    _ = 2 * H * N := by ring

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : bounded_matrix_family A k) {p : ℤ × ℤ}

theorem basis_repr_coefficient_bound (p : ℤ × ℤ) :
    |p.1| ≤ ((max p.1.natAbs p.2.natAbs : ℕ) : ℤ) ∧ |p.2| ≤ ((max p.1.natAbs p.2.natAbs : ℕ) : ℤ) := by
  constructor
  · rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_left _ _
  · rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_right _ _

theorem log_entry_upper_bound (hc : IsCoprime p.1 p.2) (hp : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  have hN1 : 1 ≤ max p.1.natAbs p.2.natAbs := euclidean_step_telescoping_bounds.coprime_pair_max_natAbs_ge_one_euclidean_step_telescoping_bounds hc
  have hu := integer_bilinear_bound (matrix_submodule_construction.E_matrix_entry_bound E v 0 0) (basis_repr_coefficient_bound p).1
    (matrix_submodule_construction.E_matrix_entry_bound E v 0 1) (basis_repr_coefficient_bound p).2
  have hu' : |(E.u v p : ℝ)| ≤ 2 * (E.H : ℝ) * ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) := by
    have : |E.u v p| ≤ 2 * (E.H : ℤ) * ((max p.1.natAbs p.2.natAbs : ℕ) : ℤ) := hu
    have h2 : ((|E.u v p| : ℤ) : ℝ) ≤ ((2 * (E.H : ℤ) * ((max p.1.natAbs p.2.natAbs : ℕ) : ℤ) : ℤ) : ℝ) :=
      Int.cast_le.mpr this
    simp only [Int.cast_abs, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h2
    exact h2
  have hpos : 0 < |(E.u v p : ℝ)| := abs_pos.mpr (by exact_mod_cast euclidean_step_telescoping_bounds.euclidean_value_nonzero E hp v)
  have hN : (1 : ℝ) ≤ ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) := by exact_mod_cast hN1
  have hH : (0 : ℝ) < E.H := by
    rcases (Nat.cast_nonneg (α := ℝ) E.H).lt_or_eq with h | h
    · exact h
    · rw [← h] at hu'; linarith
  calc Real.log |(E.u v p : ℝ)| ≤ Real.log (2 * E.H * ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ)) :=
        Real.log_le_log hpos hu'
    _ = Real.log (2 * E.H) + ht p := Real.log_mul (by positivity) (by positivity)
    _ = ht p + Real.log (2 * E.H) := by ring

theorem pairwise_gcd_log_bound_height_and_prime_bounds (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := by
  intro v w hvw
  refine ⟨E.parameterized_level_map v 0 0 * E.parameterized_level_map w 0 1 - E.parameterized_level_map v 0 1 * E.parameterized_level_map w 0 0, ?_, ?_, fun m h h' => euclidean_step_telescoping_bounds.coprime_linear_combination_determinant hc h h'⟩
  · intro h0
    apply E.reduced_matrix_construction hvw
    rw [E.cast v, E.cast w]
    simp only [Matrix.map_apply]
    have : ((E.parameterized_level_map v 0 0 * E.parameterized_level_map w 0 1 : ℤ) : ℚ) = ((E.parameterized_level_map v 0 1 * E.parameterized_level_map w 0 0 : ℤ) : ℚ) := by
      rw [sub_eq_zero] at h0; rw [h0]
    push_cast at this
    exact this
  · have ha := matrix_submodule_construction.E_matrix_entry_bound E v 0 0
    have hb := matrix_submodule_construction.E_matrix_entry_bound E w 0 1
    have hc' := matrix_submodule_construction.E_matrix_entry_bound E v 0 1
    have hd := matrix_submodule_construction.E_matrix_entry_bound E w 0 0
    have hD : |E.parameterized_level_map v 0 0 * E.parameterized_level_map w 0 1 - E.parameterized_level_map v 0 1 * E.parameterized_level_map w 0 0| ≤ 2 * (E.H : ℤ) * E.H := by
      have := integer_bilinear_bound ha hb (c := -E.parameterized_level_map v 0 1) (e := E.parameterized_level_map w 0 0) (by rwa [abs_neg]) hd
      simpa [sub_eq_add_neg] using this
    have hD' : |((E.parameterized_level_map v 0 0 * E.parameterized_level_map w 0 1 - E.parameterized_level_map v 0 1 * E.parameterized_level_map w 0 0 : ℤ) : ℝ)| ≤ 2 * (E.H : ℝ) * E.H := by
      have h2 := (Int.cast_le (R := ℝ)).mpr hD
      rw [Int.cast_abs] at h2
      have e : (((2 * (E.H : ℤ) * E.H : ℤ)) : ℝ) = 2 * (E.H : ℝ) * E.H := by push_cast; ring
      rw [e] at h2
      exact h2
    rcases (abs_nonneg ((E.parameterized_level_map v 0 0 * E.parameterized_level_map w 0 1 - E.parameterized_level_map v 0 1 * E.parameterized_level_map w 0 0 : ℤ) : ℝ)).lt_or_eq with h | h
    · calc Real.log |((E.parameterized_level_map v 0 0 * E.parameterized_level_map w 0 1 - E.parameterized_level_map v 0 1 * E.parameterized_level_map w 0 0 : ℤ) : ℝ)|
          ≤ Real.log ((2 * (E.H : ℝ)) ^ 2) := Real.log_le_log h (by nlinarith [Nat.cast_nonneg (α := ℝ) E.H])
        _ = 2 * Real.log (2 * E.H) := by rw [Real.log_pow]; norm_num
    · rw [← h, Real.log_zero]
      exact mul_nonneg (by norm_num) (log_two_n_nonneg_bilinear_height_log_bound E.H)

end additive_combinatorics_sieve.entropy_admissibility
