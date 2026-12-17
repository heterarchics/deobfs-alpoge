module
public import Proofs.height_bound_definitions
public import Proofs.power_sum_injectivity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

def no_ramsey_for_kappa_lt_3_height_and_lattice_definitions_2 : Prop := ∀ κ C : ℝ, κ < 3 → ¬ valuation_height_bounds_4.bounded_coefficient_property_valuation_height_bounds_5 4 κ C

theorem ramsey_property_upper_bound {A : ℕ → ℕ → ℕ → ℕ} (hN : computable_bound_family A) (morphism_evaluation_at_points : integer_coprime_height_bound)
    (h2 : degenerate_case_statement) (n t : ℕ) (hn : 2 ≤ n) :
    valuation_height_bounds_4.bounded_coefficient_property_valuation_height_bounds_5 (n + 1) ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) (Real.exp (A n 1 t)) := by
  intro a hsum hgcd norm_sq_le_bound i
  have kernel_nonzero : ∀ j, a j ≠ 0 := by
    intro j hj
    have := norm_sq_le_bound {j} (Finset.singleton_nonempty j) (by
      intro h; have := congrArg Finset.card h; simp at this <;> omega)
    simp [hj] at this
  obtain ⟨hH, hU, hR, hle⟩ := morphism_evaluation_at_points n a hgcd kernel_nonzero
  have h_sum_zero : ∑ j, (a j : ℚ) = 0 := by exact_mod_cast hsum
  have h_no_proper_subsum_2 : no_proper_subsum_zero (fun j => (a j : ℚ)) := by
    intro I hI smul_is_unit_submodule h
    apply norm_sq_le_bound I hI smul_is_unit_submodule
    simp only at h
    exact_mod_cast h
  have key := hN n 1 t hn ℚ (Module.finrank_self ℚ) (fun j => (a j : ℚ)) h_sum_zero h_no_proper_subsum_2
  rw [hH, h2.2] at key
  have delta_bound_hypothesis : diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds ((∏ j, a j).natAbs) = radical_height_and_lattice_definitions (∏ j, (a j).natAbs) := by
    have : (∏ j, a j).natAbs = ∏ j, (a j).natAbs := map_prod Int.natAbsHom a Finset.univ
    rw [this]; rfl
  rw [delta_bound_hypothesis]
  have hr0 : (0 : ℝ) < radical_height_and_lattice_definitions (∏ j, (a j).natAbs) := by linarith
  have transition_matrix_existence : (0 : ℝ) ≤ (n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1) := by positivity
  have hai : (1 : ℝ) ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs (kernel_nonzero i)
  have hsup : 0 < sup_norm_integer_vector a := lt_of_lt_of_le (by linarith) (hle i)
  have hU' := mul_le_mul_of_nonneg_left hU transition_matrix_existence
  calc |(a i : ℝ)| ≤ sup_norm_integer_vector a := hle i
    _ = Real.exp (Real.log (sup_norm_integer_vector a)) := (Real.exp_log hsup).symm
    _ ≤ Real.exp ((A n 1 t : ℝ) + ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
          Real.log (radical_height_and_lattice_definitions (∏ j, (a j).natAbs) : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (A n 1 t) * (radical_height_and_lattice_definitions (∏ j, (a j).natAbs) : ℝ) ^ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hr0, mul_comm (Real.log _)]

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
