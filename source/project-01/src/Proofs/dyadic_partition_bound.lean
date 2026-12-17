import Proofs.sieve_height_bounds
import Proofs.q_power_monotonicity_3

namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

private theorem log_bound_inequality_sieve_bilinear_intersection_axioms {z : ℝ} (hz : 0 ≤ z) :
    z / 2 ≤ z - Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z) ∧
      z - Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z) ≤ z / 2 + Real.log 2 := by
  have hm : auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z = ⌊Real.exp (z / 2)⌋₊ := rfl
  have hy0 : 0 < Real.exp (z / 2) := Real.exp_pos _
  have hy1 : 1 ≤ Real.exp (z / 2) := Real.one_le_exp (by positivity)
  have hm1 : (1 : ℝ) ≤ auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z := by
    rw [hm]
    exact_mod_cast Nat.le_floor (by simpa using hy1)
  have monomial_degree_lt : (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z : ℝ) ≤ Real.exp (z / 2) := by
    rw [hm]
    exact Nat.floor_le hy0.le
  have integrality_result_2 : Real.exp (z / 2) < auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z + 1 := by
    rw [hm]
    exact Nat.lt_floor_add_one _
  have nonvanishing_log_representation : Real.log (Real.exp (z / 2)) = z / 2 := Real.log_exp _
  constructor
  · have := Real.log_le_log (by linarith) monomial_degree_lt
    linarith
  · have h2 : Real.exp (z / 2) / 2 ≤ auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z := by linarith
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_div hy0.ne' two_ne_zero] at this
    linarith

private theorem binary_tree_cardinality_bound (x : ℝ) :
    ∀ (p : ℕ) (z : ℝ), (auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset x p z).card ≤ 2 ^ p
  | 0, z => by simp [auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset]
  | p + 1, z => by
    simp only [auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset]
    rw [pow_succ, mul_two]
    exact (Finset.card_union_le _ _).trans
      (add_le_add (binary_tree_cardinality_bound x p _) (binary_tree_cardinality_bound x p _))

private theorem tree_element_approximation_bound {x : ℝ} (hx : 1 ≤ x) (p : ℕ) :
    ∀ z : ℝ, 0 ≤ z → ∀ z' ∈ auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset x p z,
      z ≤ 2 ^ p * z' ∧ 2 ^ p * z' ≤ z + 6 * x * (2 ^ p - 1) := by
  induction p with
  | zero =>
    intro z _ z' hz'
    simp only [auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset, Finset.mem_singleton] at hz'
    subst hz'
    simp
  | succ p ih =>
    intro z hz z' hz'
    have step : ∀ w : ℝ, z / 2 ≤ w → w ≤ z / 2 + 3 * x → z' ∈ auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset x p w →
        z ≤ 2 ^ (p + 1) * z' ∧ 2 ^ (p + 1) * z' ≤ z + 6 * x * (2 ^ (p + 1) - 1) := by
      intro w hw₁ hw₂ hw
      obtain ⟨h₁, h₂⟩ := ih w (by linarith) z' hw
      rw [pow_succ', mul_assoc]
      constructor <;> linarith
    simp only [auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset, Finset.mem_union] at hz'
    obtain ⟨h₁, h₂⟩ := log_bound_inequality_sieve_bilinear_intersection_axioms hz
    rcases hz' with hz' | hz'
    · exact step _ (by linarith) le_rfl hz'
    · exact step _ h₁ (by linarith [Real.log_two_lt_d9]) hz'

theorem main_result_dyadic_partition_bound : dyadic_partition_bound_alias := by
  intro x p z hx hz
  refine ⟨binary_tree_cardinality_bound x p z, fun z' hz' => ?_⟩
  obtain ⟨h₁, h₂⟩ := tree_element_approximation_bound hx p z hz z' hz'
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  constructor
  · rw [div_le_iff₀ hp]
    linarith
  · calc z' = 2 ^ p * z' / 2 ^ p := by field_simp
      _ ≤ (z + 6 * x * 2 ^ p) / 2 ^ p := by gcongr; linarith
      _ = z / 2 ^ p + 6 * x := by field_simp

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
