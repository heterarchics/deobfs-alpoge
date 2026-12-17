module

public import Proofs.step_function_degree_bounds
public import Proofs.step_function_discretization_2
public import Proofs.entropy_degree_bounds
public import Proofs.gaussian_moment_step_bound

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A)

theorem for_large_constant {C : ℝ} (hC : 96 ≤ C) : d.joint_deficiency_lower_bound C := by
  intro y z δ R hδ hR successor_x cubic_polynomial_log_height_main_inequality hy hz
  have hw : ∀ ℓ : Nat.Primes, |Real.log ℓ| ≤ 1 * Real.log ℓ := fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]
  have hχ : ∀ S S' : A.M.Sub Unit, A.sub_module_closure_inductive S → A.sub_module_closure_inductive S' →
      d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_join_defect ℓ S S' - 4 ≤
        d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
    intro S S' hS hS'
    have := d.sup_subspace_bound hS hS'
    simpa using this
  have hm := d.subadditivity_integral_with_weights hδ hR successor_x cubic_polynomial_log_height_main_inequality hy hz (fun S => d.deg S) (deg_bot_subunit_zero d) (deg_top_subunit_zero d)
    (fun ℓ => Real.log ℓ) 1 hw 4 (by norm_num) hχ
  have hl : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key : 96 * (R * Real.log (2 * R / δ)) ≤ C * (R * Real.log (2 * R / δ)) :=
    mul_le_mul_of_nonneg_right hC hl
  unfold entropy_structure.joint_deficiency entropy_structure.D
  nlinarith

end additive_combinatorics_sieve.entropy_admissibility
