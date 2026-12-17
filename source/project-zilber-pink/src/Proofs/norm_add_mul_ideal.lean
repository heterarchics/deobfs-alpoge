import Proofs.graded_support_derivations
import Proofs.weighted_norm_ball_embedding

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ} {q : Ideal (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n))}

private theorem norm_add_le_weighted_degree_support {θ : ℝ} {A B : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n)} (hA : derivation_membership_criterion_weighted_degree_support p q θ A) (hB : derivation_membership_criterion_weighted_degree_support p q θ B) :
    derivation_membership_criterion_weighted_degree_support p q θ (A + B) := fun I hI => by
  rw [map_add]
  exact q.add_mem (hA I hI) (hB I hI)

private theorem norm_mul_le_weighted_degree_support {s t : ℝ} {A B : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n)} (hA : derivation_membership_criterion_weighted_degree_support p q s A) (hB : derivation_membership_criterion_weighted_degree_support p q t B) :
    derivation_membership_criterion_weighted_degree_support p q (s + t) (A * B) := by
  classical
  intro I hI
  rw [D_mul_eq_sum_antidiagonal]
  refine Ideal.sum_mem _ fun x hx => ?_
  have total_coeff_degree : degree_2 p 1 x.1 + degree_2 p 1 x.2 = degree_2 p 1 I := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, total_degree_add]
  by_cases h₁ : degree_2 p 1 x.1 ≤ s
  · exact Ideal.mul_mem_right _ _ (hA _ h₁)
  · exact Ideal.mul_mem_left _ _ (hB _ (by linarith))

theorem ideal_membership_via_power_trivially_holds : ideal_membership_via_power := by
  intro p _ K _ r n q Q R c δ ρ hρ hq hR
  have base : ∀ A ∈ ideal_from_bounded_degree_elements p c Q, derivation_membership_criterion_weighted_degree_support p q δ A := fun A hA I hI =>
    hq (weighted_degree_support.norm_ball_monotone_weighted_homogeneous_derivative_embedding (by linarith) Q (weighted_degree_support.derivative_shifts_ball hA I))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  induction k generalizing R with
  | zero => simpa using base R (by simpa using hR)
  | succ k ih =>
    rw [pow_succ] at hR
    have h : derivation_membership_criterion_weighted_degree_support p q ((k + 1 : ℕ) * δ + δ) R :=
      Submodule.mul_induction_on hR (fun a ha b hb => norm_mul_le_weighted_degree_support (ih a (Nat.succ_pos k) ha) (base b hb))
        fun x y hx hy => norm_add_le_weighted_degree_support hx hy
    convert h using 2
    push_cast
    ring

end bounded_height_framework.weighted_degree_support
