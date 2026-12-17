module
public import Proofs.primitive_recursive_bounds_3

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

variable {g M : ℕ}

def good_pair_condition_gaussian_theta_transformations_2 (P : structure_weighted_generators g M) (σ₀ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M)
    (n₂ : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ) : Prop :=
  parity_preserving_map σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → parity_preserving_map σ) ∧ (product_over_parity_maps M σ₀).1 ≠ 0 ∧
    weighted_sum_element_gaussian_theta_transformations M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
      (x₁ : fraction_ring_of_integral_domain g) = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (product_over_parity_maps M σ₀).1 →
      (x₂ : fraction_ring_of_integral_domain g) = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)

def main_hypothesis_conjunction_gaussian_theta_transformations (g M : ℕ) : Prop := 2 ≤ g ∧ 0 < M ∧ 4 ∣ M ∧ finite_generation_property_gaussian_theta_transformations g M ∧ transcendence_degree_bound_gaussian_theta_transformations_4 g M ∧
  decomposition_property_gaussian_theta_transformations_3 g M ∧ linear_independence_preservation_gaussian_theta_transformations_3 g M ∧ ideal_radical_nonvanishing g M ∧
    ∀ P : structure_weighted_generators g M, ∃ σ₀ n₂, good_pair_condition_gaussian_theta_transformations_2 P σ₀ n₂

def modulus_formula (g : ℕ) : ℕ := 4 * (dual_property_6 g + 1)

theorem modulus_formula_computability : Computable modulus_formula :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 4)
    (Primrec.nat_add.to_comp.comp computability_of_dual_property_bound (Computable.const 1))).of_eq fun g =>
      (modulus_formula.eq_1 g).symm

theorem main_hypothesis_sufficient {g M : ℕ} (hg : 2 ≤ g) (hM : 0 < M) (h4 : 4 ∣ M) (hle : dual_property_6 g ≤ M) :
    main_hypothesis_conjunction_gaussian_theta_transformations g M := by
  have hL := good_pair_condition_from_dual_bound hM h4 hle
  have hF : ∀ g' ≤ g, all_properties_at_M g' M := fun g' hg' => lower_bound_implies_upper_bound (hL.mono hg')
  obtain ⟨hfin, pred_trace, hgr, -, log_height_rational_bound⟩ := hF g le_rfl
  have delta_bound_hypothesis := ideal_radical_nonvanishing_from_hypothesis hL hF
  refine ⟨hg, hM, h4, hfin, pred_trace, hgr, log_height_rational_bound, delta_bound_hypothesis, fun P => ?_⟩
  obtain ⟨σ₀, n₂, h⟩ := P.exists_two_sections_with_regular_smul integral_closure_weighted_homogeneous.span_avoidance_regular_quotient_thm delta_bound_hypothesis
    (structure_weighted_generators.height_bound_by_induction integral_closure_weighted_homogeneous.height_bound_from_codimension_two_thm hg hL hF P)
  exact ⟨σ₀, n₂, h⟩

theorem g_2 :
    ∀ g, 2 ≤ g → 0 < modulus_formula g ∧ ∀ M, 0 < M → modulus_formula g ∣ M → main_hypothesis_conjunction_gaussian_theta_transformations g M := by
  intro g hg
  refine ⟨by unfold modulus_formula; omega, fun M hM hdvd => ?_⟩
  have h4 : 4 ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hle : dual_property_6 g ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    unfold modulus_formula at this
    omega
  exact main_hypothesis_sufficient hg hM h4 hle

end bounded_height_framework_2.gaussian_theta_transformations
