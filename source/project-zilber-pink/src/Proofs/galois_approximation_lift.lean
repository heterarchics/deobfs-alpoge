module
public import Proofs.field_structure_predicates
public import Proofs.gluon_element_bounds
public import Proofs.measure_lattice_good_pair

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.galois_orthogonality_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def lift_element_via_position (w : main_construction_data_additive_combinatorics_sieve L) {κ ν : Type} (pos : κ → ν) {ω : ℕ} (γ : ν) (z : κ → uniform_ball w.D ω) : 𝓞 L :=
  if h : ∃ α, pos α = γ then inv_apply_2 (w.ext_galois_basis 1) (z h.choose) else 0

theorem shifted_polynomial_map : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation)
      (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → saturation_set → uniform_ball w.D ω),
      field_structure_predicates K algebraic_closure_Q_in_C a Λ X pos ω W →
    (∀ γ, proper_analytic_action_data (extend_family_by_positions w X pos W γ)) ∧ (∀ γ, proper_analytic_action_data (X γ)) ∧
      (∀ γ, probability_x (fun t => w.twisted_module_map 1 (extend_family_by_positions w X pos W γ) t ≠
        ((1 : ℕ) : 𝓞 L) * w.twisted_module_map 1 (X γ) t + lift_element_via_position w pos γ (fun α => W α t)) ≤ sc.τ / 4) ∧
      probabilistic_independence_bounds.stabilizer_of_coloring (fun o γ => X γ o) (Λ.scaled_y0 X) := by
  classical
  refine ⟨0, fun c _ cF _ w sc g r_val σ p κ _ _ K ν _ _ algebraic_closure_Q_in_C _ a delta_mul_preserves_relation Λ X pos ω _ W hG => ?_⟩
  have h_ratio_le := indep_pair_iff_probabilistic_independence_bounds_3.1 hG.proper_analytic_action_13
  have hXs : ∀ γ, proper_analytic_action_data (X γ) := (indep_pi_iff.1 h_ratio_le.1).1
  have hWs : ∀ α, proper_analytic_action_data (W α) := (indep_pi_iff.1 h_ratio_le.2.1).1
  have h_lift_preserves_pair : ∀ γ α, proper_analytic_action_data (pair_height_add (X γ) (W α)) := fun γ α =>
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hXs γ, hWs α, h_ratio_le.2.2.mono (fun t t' h => congrFun h γ) (fun t t' h => congrFun h α)⟩
  have h_approx_cond_3 : ∀ γ, proper_analytic_action_data (extend_family_by_positions w X pos W γ) := by
    intro γ
    by_cases h : ∃ α, pos α = γ
    · have hl := scaling_preserves_good_pair (w.ext_galois_basis 1) (h_lift_preserves_pair γ h.choose) 1
      simp only [one_mul] at hl
      simpa only [extend_family_by_positions, dif_pos h] using hl
    · simpa only [extend_family_by_positions, dif_neg h] using hXs γ
  have hpr : ∀ γ, probability_x (fun t => w.twisted_module_map 1 (extend_family_by_positions w X pos W γ) t ≠
      ((1 : ℕ) : 𝓞 L) * w.twisted_module_map 1 (X γ) t + lift_element_via_position w pos γ (fun α => W α t)) ≤ sc.τ / 4 := by
    intro γ
    by_cases h : ∃ α, pos α = γ
    · have hb := gluon_element_construction.off_diagonal_bound w (h_lift_preserves_pair γ h.choose) 1
      have hs := hG.side h.choose
      rw [h.choose_spec] at hs
      have hQ : (0 : ℝ) < algebraic_closure_Q_in_C γ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (algebraic_closure_Q_in_C γ))
      refine le_trans (le_of_eq (independent_family_measure.probability_congr fun o => ?_)) (hb.trans ?_)
      · simp only [extend_family_by_positions, lift_element_via_position, dif_pos h, Nat.cast_one, Int.cast_one, one_mul]
      · simp only [Int.natAbs_one, Nat.cast_one, mul_one]
        rw [div_le_iff₀ hQ]
        linarith
    · rw [independent_family_measure.probability_of_false_event]
      · linarith [sc.tau_positive]
      · intro o
        simp only [extend_family_by_positions, lift_element_via_position, dif_neg h, Nat.cast_one, one_mul, add_zero, ne_eq, not_not]
  have hfix : probabilistic_independence_bounds.stabilizer_of_coloring (fun o γ => X γ o) (Λ.scaled_y0 X) := by
    intro g hg
    show g • span_of_finset_pairwise Finset.univ (fun γ => Λ.part γ (X γ)) = span_of_finset_pairwise Finset.univ (fun γ => Λ.part γ (X γ))
    rw [smul_finite_sum]
    congr 1
    funext γ
    exact (Λ.fix γ (X γ) (hXs γ)).mono (fun t t' h => congrFun h γ) g hg
  exact ⟨h_approx_cond_3, hXs, hpr, hfix⟩

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.galois_orthogonality_approximation
