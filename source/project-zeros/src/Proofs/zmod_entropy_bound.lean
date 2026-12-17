module

public import Proofs.zmod_gauss_measure_bounds
public import Proofs.convex_sum_pairing_bounds
public import Proofs.cone_divergence_independence
public import Proofs.equidistribution_sieve_bounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds mixed_radix_combining_and_crt

variable {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → CoefficientData g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.field_sieve_data sc (q α) (S α).iterative_join} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

private theorem zmod_family_independence {X : ∀ α, product_finite_type → ZMod (q α)} (hU : uniform_random_variable fun ω α => X α ω) : mutually_independent X := by
  refine ⟨fun α => (independent_projection_additive_combinatorics_sieve hU α).1, fun c => ?_⟩
  have h1 : probability_x (fun ω => ∀ α, X α ω = c α) = 1 / Fintype.card (∀ α, ZMod (q α)) := by
    rw [← hU.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ α, probability_x (fun ω => X α ω = c α) = 1 / (q α : ℝ) := by
    intro α
    rw [(independent_projection_additive_combinatorics_sieve hU α).2 (c α), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun α _ => h2 α, Fintype.card_pi]
  simp [ZMod.card]

theorem main_measure_bound_field_galois_approximation (ST : auxiliary_structure_for_main_construction w sc g S hi q J P s cS)
    (h_remaining_16 : ∀ α, (S α).morphism_structure (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (hspec_applied : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (U : ∀ α, product_finite_type → ZMod (ST.exponent_bound α)) (hU : uniform_random_variable fun ω α => U α ω)
    (Y : ∀ α, product_finite_type → ZMod (ST.D α * ST.h ^ 2)) (hY : uniform_random_variable fun ω α => Y α ω)
    (Z : product_finite_type → ∀ α, ZMod (q α)) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    norm_from_origin ((w.weighted_operator_sum ST.torsion_character_quotient_representation (fun α => (s α).toNNReal) U ⊞₂ w.weighted_operator_sum ST.is_special_element_def (fun α => (s α).toNNReal) Y) ⊞₂
                     matrix_patch w.A.toadmissible_structure_entropy_decomposition_determinant (fun α ω => Z ω α) (fun α => (s α).toNNReal)) ≤
      10 * s₀ * √(Fintype.card σ * z) := by
  obtain ⟨h1, h2⟩ := bound_two_weighted_sums ST h_remaining_16 hf hP hσ hs hs₀ hspec_applied hq hz U hU Y hY
  set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with sum_def_eq
  have hs' : ∀ α, (s' α : ℝ) ≤ s₀ := fun α => by
    exact_mod_cast Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
  have hZ' : uniform_random_variable fun ω α => (fun α ω => Z ω α) α ω := one_point_weighted_sum_probabilistic_independence_bounds
  have hI : mutually_independent (fun α ω => Z ω α) := zmod_family_independence hZ'
  have hL : ∀ α, Loc (fun ω => Z ω α) := fun α => (independent_projection_additive_combinatorics_sieve hZ' α).1
  have exponential_inverse_for_level_two : norm_from_origin (matrix_patch w.A.toadmissible_structure_entropy_decomposition_determinant (fun α ω => Z ω α) s') ^ 2 ≤ (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
    rw [← norm_sq_eq_sq_norm, pairing_of_weighted_sums_formula w.A.toadmissible_structure_entropy_decomposition_determinant ⟨(2 : ℚ), by norm_num, by norm_num⟩ hI hL s' s']
    calc ∑ α, (s' α : ℝ) * s' α * H (fun ω => Z ω α) ≤ ∑ _α : σ, (s₀ : ℝ) * s₀ * z := by
          refine Finset.sum_le_sum fun α _ => ?_
          have hH : H (fun ω => Z ω α) = Real.log (q α) := by
            rw [(independent_projection_additive_combinatorics_sieve hZ' α).H, ZMod.card]
          have h_alg_indep_apply : 0 ≤ H (fun ω => Z ω α) := by
            rw [hH]; exact Real.log_natCast_nonneg _
          have hss : (s' α : ℝ) * s' α ≤ s₀ * s₀ :=
            mul_le_mul (hs' α) (hs' α) (s' α).2 s₀.2
          exact mul_le_mul hss (hH ▸ hq α) h_alg_indep_apply (mul_nonneg s₀.2 s₀.2)
      _ = (s₀ : ℝ) ^ 2 * (Fintype.card σ * z) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hm : norm_from_origin (matrix_patch w.A.toadmissible_structure_entropy_decomposition_determinant (fun α ω => Z ω α) s') ≤ s₀ * √(Fintype.card σ * z) := by
    calc norm_from_origin (matrix_patch w.A.toadmissible_structure_entropy_decomposition_determinant (fun α ω => Z ω α) s')
        = √(norm_from_origin (matrix_patch w.A.toadmissible_structure_entropy_decomposition_determinant (fun α ω => Z ω α) s') ^ 2) := (Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)).symm
      _ ≤ √((s₀ : ℝ) ^ 2 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt exponential_inverse_for_level_two
      _ = s₀ * √(Fintype.card σ * z) := by
          rw [Real.sqrt_mul (sq_nonneg _)]
          congr 1
          exact Real.sqrt_sq s₀.2
  have h_norm_sq_bound_9 : √(2 * Fintype.card σ * z) ≤ 2 * √(Fintype.card σ * z) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have hR : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg s₀.2 (Real.sqrt_nonneg _)
  have h_sqrt_ineq : (s₀ : ℝ) * √(2 * Fintype.card σ * z) ≤ 2 * (s₀ * √(Fintype.card σ * z)) := by
    calc (s₀ : ℝ) * √(2 * Fintype.card σ * z) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
          mul_le_mul_of_nonneg_left h_norm_sq_bound_9 s₀.2
      _ = 2 * (s₀ * √(Fintype.card σ * z)) := by ring
  calc _ ≤ norm_from_origin (w.weighted_operator_sum ST.torsion_character_quotient_representation s' U ⊞₂ w.weighted_operator_sum ST.is_special_element_def s' Y) + norm_from_origin (matrix_patch w.A.toadmissible_structure_entropy_decomposition_determinant (fun α ω => Z ω α) s') :=
        entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension.norm_subadditive_norm_group_action_properties _ _
    _ ≤ (norm_from_origin (w.weighted_operator_sum ST.torsion_character_quotient_representation s' U) + norm_from_origin (w.weighted_operator_sum ST.is_special_element_def s' Y)) + norm_from_origin (matrix_patch w.A.toadmissible_structure_entropy_decomposition_determinant (fun α ω => Z ω α) s') := by
        gcongr; exact entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension.norm_subadditive_norm_group_action_properties _ _
    _ ≤ 10 * s₀ * √(Fintype.card σ * z) := by linarith

end additive_combinatorics_sieve
