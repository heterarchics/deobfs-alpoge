module
public import Proofs.galois_separation_bounds
public import Proofs.field_theta_lift

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.cone_foldr_summability
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {reindexed_Q : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (reindexed_Q γ)]

theorem lattice_point_approximation_bound (theta_automorphic_forms : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q) (hc : 1000 ≤ c) {P v : ℕ} (hP : (P : ℝ) ≤ sc.T)
    (boolean_component_weight : v ≤ P) :
    probability_x (fun o => w.twisted_module_map 1 (w.elementary_row_map 1 theta_automorphic_forms.X (fun o => ((v : ℤ) : 𝓞 L) * w.twisted_module_map 1 (theta_automorphic_forms.U (.inr theta_automorphic_forms.j)) o)) o ≠
      w.twisted_module_map 1 theta_automorphic_forms.X o + ((v : ℤ) : 𝓞 L) * w.twisted_module_map 1 (theta_automorphic_forms.U (.inr theta_automorphic_forms.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
  have hT := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : 1 ≤ sc.T := by linarith
  have hv' : |((v : ℤ))| ≤ ((P : ℕ) : ℤ) + 2 := by
    rw [abs_of_nonneg (by positivity)]
    omega
  refine (field_theta_lift_bounds.evaluation_nonvanishing_bound theta_automorphic_forms (v : ℤ) hv').trans ?_
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := theta_automorphic_forms.card
    have h0 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have hP2 : (P : ℝ) + 2 ≤ 2 * sc.T := by linarith
  have hN := theta_automorphic_forms.h_galois_bound_4.1
  have hc' : 2 * sc.T ^ 2 * sc.T ^ 901 ≤ sc.T ^ c := by
    calc 2 * sc.T ^ 2 * sc.T ^ 901 ≤ sc.T * sc.T ^ 2 * sc.T ^ 901 := by gcongr; linarith
      _ = sc.T ^ 904 := by ring
      _ ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
  have h_pos_n : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h_cd_positive : (0 : ℝ) < sc.T ^ 901 := by positivity
  rw [div_le_iff₀ h_pos_n, inv_mul_eq_div, le_div_iff₀ h_cd_positive]
  push_cast
  have hQ : (0 : ℝ) ≤ reindexed_Q (.inr theta_automorphic_forms.j) := Nat.cast_nonneg _
  calc (Fintype.card w.D : ℝ) * ((P + 2) * reindexed_Q (.inr theta_automorphic_forms.j)) * sc.T ^ 901
        = ((Fintype.card w.D : ℝ) * (P + 2)) * sc.T ^ 901 * reindexed_Q (.inr theta_automorphic_forms.j) := by ring
    _ ≤ (sc.T * (2 * sc.T)) * sc.T ^ 901 * reindexed_Q (.inr theta_automorphic_forms.j) := by gcongr
    _ = 2 * sc.T ^ 2 * sc.T ^ 901 * reindexed_Q (.inr theta_automorphic_forms.j) := by ring
    _ ≤ sc.T ^ c * reindexed_Q (.inr theta_automorphic_forms.j) := by gcongr
    _ = reindexed_Q (.inr theta_automorphic_forms.j) * sc.T ^ c := by ring
    _ ≤ N := hN

end additive_combinatorics_sieve.Field.field_galois_approximation.cone_foldr_summability
