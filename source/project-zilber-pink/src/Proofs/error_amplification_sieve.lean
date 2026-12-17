module
public import Proofs.exceptional_set_density_sieve
public import Proofs.rational_approximation_monotonicity
public import Proofs.weighted_entropy_sections
public import Proofs.cone_evaluation_decomposition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

variable (w : main_construction_data_additive_combinatorics_sieve)

theorem main_construction_data_additive_combinatorics_sieve.dist_bound_nearby_mod_p (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a)
    (imaginary_part_inequality : ∀ m μ, a m μ ≤ 1) {E E' : saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data E) (h_k_exists_3 : proper_analytic_action_data E') {τ₀ T : ℝ}
    (hτ : probability_x (fun ω => E ω ≠ E' ω) ≤ τ₀) (h_tau0_nonneg : τ₀ ≤ 1 / 2) (hT : n * Real.log P ≤ T) :
    dist (w.span_membership_set P n a E) (w.span_membership_set P n a E') ≤ 4 * mutual_info_fano_fintype τ₀ T := by
  unfold main_construction_data_additive_combinatorics_sieve.span_membership_set
  split_ifs with h7
  · rw [(w.core P).core_map_is_isometry.dist_eq]
    have hm := Cone.cone_lipschitz_bound (w.sys P h7) ha (ϱ := 1) (fun μ _ => imaginary_part_inequality 0 μ) hE h_k_exists_3
    have h_local_analytic_frac : Loc fun ω => E ω - E' ω := by
      obtain ⟨I, hI⟩ := hE.1
      obtain ⟨I', hI'⟩ := h_k_exists_3.1
      refine ⟨I ∪ I', fun x y hxy => ?_⟩
      have h1 := hI fun i hi => hxy i (by simp [hi])
      have h2 := hI' fun i hi => hxy i (by simp [hi])
      show E x - E' x = E y - E' y
      rw [h1, h2]
    have hpr : (probability_x fun ω => E ω - E' ω ≠ 0) = probability_x fun ω => E ω ≠ E' ω := by
      congr 1
      funext ω
      exact propext sub_ne_zero
    have hF := entropy_bound_by_cardinality h_local_analytic_frac (0 : ZMod ((P : ℕ) ^ n))
    rw [hpr, ZMod.card, Nat.cast_pow, Real.log_pow] at hF
    have pi_ne_zero_2 : 0 ≤ probability_x fun ω => E ω ≠ E' ω := measureReal_nonneg
    have hb : Real.binEntropy (probability_x fun ω => E ω ≠ E' ω) ≤ Real.binEntropy τ₀ :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨pi_ne_zero_2, by linarith⟩ ⟨pi_ne_zero_2.trans hτ, by linarith⟩ hτ
    have nonvanishing_log_representation : 0 ≤ (n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    have hmul : (probability_x fun ω => E ω ≠ E' ω) * (n * Real.log P) ≤ τ₀ * T :=
      mul_le_mul hτ hT nonvanishing_log_representation (pi_ne_zero_2.trans hτ)
    calc dist (mollifier_function_construction (w.sys P h7) n a E) (mollifier_function_construction (w.sys P h7) n a E')
        ≤ 4 * ((1 : ℝ≥0) : ℝ) * √(H fun ω => E ω - E' ω) := hm
      _ ≤ 4 * mutual_info_fano_fintype τ₀ T := by
        rw [NNReal.coe_one, mul_one, mutual_info_fano_fintype]
        gcongr
        linarith
  · rw [dist_self]
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem main_construction_data_additive_combinatorics_sieve.permutation_encoding_structure.shift_error_bound {ω : prime_weight_structure} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (imaginary_part_inequality : ∀ m μ, a m μ ≤ 1)
    {q : ℕ} [NeZero q] {X : saturation_set → ZMod q} {x : w.A.M.F} {e τ τ' ε T : ℝ} (h : w.permutation_encoding_structure ω n a X x e τ ε)
    (hex : ∀ P ∈ ω.S, ∃ E : saturation_set → ZMod ((P : ℕ) ^ n), exceptional_set_density_prop τ E (inv_apply_2 X))
    (hT : ∀ P ∈ ω.S, n * Real.log P ≤ T) (hτ : τ + τ' ≤ 1 / 2) :
    w.permutation_encoding_structure ω n a X x (e + 4 * mutual_info_fano_fintype (τ + τ') T) τ' ε := by
  unfold main_construction_data_additive_combinatorics_sieve.permutation_encoding_structure at h ⊢
  refine prime_weight_structure.weight_exception_sum_bound.mono ω h le_rfl fun P hP hQ E' h_k_exists_3 => ?_
  obtain ⟨E, hE⟩ := hex P hP
  have hd := w.dist_bound_nearby_mod_p P ha imaginary_part_inequality hE.equiv_extension_preserves_injectivity h_k_exists_3.equiv_extension_preserves_injectivity (hE.relation_orthogonality h_k_exists_3) hτ (hT P hP)
  calc dist (w.A.field_map P x) (w.span_membership_set P n a E')
      ≤ dist (w.A.field_map P x) (w.span_membership_set P n a E) + dist (w.span_membership_set P n a E) (w.span_membership_set P n a E') := dist_triangle _ _ _
    _ ≤ e + 4 * mutual_info_fano_fintype (τ + τ') T := add_le_add (hQ E hE) hd

end additive_combinatorics_sieve
