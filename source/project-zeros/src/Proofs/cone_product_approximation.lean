module
public import Proofs.sieve_equidistribution_estimate
public import Proofs.cone_decomposition_validity
public import Proofs.cone_distance_bounds
public import Proofs.bilinear_form_entropy
public import Proofs.cone_module_symmetry_averaging

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.cone_approximation_and_weight_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

section sigma_type_of_fin_pairs

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

theorem zero_index_identity {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : binomial_power_matrix (0 : R) Z = Z := by
  have h1 : binomial_lower_triangular_matrix r (0 : R) = 1 := by
    ext i l
    simp only [binomial_lower_triangular_matrix, Matrix.one_apply]
    by_cases h : i = l
    · subst h
      simp
    · rw [if_neg h]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hl | hl
      · simp [zero_pow (Nat.sub_ne_zero_of_lt hl)]
      · simp [Nat.choose_eq_zero_of_lt hl]
  simp [binomial_power_matrix, h1]

theorem cone_product_decomposition (S : zeta_measure_structure D) {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (b : Φ → mono_data r)
    (hb : ∀ φ i, decreasing_truncated_sequence_prop n (b φ i)) {E : product_finite_type → Φ × Fin (r + 1) → ZMod (p ^ n)} (hE : uniform_random_variable E) :
    (span_of_finset_pairwise Finset.univ fun φ => Cone.cone_module_from_family S n (b φ) fun o l => E o (φ, l)) =
      Cone.cone_module_from_family S n (fun q => b q.1 q.2) E := by
  obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ := S.existence_orthogonal_cone_family (E := fun q o => E o q) hE
  have hu : ∀ q : Φ × Fin (r + 1), mollifier_function_construction S n (b q.1 q.2) (fun o => E o q) ∈ ℒ :=
    fun q => hmem q _ (additive_combinatorics_sieve.Cone.cone_construction_forms_cone S (hb q.1 q.2))
  rw [Cone.cone_module_from_family, convex_set_exists.finset_sum_fubini hu]
  rfl

end sigma_type_of_fin_pairs

theorem cone_approximation_error_bound_cone_approximation_and_weight_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m n : ℕ} (P : Nat.Primes)
    (a b : Φ → mono_data m) (ha : ∀ φ, all_satisfy_predicate n (a φ)) (hb : ∀ φ, all_satisfy_predicate n (b φ)) (c : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hab : ∀ φ i j μ, |(c : ℝ) * (a φ i j μ : ℝ) - (b φ i j μ : ℝ)| ≤ δ)
    {E : product_finite_type → Φ × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E) :
    dist (c • sieve_equidistribution.conditional_main_term (w := w) P n a E (some 0)) (sieve_equidistribution.conditional_main_term (w := w) P n b E (some 0)) ≤
      δ * Real.sqrt ((Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ))) := by
  have hX : 0 ≤ (Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ)) :=
    mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)))
  rw [show δ * Real.sqrt ((Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ))) =
      Real.sqrt (δ ^ 2 * ((Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ)))) by
    rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ]]
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · simp only [sieve_equidistribution.conditional_main_term, dif_neg h7, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, dist_self]
    exact Real.sqrt_nonneg _
  simp only [sieve_equidistribution.conditional_main_term, dif_pos h7, cone_family_by_option_int, cone_with_integer_shift, Int.cast_zero, zero_index_identity]
  rw [cone_product_decomposition _ a (fun φ => ha φ) hE, cone_product_decomposition _ b (fun φ => hb φ) hE,
    ← Cone.smul_rational_approximation_construction _ (fun q => ha q.1 q.2) c hE]
  have hA : ∀ q : Φ × Fin (m + 1), decreasing_truncated_sequence_prop n ((c • fun q : Φ × Fin (m + 1) => a q.1 q.2) q) :=
    fun q => galois_sieve_regularity.cone_scalar_mul_invariant (ha q.1 q.2) c
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  rw [Cone.transform_distance_formula_cone_evaluation_decomposition _ hA (fun q => hb q.1 q.2) hE]
  refine (Finset.sum_le_sum (g := fun _ => (n : ℝ) * (δ ^ 2 * Real.log (P : ℕ))) fun q _ => ?_).trans
    (le_of_eq ?_)
  · have h1 := Cone.step_function_structure_matrix_step_filtration_foundations.cone_distance_bound_cone_pair_construction_and_distance (p := (P : ℕ)) (hA q) (hb q.1 q.2) (δ := δ) fun j μ _ => by
      simpa [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul] using hab q.1 q.2 j μ
    rw [entropy_bilinear_form_identities.entropy_real_part] at h1
    exact h1
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

end spectral_character_approximation.main_sieve_estimate.cone_approximation_and_weight_bounds
