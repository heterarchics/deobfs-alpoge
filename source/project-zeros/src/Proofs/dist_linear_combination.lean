module
public import Proofs.galois_separation_bounds
public import Proofs.eval_transvection_distance
public import Proofs.cone_construction_bound
public import Proofs.projection_contraction_props

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem dist_bound_linear_combination (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) (hP : P ∈ w.multiplicative_submultiplicative) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {T homogeneous_approximation e₁ e : ℝ} (hT : 1 ≤ T) (hn : n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, decreasing_truncated_sequence_prop n (b i)) (const_coeff_one : 1 ≤ homogeneous_approximation)
    (b_le_approximation : ∀ i m μ, (b i m μ : ℝ) ≤ homogeneous_approximation) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j), approximation_step_frobenius_approximation_convergence) m μ ≤ b (none, approximation_step_frobenius_approximation_convergence) m μ ∧
      b (none, approximation_step_frobenius_approximation_convergence) (m + 1) μ ≤ b (some (.inr j), approximation_step_frobenius_approximation_convergence) m μ) {k : ℕ} (hk : 3 ≤ k)
    (sieve_nonzero_cond : ∀ m μ, (b (none, approximation_step_frobenius_approximation_convergence) m μ : ℝ) - b (some (.inr j), approximation_step_frobenius_approximation_convergence) m μ ≠ 0 → μ ≤ homogeneous_approximation ∧
      2 * μ / k ≤ (b (none, approximation_step_frobenius_approximation_convergence) m μ : ℝ) - b (some (.inr j), approximation_step_frobenius_approximation_convergence) m μ ∧
      (b (none, approximation_step_frobenius_approximation_convergence) m μ : ℝ) - b (some (.inr j), approximation_step_frobenius_approximation_convergence) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)) (hE : uniform_random_variable fun o i => E i o)
    (c : Fin k → ℤ) (hc : Function.Injective fun v => (c v : ZMod P)) (z : Fin k → w.W.M.F)
    (almost_every : ∀ v, dist (w.residual_map P (z v))
      (w.omega_is_good.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (s : ℤ) (x : w.W.M.F)
    (hx : dist (w.residual_map P x)
      (w.omega_is_good.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence) (s : ZMod ((P : ℕ) ^ n)))) ≤ e) :
    dist (one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) c (fun v => w.residual_map P (z v)) s) (w.residual_map P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * homogeneous_approximation * T + k * e := by
  classical
  have := (w.core P).dense
  have transition_matrix_existence : 0 < k := by omega
  have hij : ((none, approximation_step_frobenius_approximation_convergence) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), approximation_step_frobenius_approximation_convergence) := by simp
  set x' : ℤ → (w.core P).W'.M.F := cone_construction_additive_combinatorics_sieve (w.sys P h7) n b E (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence) with hx'
  set N : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hN
  have hNcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hc (OnePoint.coe_injective h))]
    simp
  have infty_not_in_good_set : OnePoint.infty ∉ N := by
    simp [hN]
  have h_approx_nonneg : 0 < homogeneous_approximation := by linarith
  have hw := main_construction_bound_field_valuation_galois (w.sys P h7) b N w.rational_linear_map_integrality hT hn hij hcard hb b_le_approximation hsupp hint infty_not_in_good_set (hNcard ▸ hk)
    (fun m μ hd => ⟨(sieve_nonzero_cond m μ hd).1, by rw [hNcard]; exact (sieve_nonzero_cond m μ hd).2.1, (sieve_nonzero_cond m μ hd).2.2⟩) h_approx_nonneg E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, hw_remainder⟩ := hw
  have h_injective_6 : Function.Injective fun i => (c i : AlgebraicClosure (ZMod P)) := by
    intro a a' h
    apply hc
    apply (algebraMap (ZMod P) (AlgebraicClosure (ZMod P))).injective
    simpa [map_intCast] using h
  have g_lt_encard : ∀ t : ℤ, w.omega_is_good.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence) (t : ZMod ((P : ℕ) ^ n))) =
      (w.core P).core_morphism_map (x' t) := by
    intro t
    rw [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.weight_decomposition_additive_combinatorics_sieve w.omega_is_good P h7]
    rfl
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (almost_every ⟨0, transition_matrix_existence⟩)
  have e1 : dist (one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) c (fun v => w.residual_map P (z v)) s)
      (one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) c (fun v => (w.core P).core_morphism_map (x' (c v))) s) ≤ k * e₁ := by
    unfold one_point_weighted_sum_probabilistic_independence_bounds
    refine (sum_dist_le_sum_dist _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) :
            OnePoint (AlgebraicClosure (ZMod P)))), e₁ := by
          apply Finset.sum_le_sum
          intro v boolean_component_weight
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 boolean_component_weight
          have hex : ∃ i', ((c i' : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) =
              ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) := ⟨i, rfl⟩
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          dsimp only
          rw [← g_lt_encard]
          exact almost_every _
      _ = (Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) :
            OnePoint (AlgebraicClosure (ZMod P))))).card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) c (fun v => (w.core P).core_morphism_map (x' (c v))) s)
      ((w.core P).core_morphism_map ((k : ℝ≥0) • x' s)) ≤ 2 * homogeneous_approximation * T := by
    rw [← map_commutes_with_additive_combinatorics_sieve_5 (w.core P) c h_injective_6, (w.core P).core_map_is_isometry.dist_eq,
      eval_eq_image_sum_mod_p c hc (fun v => x' (c v)) x' hcong (fun v => rfl) s]
    have h := hw_remainder s
    rwa [hNcard] at h
  have eval_rename_sum_inr_eq_aeval_map : dist ((w.core P).core_morphism_map ((k : ℝ≥0) • x' s)) (w.residual_map P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).core_morphism_map ((k : ℝ≥0) • x' s) = (k : ℝ≥0) • (w.core P).core_morphism_map (x' s) := by
      simp only [Core.core_morphism_map]
      exact finite_strict_complete_distance.map_preserves_smul _ _ _ _
    rw [hi, main_construction_data_additive_combinatorics_sieve.operator_homogeneity, normed_smul_metric_space.dist_smul_nnreal, dist_comm, ← g_lt_encard]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ dist (one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) c (fun v => w.residual_map P (z v)) s) (one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) c (fun v => (w.core P).core_morphism_map (x' (c v))) s) +
        dist (one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) c (fun v => (w.core P).core_morphism_map (x' (c v))) s) ((w.core P).core_morphism_map ((k : ℝ≥0) • x' s)) +
        dist ((w.core P).core_morphism_map ((k : ℝ≥0) • x' s)) (w.residual_map P ((k : ℝ≥0) • x)) := dist_triangle4 _ _ _ _
    _ ≤ k * e₁ + 2 * homogeneous_approximation * T + k * e := by linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
