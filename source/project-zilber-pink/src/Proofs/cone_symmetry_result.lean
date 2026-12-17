module

public import Proofs.cone_construction_error_bound
public import Proofs.energy_decomposition_bound
public import Proofs.cone_defect_entropy
public import Proofs.equivalence_independence_exchange

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D)
  {n : ℕ} {T poly_bounded_at lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))


private theorem cone_symmetry {n : ℕ} (E₁ E₂ : saturation_set → ZMod (p ^ n)) : Cone.cone_relation E₁ E₂ OnePoint.infty E₂ E₁ := by
  refine ⟨!![0, 1; 1, 0], ?_, ?_, ?_, 1, fun ω => ?_⟩
  · simp [Matrix.det_fin_two]
  · funext ω; simp [linear_combination_of_evaluations, Fin.sum_univ_two]
  · funext ω; simp [linear_combination_of_evaluations, Fin.sum_univ_two]
  · simp [one_point_linear_combo]

open Classical in
theorem main_construction_result_additive_combinatorics_sieve (hW : prime_interval_and_condition_prop) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ poly_bounded_at)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (infty_not_in_good_set : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (sieve_nonzero_cond : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ poly_bounded_at)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_scaling_factor : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    {M : ℕ} [NeZero M] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [Fintype hp_decomp] (X : saturation_set → ZMod M) (T₀ : saturation_set → witt_vector_root_data) (T₁ : saturation_set → hp_decomp)
    (h_norm_le_t : proper_analytic_action_data fun ω => (X ω, T₀ ω, T₁ ω)) (hM : (M : ℝ) ≤ Real.exp T)
    (h_diff_in_ideal : (Fintype.card witt_vector_root_data : ℝ) ≤ Real.exp T) (h_one_le_norm : (Fintype.card hp_decomp : ℝ) ≤ Real.exp T)
    (V : Option (σ₀ ⊕ σ₁) → saturation_set → ℤ) (hV : V none = inv_apply_2 X)
    (v_bound : ∀ a, Loc (V (some (.inl a))) ∧ measurable_wrt (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ measurable_wrt (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod (p ^ n)) (hE : valid_modular_assignment τ E V) :
    let x := cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j))
    ∀ r, p_adic_norm_formula (fibonacci_map_zmod_p p N (one_point_elim_weight x) r) ^ 2 + 2 * N.card * (hi * cone_sum_additive_combinatorics_sieve_3 p n (fun b' : σ₁ => b (some (.inr b'))) +
        sum_range_truncated_energy p n (b none) (b (some (.inr j)))) - error_term_bound_additive_combinatorics_sieve poly_bounded_at T τ (Fintype.card (Option (σ₀ ⊕ σ₁))) N.card ≤
      p_adic_norm_formula (fibonacci_map_zmod_p p (insert OnePoint.infty N) (Function.update (one_point_elim_weight x) OnePoint.infty (hi.toNNReal • gamma_condition W T₁)) r) ^ 2 := by
  intro x r
  obtain ⟨E', Δ, Z, h_k_exists_3, one_point_weighted_sum_probabilistic_independence_bounds, hA, h1, h2⟩ := cone_defect_entropy_bounds.main_exchange_estimate_cone_defect_entropy_bounds S j b N hW hT hn hcard hb b_le_approximation hsupp infty_not_in_good_set hk hlo hlh hhi hτ h_scaling_factor
    X T₀ T₁ h_norm_le_t hM h_diff_in_ideal h_one_le_norm V hV v_bound hV₁ E hE
  have hnum := cone_defect_entropy_bounds.main_lower_bound_on_entropy_defect (T := T) (poly_bounded_at := poly_bounded_at) (lo := lo) (hi := hi) j b N hW hT hn hb b_le_approximation hsupp hint hk sieve_nonzero_cond
    hlo hlh hhi
  have hint' : ∀ m, ∀ μ ∈ support_interval p, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ :=
    fun m μ _ => hint m μ
  have hd : ∀ m, ∀ μ ∈ support_interval p, b none m μ = b (some (.inr j)) m μ ∨
      (2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
    · left
      have : (b none m μ : ℝ) = b (some (.inr j)) m μ := by linarith
      exact_mod_cast this
    · right
      exact (sieve_nonzero_cond m μ h0).2
  have hex := energy_bound_with_update S none (some (.inr j)) b N hW (by simp) hb hint' hd infty_not_in_good_set hk E' h_k_exists_3 infty_not_in_good_set
    (cone_symmetry (E' none) (E' (some (.inr j)))) one_point_weighted_sum_probabilistic_independence_bounds
    ((Finset.univ.erase j).image (fun b' : σ₁ => (some (.inr b') : Option (σ₀ ⊕ σ₁)))) (by simp) (by simp)
    (by
      intro α hα
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hα
      obtain ⟨b', hb', rfl⟩ := hα
      obtain ⟨Δ', Z', h_coeff_eq_15, h2', h_g3_fixed⟩ := hA b' hb'
      exact ⟨Δ', Z', h_coeff_eq_15, h_g3_fixed, h2'⟩)
    hi.toNNReal r
  have hsum : ∑ α ∈ (Finset.univ.erase j).image (fun b' : σ₁ => (some (.inr b') : Option (σ₀ ⊕ σ₁))),
      Cone.lift_sum_formula p n (b α) = ∑ b' ∈ Finset.univ.filter (· ≠ j), Cone.lift_sum_formula p n (b (some (.inr b'))) := by
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]
    congr 1
    ext b'
    simp
  rw [hsum] at hex
  rw [cone_defect_entropy_bounds.cone_norm_invariance] at hex ⊢
  rw [cone_defect_entropy_bounds.cone_norm_invariance] at hex ⊢
  have h_approx_nonneg : 0 ≤ poly_bounded_at := by linarith
  have hφ : 0 ≤ mutual_info_fano_fintype (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := Real.sqrt_nonneg _
  have iterated_tower_bounds_3 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have etale_lifting_3 : 0 ≤ poly_bounded_at ^ 2 * T ^ 4 * (1 + N.card ^ 2 * mutual_info_fano_fintype (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) := by
    positivity
  have h_busemann_retraction_2 : poly_bounded_at ^ 2 * T ^ 2 ≤ poly_bounded_at ^ 2 * T ^ 4 * (1 + N.card ^ 2 * mutual_info_fano_fintype (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) := by
    have : (1 : ℝ) ≤ 1 + N.card ^ 2 * mutual_info_fano_fintype (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := by
      have : 0 ≤ (N.card : ℝ) ^ 2 * mutual_info_fano_fintype (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := by positivity
      linarith
    calc poly_bounded_at ^ 2 * T ^ 2 ≤ poly_bounded_at ^ 2 * T ^ 4 := by gcongr
      _ = poly_bounded_at ^ 2 * T ^ 4 * 1 := by ring
      _ ≤ _ := by gcongr
  simp only [error_term_bound_additive_combinatorics_sieve]
  linarith

end additive_combinatorics_sieve
