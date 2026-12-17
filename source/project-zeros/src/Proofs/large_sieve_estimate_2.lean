module

public import Proofs.combinatorial_prime_encoding
public import Proofs.fiberwise_sieve_bound
public import Proofs.shifted_index_weight_bounds
public import Proofs.reindex_bound_preservation

@[expose] public section

namespace spectral_character_approximation.prime_sum_bounded_measurable

open additive_combinatorics_sieve additive_combinatorics_sieve.Field.field_galois_approximation
open scoped NNReal

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem monotonicity_of_prime_sum_bounded_measurable {w : main_construction_data_additive_combinatorics_sieve L} {σ : Type} [Fintype σ] [DecidableEq σ] {sc : sieve_parameter_context} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.valuation_lifting sc (q α) (a α)}
    {R R' D D' ε ε' : ℝ} (left_kernel_of_one_minus_eps : large_sieve_condition w J R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    large_sieve_condition w J R' D' ε' := by
  intro X hX
  obtain ⟨y, hy, hd⟩ := left_kernel_of_one_minus_eps X hX
  exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hR, hy.ht.trans hD⟩,
    hd.trans (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))⟩

noncomputable def exponential_decay_factor (h η : ℝ) (K s ideal_witness : ℕ) : ℝ :=
  h * Real.exp ((((K : ℤ) - s - ideal_witness : ℤ) : ℝ) * η)

theorem cardinality_equality_via_truncation {K s ideal_witness : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (G : ℤ → ℕ)
    (hG : ∀ k, G k ≠ 0 → 0 ≤ k ∧ k < ideal_witness) (hs : s + ideal_witness ≤ K) :
    grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (shifted_reversed_index K s (reversed_projection ideal_witness G))) h η =
      grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved G) (exponential_decay_factor h η K s ideal_witness) η := by
  have e : reversed_projection ideal_witness G = fun j : ℕ => G ((ideal_witness : ℤ) - 1 - j) := rfl
  rw [e, reverse_index_prime_sum_bounded_measurable K s ideal_witness G hG hs, exponential_decay_factor, ← evaluation_shift_commutes (grid_function_type.exists_J_prime_halved G) hh hη]
  rfl

theorem cardinality_equality_for_data_construction (D : combinatorial_data_prime_sum_bounded_measurable F) (e : ι → F) (num start : ι → ℕ) (approximation_step_frobenius_approximation_convergence : ι → (L ≃ₐ[ℚ] L))
    {K ideal_witness : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < ideal_witness) (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < ideal_witness)
    (hs : ∀ k, start k + ideal_witness ≤ K) (k : ι) (a : F) (r : Fin (D.Q (num k)))
    (ν : Fin (D.power_bound_property (num k)) ⊕ Fin (D.centralizer_extension (num k))) (τ' : L ≃ₐ[ℚ] L) :
    grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (shifted_reversed_index K (start k) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness ⟨k, a, r, ν⟩ τ'))) h η =
      grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (galois_indexed_function L (D.g (num k)) (D.g' (num k)) (approximation_step_frobenius_approximation_convergence k) ν τ'))
        (exponential_decay_factor h η K (start k) ideal_witness) η := by
  have hG : ∀ i, galois_indexed_function L (D.g (num k)) (D.g' (num k)) (approximation_step_frobenius_approximation_convergence k) ν τ' i ≠ 0 → 0 ≤ i ∧ i < ideal_witness := by
    intro i hi
    rcases ν with t | t
    · simp only [galois_indexed_function] at hi
      split_ifs at hi with hτ
      · exact hg _ _ _ hi
      · exact absurd rfl hi
    · exact hg' _ _ _ _ hi
  have left_kernel_of_one_minus_eps : coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness ⟨k, a, r, ν⟩ τ' =
      reversed_projection ideal_witness (galois_indexed_function L (D.g (num k)) (D.g' (num k)) (approximation_step_frobenius_approximation_convergence k) ν τ') := by
    rcases ν with t | t
    · simp only [coefficient_function, galois_indexed_function]
      split_ifs <;> rfl
    · rfl
  rw [left_kernel_of_one_minus_eps]
  exact cardinality_equality_via_truncation hh hη _ hG (hs k)

def sigma_type_reindexing_equiv (D : combinatorial_data_prime_sum_bounded_measurable F) (num : ι → ℕ) :
    (Σ b : (Σ k : ι, F × Fin (D.Q (num k))), Fin (D.power_bound_property (num b.1)) ⊕ Fin (D.centralizer_extension (num b.1))) ≃ extended_index_type_prime_sum_bounded_measurable D num where
  toFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩
  invFun n := ⟨⟨n.1, n.2.1, n.2.2.1⟩, n.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem transport_of_along_function_equality {w : main_construction_data_additive_combinatorics_sieve L} {σ : Type} [Fintype σ] [DecidableEq σ] {sc : sieve_parameter_context} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a a' : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (h_idempotent_9 : a = a') {R D ε : ℝ}
    (hP : ∀ J' : ∀ α, w.valuation_lifting sc (q α) (a' α), large_sieve_condition w J' R D ε) (J : ∀ α, w.valuation_lifting sc (q α) (a α)) :
    large_sieve_condition w J R D ε := by
  subst h_idempotent_9
  exact hP J

theorem main_estimate_assembly (D : combinatorial_data_prime_sum_bounded_measurable F) (e : ι → F) (num start : ι → ℕ) (approximation_step_frobenius_approximation_convergence : ι → (L ≃ₐ[ℚ] L))
    {K ideal_witness : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < ideal_witness) (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < ideal_witness)
    (hs : ∀ k, start k + ideal_witness ≤ K) (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (q : ℕ) [NeZero q] {R ε : ℝ}
    (iterated_partial_deriv_iterated_derivations_taylor_expansion : ι → ℝ)
    (hcol : ∀ k, ∀ J : ∀ ν : Fin (D.power_bound_property (num k)) ⊕ Fin (D.centralizer_extension (num k)), w.valuation_lifting sc ((fun _ => q) ν)
        fun τ' => grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (galois_indexed_function L (D.g (num k)) (D.g' (num k)) (approximation_step_frobenius_approximation_convergence k) ν τ'))
          (exponential_decay_factor h η K (start k) ideal_witness) η,
      large_sieve_condition w J R (iterated_partial_deriv_iterated_derivations_taylor_expansion k) ε)
    (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hRT : (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * R ≤ sc.T)
    (hN : (Fintype.card (extended_index_type_prime_sum_bounded_measurable D num) : ℝ) ≤ sc.T) (supported_by_k_3 : w.supported_by_K_only ^ 10 ≤ sc.T)
    (hΛ : sc.T ^ 40 ≤ sc.ω.Λ)
    (J : ∀ n : extended_index_type_prime_sum_bounded_measurable D num, w.valuation_lifting sc ((fun _ => q) n) fun τ' =>
      grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (shifted_reversed_index K (start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness n τ'))) h η) :
    large_sieve_condition w J (2 * w.supported_by_K_only * Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) * R + 1)
      (∑ k, (Fintype.card F * D.Q (num k) : ℕ) * iterated_partial_deriv_iterated_derivations_taylor_expansion k + w.supported_by_K_only * sc.T ^ 3)
      (4 * w.supported_by_K_only * (ε + 1 / sc.T)) := by
  have hb : ∀ b : (Σ k : ι, F × Fin (D.Q (num k))),
      large_sieve_condition w (fun ν : Fin (D.power_bound_property (num b.1)) ⊕ Fin (D.centralizer_extension (num b.1)) => J (sigma_type_reindexing_equiv D num ⟨b, ν⟩)) R (iterated_partial_deriv_iterated_derivations_taylor_expansion b.1) ε := by
    rintro ⟨k, x, r⟩
    refine transport_of_along_function_equality L (a' := fun ν τ' => grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved
      (galois_indexed_function L (D.g (num k)) (D.g' (num k)) (approximation_step_frobenius_approximation_convergence k) ν τ')) (exponential_decay_factor h η K (start k) ideal_witness) η) ?_ (hcol k) _
    funext ν τ'
    exact cardinality_equality_for_data_construction L D e num start approximation_step_frobenius_approximation_convergence hh hη hg hg' hs k x r ν τ'
  have hN' : (Fintype.card (Σ b : (Σ k : ι, F × Fin (D.Q (num k))),
      Fin (D.power_bound_property (num b.1)) ⊕ Fin (D.centralizer_extension (num b.1))) : ℝ) ≤ sc.T := by
    rw [Fintype.card_congr (sigma_type_reindexing_equiv D num)]
    exact hN
  have hS := fiberwise_to_total_sieve_bound w (fun b ν => J (sigma_type_reindexing_equiv D num ⟨b, ν⟩)) (fun b => iterated_partial_deriv_iterated_derivations_taylor_expansion b.1) hR hε hRT hN' supported_by_k_3 hΛ hb
  have hsum : ∑ b : (Σ k : ι, F × Fin (D.Q (num k))), iterated_partial_deriv_iterated_derivations_taylor_expansion b.1 =
      ∑ k, ((Fintype.card F * D.Q (num k) : ℕ) : ℝ) * iterated_partial_deriv_iterated_derivations_taylor_expansion k := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at hS
  exact reindex_preserves_large_sieve_bound.reindex_preserves_bound (sigma_type_reindexing_equiv D num) J hS

end spectral_character_approximation.prime_sum_bounded_measurable
