module

public import Proofs.efficient_domain_existence
import Proofs.permutation_cost_bounds_2

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev nonvanishing_product_condition (D diagonal_structure : Type) :=
  Σ q : restricted_triple_subtype D diagonal_structure ⊕ full_data_transcendence_bounded_freeness D diagonal_structure, Fin (q.elim (fun _ => 640) fun _ => 1279)

open entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays.germ_abbrev in
theorem star (D diagonal_structure : Type) [Fintype D] [Fintype diagonal_structure] (c : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c', ∀ (𝒜 : augmented_filter_structure) (X : Type) [Fintype X] (π : D → Equiv.Perm X) nR N K (B : ℕ) (Ψ : ℝ), 𝒜.density_condition_good_points_density → 𝒜.k < 𝒜.km →
    sym_preimage_set 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) →
    efficient_domain_existence 𝒜 c nR N (fun (k : D × bounded_mv_polynomial_norm D diagonal_structure × bounded_mv_polynomial_norm D diagonal_structure) b o => (perm_cond_apply π k.1 b o, cond b k.2.2 k.2.1)) K Ψ →
    c' * (K + 1) < 𝒜.z → card X * card (D × bounded_mv_polynomial_norm D diagonal_structure × bounded_mv_polynomial_norm D diagonal_structure) * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb →
    c' * card X * 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms c' ≤ 𝒜.nb →
    efficient_domain_existence (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X)) (fun (k : nonvanishing_product_condition D diagonal_structure) b => perm_from_sum_and_group π k.1 b)
      (c' * (K + 1)) ((1 + δ) * (Ψ / 640) + c' * card X + c' * (𝒜.z * 𝒜.σ₁)) := by
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ (1 + ε) ^ 2 = 1 + δ :=
    ⟨√(1 + δ) - 1, sub_pos.2 (Real.lt_sqrt_of_sq_lt (by linarith)), by
      rw [add_sub_cancel, Real.sq_sqrt (by linarith)]⟩
  obtain ⟨t, ht⟩ := exists_nat_ge (1 + δ + 2 * ((1 + ε) * (1 + ε⁻¹)))
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card (full_data_transcendence_bounded_freeness D diagonal_structure) * (14 * c + 1400 + 2) + (14 * c + 1400) := ⟨_, rfl⟩
  obtain ⟨c₂, hn⟩ := norm (restricted_triple_subtype D diagonal_structure ⊕ full_data_transcendence_bounded_freeness D diagonal_structure) (Fin 5) summand_weight (by rintro (_ | _) <;> simp)
    (card (restricted_triple_subtype D diagonal_structure) * (c₁ + 2) + card (bounded_mv_polynomial_norm D diagonal_structure × bounded_mv_polynomial_norm D diagonal_structure) + card (full_data_transcendence_bounded_freeness D diagonal_structure × Fin 4) + 22 * c₁ + 7000) hε
  obtain ⟨c', hc'⟩ : ∃ c', c' = 2 * c₂ + 40 + (t + 4) * card (full_data_transcendence_bounded_freeness D diagonal_structure) + t + card (bounded_mv_polynomial_norm D diagonal_structure) + c := ⟨_, rfl⟩
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ ok hk ⟨A, ⟨ψ, hψ, hsplit⟩, hA⟩
    ⟨R, Λ, _, _, cl, n, approximation_step_frobenius_approximation_convergence, V, hR, h_approx_4, hst, h_approximation_6, hK, hΨ⟩ hz hB hnb log_height_upper_bound_height_bounds_and_monotonicity => ?_⟩
  have hG : 4 * card (full_data_transcendence_bounded_freeness D diagonal_structure) ≤ (t + 4) * card (full_data_transcendence_bounded_freeness D diagonal_structure) := Nat.mul_le_mul_right _ (by omega)
  have h_valuation_power : c₂ * (2 * K + 1) + 40 * (K + 1) ≤ c' * (K + 1) :=
    le_trans (by nlinarith) (Nat.mul_le_mul_right (K + 1) (by omega : 2 * c₂ + 40 ≤ c'))
  obtain ⟨V', inductive_step_v, s₁⟩ := dehomogenization ok hk hψ h_approx_4 (fun k o ω => (hK k o ω).trans (by omega)) (hR.trans hnb)
    (le_trans (by
      rw [Fintype.card_prod, mul_comm (card X)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (gamma_monotone_bounded_approximation_arrays (by omega))) log_height_upper_bound_height_bounds_and_monotonicity)
    (le_trans (by
      rw [Fintype.card_prod, Fintype.card_prod _ X]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (le_trans (cost_structure.fin.mono (by omega)) gamma_weight_function_power_bound)) log_height_upper_bound_height_bounds_and_monotonicity) hst
  obtain ⟨n', hn'⟩ : ∃ n' : bool_prod_fin_succ2 D diagonal_structure → X → (R ⊕ ((full_data_transcendence_bounded_freeness D diagonal_structure × X) × Fin 𝒜.z) × (Bool ⊕ Unit) → F) → ℕ,
    n' = fun k o ω => n k o fun r => ω (.inl r) := ⟨_, rfl⟩
  rw [← hn'] at s₁
  have gamma_bound_all : ∀ k o, with_gamma_bound 𝒜.Γ c (n' k o) := fun k o => hn' ▸ (h_approximation_6 k o).comp _
  have hK' : ∀ k o ω, n' k o ω ≤ K := fun k o ω => hn' ▸ hK ..
  have injectivity_proof : ∀ ω, good_basis_data 𝒜.σ₁ (extend_indexed_option approximation_step_frobenius_approximation_convergence (𝒜.P.i₀ + 𝒜.k)) ω → ∑ k, ∑ o, (n' k o ω : ℝ) ^ 2 ≤ Ψ :=
    fun ω hω => hn' ▸ hΨ _ (extend_option_preserves_relation hω)
  have hμ := fun o => hc₁ ▸ bound_for_group_permutation_cost_bounds (fun u b => Sum.inr (u, b)) o gamma_bound_all
  have row_at_label : ∀ ω o g row, (sigma_fst_U n' (fun u b => Sum.inr (u, b)) o ω g).2 row ≤
      8 * span_2 (sigma_fst_U n' (fun u b => Sum.inr (u, b)) o ω g).1 := fun ω o g row =>
    cardinality_upper_bound_group_permutation_cost_bounds (c := span_2 (count_pair (n' · · ω) o g)) (by have := count_bound_lemma (n := (n' · · ω)) o g; have := hK' (origin_point g) o ω; omega)
  have s₂ := germ_abbrev.cross_mul_eq (𝒜 := 𝒜.next 1) hA hsplit hμ hK' (by dsimp only; omega) (fun ω hω => parameter_q_positive (injectivity_proof ω hω) hB) s₁
  have s₃ := witness_equality_extension (𝒜 := 𝒜.next 1) (fun o => (hμ o).map opt) (fun _ _ _ => rfl) s₂
  refine (hn (𝒜.next 1) X X _ _ (fun q b => perm_from_sum_and_group π q b) _ (2 * K) _ (3 * B) _ _ V' inductive_step_v
    (fun q b => (perm_from_sum_and_group π q b).injective)
    (fun q p o => (measure_bound_composed_triple (fun k o => (gamma_bound_all k o).mono (by omega)) hμ (fun o => (hμ o).map opt) q p o).mono (by omega))
    (s₃.mono (by omega) le_rfl) (fun q p o ω => step_result_bound (fun _ _ => rfl) (row_at_label ω) (hK' · · ω) q p o)
    (by dsimp only; omega)
    (fun ω hω => (total_step_bound (fun _ _ => rfl) (row_at_label ω)).trans (Nat.mul_le_mul_left 3 (parameter_q_positive (injectivity_proof ω hω) hB)))
    fun ω hω => amplified_sum_of_squares_bound (𝒜 := 𝒜.next 1) hε (fun k o => (hK' k o ω).trans (by dsimp only; omega)) (right_injection_count_bound_group_permutation_cost_bounds hω)
      (injectivity_proof ω hω)).mono (by omega) ?_ ?_ (by omega) ?_
  · have : card (full_data_transcendence_bounded_freeness D diagonal_structure) * 3 ≤ c' := by omega
    rw [Fintype.card_sum, Fintype.card_prod,        Fintype.card_prod, Fintype.card_prod _ X, Fintype.card_fin,
      show card (Bool ⊕ Unit) = 3 by simp]
    nlinarith [Nat.mul_le_mul_right (card           X * 𝒜.z) this]
  · nlinarith [Nat.mul_le_mul_right B (by omega : 31 ≤ c'),
      Nat.mul_le_mul_right (card X) (by omega : 4 * card (full_data_transcendence_bounded_freeness D diagonal_structure) ≤ c')]
  · have pos : 0 ≤ (1 + ε) * (1 + ε⁻¹) := by positivity
    have h1 : ((1 + δ) * card (full_data_transcendence_bounded_freeness D diagonal_structure) + c₂ : ℝ) ≤ c' := by
      have : t * card (full_data_transcendence_bounded_freeness D diagonal_structure) + c₂ ≤ c' := by rw [add_mul] at hc'; omega
      refine le_trans ?_ (Nat.cast_le.2 this); push_cast; gcongr; linarith
    have h2 : (2 * ((1 + ε) * (1 + ε⁻¹)) : ℝ) ≤ c' :=
      le_trans (by linarith) (Nat.cast_le.2 (by omega : t ≤ c'))
    have h3 := mul_le_mul_of_nonneg_right h1 (card X).cast_nonneg
    have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)
    rw [← hεδ] at h3 ⊢
    dsimp only
    linarith

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
