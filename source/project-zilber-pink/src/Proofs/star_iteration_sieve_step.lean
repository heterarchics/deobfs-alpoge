module

public import Proofs.efficient_domain_existence
import Proofs.permutation_cost_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev integral_power_series_subring (D automorphic_data_structure_automorphic_equivariance_bounds : Type) :=
  Σ q : m_def D automorphic_data_structure_automorphic_equivariance_bounds ⊕ hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds, Fin (q.elim (fun _ => 640) fun _ => 1279)

open entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays.germ_abbrev in
theorem star (D automorphic_data_structure_automorphic_equivariance_bounds : Type) [Fintype D] [Fintype automorphic_data_structure_automorphic_equivariance_bounds] (c : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c', ∀ (𝒜 : augmented_filter_structure) (X : Type) [Fintype X] (π : D → Equiv.Perm X) nR N K (B : ℕ) (Ψ : ℝ),
    𝒜.base_change_data → 𝒜.k < 𝒜.km →
    evaluation_structure_derivation_wronskian_galois_invariance 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) →
    efficient_domain_existence 𝒜 c nR N (fun (k : D × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds) b o => (perm_cond_apply π k.1 b o, cond b k.2.2 k.2.1)) K Ψ →
    c' * (K + 1) < 𝒜.z → card X * card (D × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds) * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb →
    c' * card X * 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms c' ≤ 𝒜.nb →
    efficient_domain_existence (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X))
      (fun (k : integral_power_series_subring D automorphic_data_structure_automorphic_equivariance_bounds) b => eval_theta π k.1 b)
      (c' * (K + 1)) ((1 + δ) * (Ψ / 640) + c' * card X + c' * (𝒜.z * 𝒜.σ₁)) := by
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) * (14 * c + 1400 + 2) + (14 * c + 1400) := ⟨_, rfl⟩
  obtain ⟨ε, hε0, h_eps_sq_eq_one⟩ : ∃ ε : ℝ, 0 < ε ∧ (1 + ε) ^ 2 = 1 + δ :=
    ⟨√(1 + δ) - 1, by simpa using Real.sqrt_lt_sqrt zero_le_one (by linarith : 1 < 1 + δ),
      by simpa using Real.sq_sqrt (by linarith : 0 ≤ 1 + δ)⟩
  obtain ⟨t, ht⟩ := exists_nat_ge (1 + δ + 2 * (1 + ε) * (1 + ε⁻¹))
  obtain ⟨c₂, hc₂⟩ := norm (m_def D automorphic_data_structure_automorphic_equivariance_bounds ⊕ hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) (Fin 5) summand_weight (by rintro (_ | _) <;> simp)
    (card (m_def D automorphic_data_structure_automorphic_equivariance_bounds) * (c₁ + 2) + card (good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds × good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds) + card (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds × Fin 4) + 22 * c₁ + 7000)
    hε0
  obtain ⟨c', hc'⟩ : ∃ c', c' = 2 * c₂ + 40 + t * card (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) + 4 * card (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) + t +
    card (good_structure_bundle D automorphic_data_structure_automorphic_equivariance_bounds) + c := ⟨_, rfl⟩
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ ok hk hX h_contradiction hz hB hnR hnb => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, scaled_ker_projection, V, hR, hV, hS, hO, hK, hΨ⟩ := h_contradiction
  obtain ⟨A, ⟨ψ, hψ, h_psi_eq_phi⟩, hA⟩ := hX
  have h2K : 2 * (K + 1) ≤ c' * (K + 1) := Nat.mul_le_mul_right _ (by omega)
  have h_valuation_power : K < 𝒜.z := by omega
  have hzs : 𝒜.z ≤ 𝒜.Γ.weight_function_sieve_bilinear_intersection_axioms c' := (Nat.le_self_pow (by omega) _).trans gamma_weight_function_power_bound
  obtain ⟨V', hV', hS'⟩ := three_term_max_bound ok hk hψ hV (fun _ _ _ => (hK ..).trans h_valuation_power.le)
    (hR.trans hnR)
    (le_trans (by
      rw [Fintype.card_prod, mul_comm (card X)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (gamma_monotone_bounded_approximation_arrays (by omega))) hnb)
    (le_trans (by
      rw [Fintype.card_prod _ (Fin _), Fintype.card_prod (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) X, Fintype.card_fin]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hzs) hnb) hS
  set bit := fun u b => (.inr (u, b) : R ⊕ ((hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds × X) × Fin 𝒜.z) × (Bool ⊕ Unit))
  set n' := fun k o (ω : R ⊕ ((hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds × X) × Fin 𝒜.z) × (Bool ⊕ Unit) → F) =>
    n k o fun r => ω (.inl r)
  have quadratic_form_real_part_nonnegativity : ∀ k o, with_gamma_bound 𝒜.Γ c (n' k o) := fun k o => (hO k o).comp Sum.inl
  have hμ : ∀ o, with_gamma_bound 𝒜.Γ c₁ (filter_mul_step n' bit o) := fun o => by rw [hc₁]; exact main_lemma bit o quadratic_form_real_part_nonnegativity
  have ho : ∀ o, with_gamma_bound 𝒜.Γ c₁ fun ω => opt (filter_mul_step n' bit o ω) := fun o => (hμ o).map opt
  have is_min_on_point : ∀ k o ω, n' k o ω ≤ K := fun _ _ _ => hK ..
  have hr : ∀ ω o g row, (filter_mul_step n' bit o ω g).2 row ≤ 8 * quarter_min (filter_mul_step n' bit o ω g).1 := fun ω o g _ =>
    cardinality_upper_bound_group_permutation_cost_bounds ((Nat.div_le_self _ _).trans ((min_le_left _ _).trans ((is_min_on_point _ o ω).trans h_valuation_power.le)))
  have h_sqfree_bound : c₂ * (2 * K + 1) ≤ c' * (K + 1) := by
    nlinarith [Nat.mul_le_mul_right (K + 1) (show 2 * c₂ ≤ c' by omega)]
  have main_implication_13 := complexity_bound_with_equality_constraint (𝒜 := 𝒜.next 1) ho (by intros; rfl) (row_update_pair hA h_psi_eq_phi hμ is_min_on_point
    (by show 2 * K ≤ 𝒜.z; omega) (fun ω h => height_one_inv_le_two (hΨ _ (sigma_bound_preserved_under_inl h)) hB) hS')
  refine (hc₂ (𝒜.next 1) X X _ _ (eval_theta π · ·)
    (fun q p o ω => extract_witness_from_existential_bounded_field_degree_framework π cl (n' · · ω) (filter_mul_step n' bit · ω) (fun o => opt (filter_mul_step n' bit o ω)) q p o)
    (2 * K) _ (3 * B) _ _ _ hV' (fun _ _ => Equiv.injective _)
    (fun q p o => (measure_bound_for_composite_construction (fun _ _ => (quadratic_form_real_part_nonnegativity ..).mono (by omega)) hμ ho q p o).mono (by omega))
    (main_implication_13.mono (by omega) le_rfl) (fun q p o ω => exp_poly_monotone (by intros; rfl) (hr ω) (is_min_on_point · · ω) q p o)
    (h_sqfree_bound.trans_lt hz)
    (fun ω h => (triple_sum_first_component_bound (by intros; rfl) (hr ω)).trans
      (Nat.mul_le_mul_left 3 (height_one_inv_le_two (hΨ _ (sigma_bound_preserved_under_inl h)) hB)))
    (fun ω h => weighted_sum_of_squares_bound_group_permutation_cost_bounds (bit := bit) hε0 (fun k o => (is_min_on_point k o ω).trans h_valuation_power.le)
      (sigma_bound_for_inr_with_bool h) (hΨ _ (sigma_bound_preserved_under_inl h)))).mono (by omega) ?_ ?_ h_sqfree_bound ?_
  · rw [Fintype.card_sum (α := R), Fintype.card_prod _ (Bool ⊕ Unit), Fintype.card_prod _ (Fin _),
      Fintype.card_prod (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) X, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool,
      Fintype.card_unit]
    nlinarith [Nat.mul_le_mul_right (card X * 𝒜.z) (show 3 * card (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) ≤ c' by omega)]
  · nlinarith [Nat.mul_le_mul_right B (show 31 ≤ c' by omega),
      Nat.mul_le_mul_right (card X) (show 4 * card (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) ≤ c' by omega)]
  · have hw : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁ := by positivity
    nlinarith [congrArg (· * (Ψ / 640 + card (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) * card X)) h_eps_sq_eq_one,
      mul_le_mul_of_nonneg_right
        (show 1 + δ ≤ t by linarith [show 0 ≤ 2 * (1 + ε) * (1 + ε⁻¹) by positivity])
        (by positivity : (0 : ℝ) ≤ card (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) * card X),
      mul_le_mul_of_nonneg_right (show 2 * (1 + ε) * (1 + ε⁻¹) ≤ t by linarith) hw,
      mul_le_mul_of_nonneg_right (show (c₂ : ℝ) + t * card (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) ≤ c' by
        exact_mod_cast (by omega : c₂ + t * card (hypothesis_structure_nonzero_weights D automorphic_data_structure_automorphic_equivariance_bounds) ≤ c')) (Nat.cast_nonneg (card X)),
      mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ c' by exact_mod_cast (by omega : t ≤ c')) hw]
end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
