module

public import Proofs.transfer_bound_refined_family
public import Proofs.approximation_exit_criterion
public import Proofs.slice_truncation_counting
public import Proofs.sieve_cone_construction
public import Proofs.shifted_grid_properties
public import Proofs.field_galois_approximation_2
public import Proofs.projection_contraction_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.main_sieve_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace decreasing_sequence_families

theorem scalar_mul_preserves_bound {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (c : ℝ≥0) : decreasing_truncated_sequence_prop n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hanti m μ) (by positivity)
  · simp [hz m hm']

theorem index_type_invariance {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ}
    {n : ℕ} (hS : 100 ≤ S) {q Q : ℕ} [NeZero q] (h_mem_3 : q ≤ Q) (h_det_norm_lower_bound : valuation_and_integral_element_tools ω S n q)
    (nonvanishing_log_representation : (Fintype.card w.D : ℝ) * Real.log Q ≤ S) (σ : Type) [Fintype σ] [DecidableEq σ] :
    w.parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : σ => q) ∧ w.parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : σ => Q) := by
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_q_le_q_4 : (q : ℝ) ≤ Q := by exact_mod_cast h_mem_3
  have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have h_pow_le_pow_48 : 4 * S ^ 20 ≤ S ^ 80 := by
    have h1 : (1 : ℝ) ≤ S ^ 60 := one_le_pow₀ (by linarith)
    have h2 : (4 : ℝ) ≤ S ^ 60 := by
      have : (100 : ℝ) ≤ S ^ 60 := le_trans hS (le_self_pow₀ (by linarith) (by norm_num))
      linarith
    have : S ^ 80 = S ^ 20 * S ^ 60 := by ring
    rw [this]
    nlinarith [pow_nonneg hS0 20]
  have hP : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := fun P hP => by
    have hb := h_det_norm_lower_bound P hP
    have h_find_spec : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
    calc 4 * (P : ℝ) ^ n * S ^ 20 = (P : ℝ) ^ n * (4 * S ^ 20) := by ring
      _ ≤ (P : ℝ) ^ n * S ^ 80 := mul_le_mul_of_nonneg_left h_pow_le_pow_48 h_find_spec
      _ ≤ q := by exact_mod_cast hb
  have hlq : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log zero_character_bounded_denominator h_q_le_q_4) hd) nonvanishing_log_representation
  exact ⟨fun _ => ⟨hlq, hP⟩, fun _ => ⟨nonvanishing_log_representation, fun P hP' => (hP P hP').trans h_q_le_q_4⟩⟩

end decreasing_sequence_families

set_option maxHeartbeats 800000

open Classical in
theorem combine_cases_map {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {S G : ℝ} (hreg : w.ultrafilter_growth_data sc.ω S G) (supported_by_k_3 : w.supported_by_K_only ≤ sc.T)
    (hST : S ≤ sc.T) (w_height_gap : sc.e ≤ S⁻¹ ^ 14) (h_tau_le_galois : sc.τ ≤ delta_i S) {N k M r g : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hr : r = 50 * k) (h_bound_instance : (2 : ℝ) ^ g ≤ S ^ ((1 : ℝ) / 4))
    (hcard : ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ (g + 1) ≤ S)
    (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ} (h_ball_bound_2 : parameter_conditions sc.ω sc.n k f β₀ h η)
    {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (h_c0_le_one_2 : c₀ ≤ 1) (h_inv_c_le_s : (c₀ : ℝ)⁻¹ ≤ S)
    {q : ℕ} [NeZero q] [NeZero (q * ⌈S ^ 20⌉₊ ^ (2 * g))] (h_det_norm_lower_bound : valuation_and_integral_element_tools sc.ω S sc.n q)
    (nonvanishing_log_representation : (Fintype.card w.D : ℝ) * Real.log (q * ⌈S ^ 20⌉₊ ^ (2 * g)) ≤ S)
    {B e : ℝ} (he₀ : 0 ≤ e) (he : (2 : ℝ) ^ g * (e + 3 * g / S) ≤ 1) (hB : B + g * S ^ 46 ≤ G)
    (hB' : (2 : ℝ) ^ g / (64 * k) * (B + g * S ^ 46) ≤ G) (τ : L ≃ₐ[ℚ] L)
    (hL : uniform_distribution_property w sc.ω S sc.n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
        c₀ • combined_weight_element_with_hbar (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2))
      (fun _ => q * ⌈S ^ 20⌉₊ ^ (2 * g)) B e)
    {σ : Type} [Fintype σ] [DecidableEq σ] (sign_eq_eval : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g) ≃ σ)
    {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ ν, w.valuation_lifting sc q (a ν)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hd : ∀ P ∈ sc.ω.S, ∑ i : σ × (L ≃ₐ[ℚ] L), additive_combinatorics_sieve.Cone.defect_log (P : ℕ) sc.n
        (slice (2 ^ g) (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h (sign_eq_eval.symm i.1).1.1
          (if i.2 = τ then (sign_eq_eval.symm i.1).1.2 else Fin.rev (sign_eq_eval.symm i.1).1.2)) (sign_eq_eval.symm i.1).2)
        (a i.1 i.2) ≤ ρ ^ 2) :
    ∀ X : ∀ ν, product_finite_type → vec_mod_q w.D q, uniform_random_variable (fun o ν => X ν o) →
      w.approximation_sequence (w.product_over_indexed_galois_families J X) (S ^ 3 / c₀) ((2 : ℝ) ^ g / (64 * k) * (B + g * S ^ 46) / c₀)
        (3 * ((2 : ℝ) ^ g / (64 * k) * (e + 3 * g / S) + 1 / S) / c₀ + ρ + 1) := by
  classical
  have h_height_bound_6 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_cast_nonneg_4 : (0 : ℝ) < 64 * k := by linarith
  have hermitian_matrix_eq : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_card_eq_8 : Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) = N * k * M * (r + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  have h_card_le_injective : Fintype.card σ = N * k * M * (r + 1) * 2 ^ g := by
    rw [← Fintype.card_congr sign_eq_eval, Fintype.card_prod, h_card_eq_8, Fintype.card_fin]
  have hg1 : (2 : ℝ) ≤ 2 ^ (g + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (g + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hK0 : (0 : ℝ) ≤ ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := Nat.cast_nonneg _
  have k_subset_s : ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) ≤ S :=
    le_trans (le_mul_of_one_le_right hK0 (by linarith)) hcard
  have card_bound_16 : Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) ≤
      N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [Fintype.card_prod, h_card_eq_8]
    calc N * k * M * (r + 1) * Fintype.card (L ≃ₐ[ℚ] L) =
        N * k * M * (r + 1) * 1 * Fintype.card (L ≃ₐ[ℚ] L) := by ring
      _ ≤ N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
        gcongr
        exact Nat.one_le_two_pow
  have card_product_eq_2 : Fintype.card (σ × (L ≃ₐ[ℚ] L)) = N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [Fintype.card_prod, h_card_le_injective]
  have card_product_fintype : Fintype.card ((((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) =
      N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [Fintype.card_prod, Fintype.card_prod, h_card_eq_8, Fintype.card_fin]
  have h_card_le_4 : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S :=
    le_trans (by exact_mod_cast card_bound_16) k_subset_s
  have h_sigma_in_s : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by rw [card_product_eq_2]; exact k_subset_s
  have card_product_le_s : (Fintype.card ((((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    rw [card_product_fintype]; exact k_subset_s
  have h_succ_embedding : (2 : ℝ) ^ (g + 1) * Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) ≤ S := by
    have h1 : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤
        ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := by exact_mod_cast card_bound_16
    have h2 : (0 : ℝ) ≤ 2 ^ (g + 1) := by positivity
    calc (2 : ℝ) ^ (g + 1) * Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L))
        ≤ 2 ^ (g + 1) * ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ (g + 1) := by ring
      _ ≤ S := hcard
  have h_local_property : 64 * (k : ℝ) ≤ S := by
    have hpos : 1 ≤ N * M * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hN hM) (pow_pos (by norm_num) g)) hermitian_matrix_eq
    have h_ker_finrank_eq : k * (r + 1) ≤ N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
      calc k * (r + 1) = k * (r + 1) * 1 := by ring
        _ ≤ k * (r + 1) * (N * M * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L)) := Nat.mul_le_mul_left _ hpos
        _ = N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by ring
    have km1_r_le_a : ((k * (r + 1) : ℕ) : ℝ) * 2 ≤ S := by
      have : ((k * (r + 1) : ℕ) : ℝ) ≤ ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := by
        exact_mod_cast h_ker_finrank_eq
      nlinarith
    rw [hr] at km1_r_le_a
    push_cast at km1_r_le_a
    nlinarith
  have h_mem_3 : q ≤ q * ⌈S ^ 20⌉₊ ^ (2 * g) :=
    le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ (Nat.ceil_pos.2 (pow_pos hS0 20)))
  have imaginary_part_lower : (Fintype.card w.D : ℝ) * Real.log ((q * ⌈S ^ 20⌉₊ ^ (2 * g) : ℕ) : ℝ) ≤ S := by
    push_cast
    exact nonvanishing_log_representation
  have h_good_regime := (decreasing_sequence_families.index_type_invariance (w := w) (ω := sc.ω) (n := sc.n) h_height_bound_6 h_mem_3 h_det_norm_lower_bound imaginary_part_lower
    (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g))).1
  have h_param_constraints_13 := (decreasing_sequence_families.index_type_invariance (w := w) (ω := sc.ω) (n := sc.n) h_height_bound_6 h_mem_3 h_det_norm_lower_bound imaginary_part_lower
    ((Fin N × Fin k × Fin M) × Fin (r + 1))).2
  have h_index_invariance := (decreasing_sequence_families.index_type_invariance (w := w) (ω := sc.ω) (n := sc.n) h_height_bound_6 h_mem_3 h_det_norm_lower_bound imaginary_part_lower σ).1
  have log_height_bound_9 : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ S := fun P hP => by
    have hb := h_det_norm_lower_bound P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h_pow_bound_34 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ (by linarith)
    have h_find_spec : (P : ℝ) ^ sc.n ≤ q := by
      have : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := by positivity
      calc (P : ℝ) ^ sc.n ≤ (P : ℝ) ^ sc.n * S ^ 80 := le_mul_of_one_le_right this h_pow_bound_34
        _ ≤ q := by exact_mod_cast hb
    have hl : (sc.n : ℝ) * Real.log P ≤ Real.log q := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h_find_spec
    have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg integral_valued_implies_bounded_denominator
    have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
    have h_q_in_omega_set : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
      le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log zero_character_bounded_denominator (by exact_mod_cast h_mem_3)) (Nat.cast_nonneg _)) imaginary_part_lower
    nlinarith
  let A : Nat.Primes → ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
    fun _ ν => combined_weight_element_with_hbar (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2)
  have hAst : ∀ P ∈ sc.ω.S, ∀ i, decreasing_truncated_sequence_prop sc.n (A P i) ∧ ∀ m μ, (A P i m μ : ℝ) ≤ 51 * k :=
    fun P hP i => shifted_grid_properties.and_bound_for w.rational_linear_map_integrality h_ball_bound_2 hk hr hP i.1.1 _
  have analytic_bound : bounded_coefficient_condition_additive_combinatorics_sieve sc.ω S sc.n A :=
    ⟨fun P hP => ⟨fun i => (hAst P hP i).1, fun i m μ => ((hAst P hP i).2 m μ).trans (by linarith)⟩,
      h_card_le_4, log_height_bound_9⟩
  have h_coefficient_upper_bound : ∀ P ∈ sc.ω.S, ∀ i m μ, (A P i m μ : ℝ) ≤ 64 * k :=
    fun P hP i m μ => ((hAst P hP i).2 m μ).trans (by linarith)
  have forall_index_prop : ∀ _α : (Fin N × Fin k × Fin M) × Fin (r + 1), ∀ P ∈ sc.ω.S,
      (Fintype.card w.D : ℝ) * (P : ℝ) ^ sc.n * S ^ 20 ≤ q := fun _ P hP => by
    have hb := h_det_norm_lower_bound P hP
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
    have commuting_prod_ne_zero : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := by positivity
    have h_succ_smul : (1 : ℝ) ≤ (P : ℝ) ^ sc.n := one_le_pow₀ hP1
    have h_pow_bound_34 : S ^ 80 ≤ (q : ℝ) :=
      le_trans (le_mul_of_one_le_left (by positivity) h_succ_smul) hb
    have h_s_le_pow_80 : S ≤ S ^ 80 := by
      calc S = S ^ 1 := (pow_one S).symm
        _ ≤ S ^ 80 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hq' : (q : ℝ) ≤ ((q * ⌈S ^ 20⌉₊ ^ (2 * g) : ℕ) : ℝ) := by exact_mod_cast h_mem_3
    have exp_nilpotent_intertiner : Real.exp 1 ≤ ((q * ⌈S ^ 20⌉₊ ^ (2 * g) : ℕ) : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    have h_log_nonneg_26 : 1 ≤ Real.log ((q * ⌈S ^ 20⌉₊ ^ (2 * g) : ℕ) : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) exp_nilpotent_intertiner
    have h_entropy_bound_8 : (Fintype.card w.D : ℝ) ≤ S :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_log_nonneg_26) imaginary_part_lower
    calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ sc.n * S ^ 20 ≤ S * (P : ℝ) ^ sc.n * S ^ 20 := by gcongr
      _ = (P : ℝ) ^ sc.n * S ^ 21 := by ring
      _ ≤ (P : ℝ) ^ sc.n * S ^ 80 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) commuting_prod_ne_zero
      _ ≤ q := hb
  have h_finrank_le_s := spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.uniform_distribution_property.transfer_bound_to_refined_family (Θ := 64 * (k : ℝ)) (n := sc.n) (g := g) hreg h_bound_instance (by linarith) h_local_property
    (σ := (Fin N × Fin k × Fin M) × Fin (r + 1)) h_succ_embedding (q := fun _ => q)
    (q₁ := fun _ => q * ⌈S ^ 20⌉₊ ^ (2 * g)) (fun _ => rfl) h_good_regime h_param_constraints_13 forall_index_prop (a := A) analytic_bound h_coefficient_upper_bound hc₀ h_c0_le_one_2 hB he hL
  let s : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun P i =>
    slice (2 ^ g) (64 * k) (A P ((sign_eq_eval.symm i.1).1, i.2)) (sign_eq_eval.symm i.1).2
  have hs : bounded_coefficient_condition_additive_combinatorics_sieve sc.ω S sc.n s :=
    ⟨fun P hP => ⟨fun i => (shifted_grid_properties.slice_preserves_property_and_bounded (hAst P hP ((sign_eq_eval.symm i.1).1, i.2)).1 (2 ^ g) h_cast_nonneg_4 _).1,
      fun i m μ => by
        have := (shifted_grid_properties.slice_preserves_property_and_bounded (hAst P hP ((sign_eq_eval.symm i.1).1, i.2)).1 (2 ^ g) h_cast_nonneg_4 (sign_eq_eval.symm i.1).2).2 m μ
        have h1 : ((s P i m μ : ℝ≥0) : ℝ) ≤ 1 := by simp only [s]; exact_mod_cast this
        linarith⟩, h_sigma_in_s, log_height_bound_9⟩
  have coroot_commutes_with_other_e : 0 ≤ (2 : ℝ) ^ g / (64 * k) * (e + 3 * g / S) + 1 / S :=
    add_nonneg (mul_nonneg (div_nonneg (by positivity) h_cast_nonneg_4.le) (add_nonneg he₀ (div_nonneg (by positivity) hS0.le)))
      (one_div_nonneg.2 hS0.le)
  have hM : uniform_distribution_property w sc.ω S sc.n (fun P i => c₀ • s P i) (fun _ : σ => q)
      ((2 : ℝ) ^ g / (64 * k) * (B + g * S ^ 46)) ((2 : ℝ) ^ g / (64 * k) * (e + 3 * g / S) + 1 / S) := by
    intro X hX
    have h_x_nonneg : uniform_random_variable (fun o α => X α o) := by convert hX
    let X' : ∀ i : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g), product_finite_type → vec_mod_q w.D q := fun i => X (sign_eq_eval i)
    have hX' : uniform_random_variable fun o i => X' i o :=
      entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map h_x_nonneg (Equiv.arrowCongr sign_eq_eval.symm (Equiv.refl _))
    have h1 := h_finrank_le_s X' (by convert hX')
    have hst : bounded_coefficient_condition_additive_combinatorics_sieve sc.ω S sc.n (fun P (i : (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g)) ×
        (L ≃ₐ[ℚ] L)) m μ => c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * A P (i.1.1, i.2) m μ / (64 * k) - i.1.2))) := by
      refine ⟨fun P hP => ⟨fun i => ?_, fun i m μ => ?_⟩, card_product_le_s, log_height_bound_9⟩
      · convert decreasing_sequence_families.scalar_mul_preserves_bound (shifted_grid_properties.slice_preserves_property_and_bounded (hAst P hP (i.1.1, i.2)).1 (2 ^ g) h_cast_nonneg_4 i.1.2).1 c₀
          using 1
        funext m μ
        simp only [slice, Pi.smul_apply, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      · have h2 : c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * A P (i.1.1, i.2) m μ / (64 * k) - i.1.2)) ≤ 1 :=
          mul_le_one' h_c0_le_one_2 (min_le_left _ _)
        have h3 : ((c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * A P (i.1.1, i.2) m μ / (64 * k) - i.1.2)) : ℝ≥0) : ℝ)
            ≤ 1 := by exact_mod_cast h2
        linarith
    letI : DecidableEq (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g)) :=
      fun a b => Classical.propDecidable (a = b)
    have h2 := main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.equiv_reindex hst h1 (Equiv.prodCongr sign_eq_eval (Equiv.refl (L ≃ₐ[ℚ] L)))
    convert h2 using 1
    · funext P i
      obtain ⟨α, τ'⟩ := i
      funext m μ
      simp only [Function.comp, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
        Prod.map, id, s, slice, Pi.smul_apply, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    · funext i o
      obtain ⟨α, τ'⟩ := i
      have hx : X (sign_eq_eval (sign_eq_eval.symm α)) = X α := by rw [Equiv.apply_symm_apply]
      show τ' • w.twisted_module_map 1 (X α) o = τ' • w.twisted_module_map 1 (X (sign_eq_eval (sign_eq_eval.symm α))) o
      rw [hx]
  exact spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.uniform_distribution_property.exit hreg supported_by_k_3 hST w_height_gap h_tau_le_galois (σ := σ) (q := fun _ => q) h_index_invariance J hc₀ h_c0_le_one_2 h_inv_c_le_s h_sigma_in_s
    (s := s) hs hB' coroot_commutes_with_other_e hρ hd hM

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.main_sieve_estimates
