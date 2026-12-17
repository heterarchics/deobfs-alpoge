module
public import Proofs.main_approximation_transformed
public import Proofs.exponential_difference_bound
public import Proofs.field_sieve_approximation_3
public import Proofs.main_complex_inequality
public import Proofs.weighted_sum_error_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {bounding_function_computation_height_and_lattice_definitions : κ → ℕ} [∀ α, NeZero (bounding_function_computation_height_and_lattice_definitions α)] {rho_image_in_ball_2 : ℕ} [NeZero rho_image_in_ball_2]

theorem ratio_bound_field_galois_approximation {β T X : ℝ} (hβ : 0 ≤ β) (hT : 0 < T) (hX : 4 * T ≤ X) :
    β / X ≤ 3 * β / T / 4 := by
  have h_log_height_nonneg_4 : 0 < X := by linarith
  rw [div_div, div_le_div_iff₀ h_log_height_nonneg_4 (by positivity)]
  nlinarith

theorem power_exceeds_linear {T : ℝ} (hT : 2 ≤ T) {m : ℕ} (hm : 3 ≤ m) : 4 * T ≤ T ^ m := by
  have h3 : T ^ 3 ≤ T ^ m := pow_le_pow_right₀ (by linarith) hm
  have h4 : 4 ≤ T * T := by nlinarith
  have : 4 * T ≤ T ^ 3 := by
    calc 4 * T ≤ (T * T) * T := by nlinarith
      _ = T ^ 3 := by ring
  linarith

theorem power_dominates_quadratic {T : ℝ} (hT : 2 ≤ T) {k : ℕ} (hk : 4 ≤ k) : 2 * T ^ 2 ≤ T ^ k := by
  have h4 : T ^ 4 ≤ T ^ k := pow_le_pow_right₀ (by linarith) hk
  have h2 : 4 ≤ T ^ 2 := by nlinarith
  have e : T ^ 4 = T ^ 2 * T ^ 2 := by ring
  nlinarith

theorem linear_bound_from_product {c mod_Mprime_lift k c₁ : ℕ} (hc : 1000 * (mod_Mprime_lift + 2) * (k + 2) * (c₁ + 2) ≤ c) : 200 * k ≤ c := by
  have h1 : 1 ≤ (mod_Mprime_lift + 2) * (c₁ + 2) := by nlinarith
  nlinarith

theorem log_product_bound_field_galois_approximation_3 {Qs : Finset Nat.Primes} {T : ℝ} (hT : 1 ≤ T)
    (hQ : ∀ Q ∈ Qs, ((Q : ℕ) : ℝ) ≤ T) : Real.log ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ) ≤ T ^ 2 := by
  have hcard : (Qs.card : ℝ) ≤ T := by
    have h1 : Qs.card ≤ (Finset.Icc 1 ⌊T⌋₊).card := by
      apply Finset.card_le_card_of_injOn (fun Q : Nat.Primes => (Q : ℕ))
      · intro Q hQs
        simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc, Finset.mem_coe]
        exact ⟨Q.2.one_lt.le, Nat.le_floor (hQ Q hQs)⟩
      · intro a _ b _ h
        exact Subtype.ext h
    rw [Nat.card_Icc] at h1
    have h2 : (Qs.card : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast (by omega : Qs.card ≤ ⌊T⌋₊)
    exact h2.trans (Nat.floor_le (by linarith))
  rw [Nat.cast_prod, Real.log_prod (fun Q _ => by exact_mod_cast Q.2.ne_zero)]
  calc ∑ Q ∈ Qs, Real.log ((Q : ℕ) : ℝ) ≤ ∑ _Q ∈ Qs, T := by
        refine Finset.sum_le_sum fun Q hQs => ?_
        have hpos : (0 : ℝ) < ((Q : ℕ) : ℝ) := by exact_mod_cast Q.2.pos
        linarith [Real.log_le_sub_one_of_pos hpos, hQ Q hQs]
    _ = Qs.card * T := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ T * T := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ = T ^ 2 := by ring

namespace large_construction_data
variable (D : large_construction_data w c c₁ k κ bounding_function_computation_height_and_lattice_definitions rho_image_in_ball_2)

set_option maxHeartbeats 800000 in
open Classical in
theorem field_approximation_bound {mod_Mprime_lift : ℕ} (h_witness_62 : mod_Mprime_lift ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) (hc : 1000 * (mod_Mprime_lift + 2) * (k + 2) * (c₁ + 2) ≤ c)
    {filtered_submodule_sequence B₁ B₂ δ κ' ρ E₀ : ℝ} (hδ : δ = (D.scale_params_2.T ^ 20)⁻¹) (hκ' : κ' = (D.scale_params_2.T ^ 20)⁻¹)
    (hρ : D.scale_params_2.T ^ 10 ≤ ρ) (h_b1_nonneg_2 : 0 ≤ B₁) (hB₁ : B₁ ≤ (D.N * D.scale_params_2.T) ^ (c₁ + 2)) (h_approx_seq : 0 ≤ B₂)
    (hB₂ : B₂ ≤ (D.N * D.scale_params_2.T) ^ (c₁ + 2)) (h_nonneg_sqrt : 0 ≤ E₀)
    (h_disjoint_surj_4 : E₀ ≤ (D.scale_params_2.T ^ 5)⁻¹ * Real.sqrt (Fintype.card κ * D.N)) (h_comap_ne_zero : 0 ≤ filtered_submodule_sequence)
    (h_const_apply : filtered_submodule_sequence ≤ ∑ p ∈ D.Ps ∪ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * (min (D.place_weight_algebraic_independence_transformed_family p) (D.g.β * D.sc.T) *
      Real.sqrt (Fintype.card κ * D.N * D.z)))
    (hG' : Real.log (D.g.β * D.sc'.G) ≤ D.sc'.T)
    (h_exp_bound_36 : ∀ p ∈ D.P₂, ∀ α, (1 - D.g.η) * (D.g.β * Real.exp (D.exponential_map_definition α * D.g.η) - D.g.β * Real.exp (D.iA α * D.g.η)) ≤
        (D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)).defect_term (D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) ∧
      0 ≤ ((D.amf_construction α).truncated_function_extension (D.iA α)).defect_term (D.g.β * Real.exp (D.iA α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ))
    (hP₂ : ∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p = Real.log D.N₀) (hdisj : Disjoint D.Ps D.P₂) (hc₁ : 100 ≤ c₁) {upper_bound_nnreal term_index_type : ℝ}
    (h_lattice_le_one : 1 ≤ upper_bound_nnreal) (hRs : upper_bound_nnreal ≤ (D.N * D.R * D.sc'.T) ^ mod_Mprime_lift + D.scale_params_2.T ^ (c₁ + 110)) (cartan_nonneg : 0 ≤ term_index_type)
    (hBs : term_index_type ≤ D.N * D.sc.G + (D.N * D.R * D.sc'.T) ^ mod_Mprime_lift + D.g.β * D.scale_params_2.T ^ c₁) :
    let m₁ := (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ mod_Mprime_lift
    let E := 4 * w.supported_by_K_only * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N)
    let R' := 22 * upper_bound_nnreal + 56
    let B' := 2 * term_index_type + 2 * B₁ + 100 * w.supported_by_K_only * upper_bound_nnreal * Real.log (100 * upper_bound_nnreal / δ)
    let hi : κ → ℝ := fun α => D.g.β * Real.exp (D.iA α * D.g.η)
    let top : κ → ℝ := fun α => D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)
    let place_weight_fn : place_type_measure_minkowski_constructions L → ℝ := fun p => D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z
    0 ≤ (D.N * (D.derivative_extension_analytic - ∑ p ∈ D.Ps ∪ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * ∑ α,
          ((D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)).defect_term (top α) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - place_weight_fn p)) + m₁) +
        (D.N * (D.derivation_basis_derivation_wronskian_galois_invariance - ∑ p ∈ D.Ps ∪ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * ∑ α,
          (((D.amf_construction α).truncated_function_extension (D.iA α)).defect_term (hi α) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - place_weight_fn p)) + m₁) +
        2 * B₁ + B₂ + 100 * w.supported_by_K_only * upper_bound_nnreal * Real.log (100 * upper_bound_nnreal / δ) + 30 * δ * filtered_submodule_sequence +
        ∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) +
          200 * D.sc.n * Real.log (D.g.β * D.scale_params_2.T) * hi i.1 / (p.1.P : ℕ)) + D.g.β / D.scale_params_2.T) +
        ∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * (D.a₂ * (Fintype.card κ * D.N / D.scale_params_2.T + D.scale_params_2.T ^ 9 / (2 * ρ))) +
        100 * w.supported_by_K_only ^ 3 * R' * Real.log (100 * w.supported_by_K_only * R' * (B' + B₂ + 3) / κ') ^ 2 +
        10 * w.supported_by_K_only * (2 * E + 30 * δ + E₀ + κ') * filtered_submodule_sequence →
    ∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * ∑ α,
        ((D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)).defect_term (top α) (D.s α p) p.1.P +
          ((D.amf_construction α).truncated_function_extension (D.iA α)).defect_term (hi α) (D.s α p) p.1.P - D.s α p * Real.log (p.1.P : ℕ)) ≤
      D.derivative_extension_analytic + D.derivation_basis_derivation_wronskian_galois_invariance - (1 - D.g.η) * Real.log (∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) * ∑ α, (top α - hi α) +
        ∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * ∑ α, (3 * D.g.β / D.sc.T +
          10 ^ 4 * w.supported_by_K_only ^ 2 * D.ε * D.minkowski_construction p * Real.sqrt D.z + 3 * D.g.η * D.s α p +
          c * D.sc.n * Real.log (D.g.β * D.sc.T) * hi α / (p.1.P : ℕ)) +
        Fintype.card κ * (10 ^ 4 * w.supported_by_K_only ^ 2 * D.ε * D.a₂ * Real.sqrt D.z *
          Real.log (∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) + D.a₂ + 10 * D.g.β) := by
  dsimp only
  subst hδ hκ'
  obtain ⟨-, -, -, -, hT', -, -, -, -, -, h_iso, h_beta_in_g, -⟩ := D.inner'
  obtain ⟨-, -, -, -, hT'', -, -, -, -, -, -, -, -⟩ := D.scaled_config_compat
  obtain ⟨⟨-, ⟨-, -, beta_in_t, -⟩⟩, ⟨-, ⟨-, -, m₀, -, -, h0, hm, -⟩, c_lt_length⟩⟩ := D.beta_T_bounds
  have hq₀ : (2 : ℝ) ≤ ((D.q₀ : ℕ) : ℝ) := by exact_mod_cast D.q₀.2.two_le
  have iterated_tower_bounds_2 : (2 : ℝ) ≤ D.sc.T := hq₀.trans D.q_le_two_x
  have analytic_approx : (1 : ℝ) ≤ D.sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < D.sc.T := by linarith
  have h_supported_by_k_2 : (1 : ℝ) ≤ w.supported_by_K_only := by
    have : (1 : ℝ) ≤ m₀ := by exact_mod_cast h0
    linarith
  have h_sq_ge_self : w.supported_by_K_only ≤ w.supported_by_K_only ^ 2 := by nlinarith only [h_supported_by_k_2]
  have one_le_exp_beta : (1 : ℝ) ≤ D.g.β := (one_le_pow₀ analytic_approx).trans beta_in_t
  have beta_ne_zero : (0 : ℝ) < D.g.β := by linarith
  have hN1 : (1 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast D.ratio_pos_x
  have valuation_bound_submodule_2 : (0 : ℝ) < (D.N : ℝ) := by linarith
  have tk_plus_one_le : 4 ≤ k := by omega
  have valuation_bound_9 : (1 : ℝ) ≤ D.sc'.T := by rw [hT']; exact one_le_pow₀ analytic_approx
  have h_degree_bound_41 : 4 * D.sc.T ≤ D.sc'.T := by rw [hT']; exact power_exceeds_linear iterated_tower_bounds_2 (by norm_num)
  have h_degree_bound_18 : 4 * D.sc.T ≤ D.scale_params_2.T := by rw [hT'']; exact power_exceeds_linear iterated_tower_bounds_2 (by omega)
  have h_four_t_le_cube : 4 * D.sc.T ≤ D.sc.T ^ 3 := power_exceeds_linear iterated_tower_bounds_2 (by norm_num)
  have h_pos_dim : 0 < D.scale_params_2.T := by linarith
  have h_prod_measure : 0 < D.sc'.T := by linarith
  have sc_t_sq_le_sc_t : D.sc.T ^ 2 ≤ D.sc'.T := by rw [hT']; exact pow_le_pow_right₀ analytic_approx (by norm_num)
  have quadratic_dominated : 2 * D.sc.T ^ 2 ≤ D.scale_params_2.T := by rw [hT'']; exact power_dominates_quadratic iterated_tower_bounds_2 tk_plus_one_le
  have norm_nonneg_z : 0 ≤ D.z := by
    have h1 : (1 : ℝ) ≤ (rho_image_in_ball_2 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne rho_image_in_ball_2)
    have := D.card_log_bound_5
    have : 0 ≤ (Fintype.card w.D : ℝ) * Real.log rho_image_in_ball_2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1)
    linarith
  have hwt : ∀ p, 0 ≤ w.normalized_log_norm_field_ext_galois_submodule p := fun p => by
    unfold Ext.normalized_log_norm_field_ext_galois_submodule
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (p.1.P).2.one_lt.le)) (Nat.cast_nonneg _)
  have step_mean_zero_19 : 0 ≤ D.a₂ := le_trans (div_nonneg beta_ne_zero.le valuation_subring_integral.le) D.beta_ratio_le
  have place_weight_nonneg : ∀ p, 0 ≤ D.place_weight_algebraic_independence_transformed_family p := fun p => by
    unfold large_construction_data.place_weight_algebraic_independence_transformed_family
    split_ifs
    · exact D.galois_approx_nonneg p
    · exact step_mean_zero_19
    · exact le_rfl
  have h_mem_cast : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) ≤ D.sc.T ^ 2 := log_product_bound_field_galois_approximation_3 analytic_approx fun Q hQ => (D.h_good_bounds Q hQ).2.2.1
  have h_lambda_nonneg : 0 ≤ Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun (Q : Nat.Primes) _ => Q.2.ne_zero)
  have h_inverse_transpose : ∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p = Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) := hP₂
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h_nonneg_expression | kappa_pos
  · intro _
    haveI : IsEmpty κ := Fintype.card_eq_zero_iff.mp h_nonneg_expression
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, h_nonneg_expression, Nat.cast_zero, zero_mul,
      sub_zero, add_zero, Finset.sum_const_zero, le_refl]
    linarith [multi_sieve_quality.s_nonneg w D.multi_sieve_quality_2, multi_sieve_quality.s_nonneg w D.sieve_quality]
  have h_card_ge_one : (1 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast kappa_pos
  have h_card_nonneg_2 : (0 : ℝ) ≤ (Fintype.card κ : ℝ) := by linarith
  have one_le_pow_bound : 1 ≤ D.sc'.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le one_le_exp_beta valuation_bound_9)).trans h_beta_in_g
  have h_dim_bound_6 : D.sc.G ≤ D.sc'.G := by
    rcases le_or_gt D.sc.G 0 with h | h
    · linarith
    · have h1 : 1 ≤ D.sc'.T ^ c₁ := one_le_pow₀ valuation_bound_9
      nlinarith only [h, h1, h_iso]
  have h_factorial_bound : (D.N : ℝ) ≤ (D.sc.T ^ 20) ^ c₁ + 1 := by rw [← hT']; exact D.lattice_norm_exp_bound
  have h_log_bound_138 : Real.log (D.g.β * D.sc'.G) ≤ D.sc.T ^ 20 := by rw [← hT']; exact hG'
  have h_b1_bound : B₁ ≤ ((D.N : ℝ) * D.sc.T ^ k) ^ (c₁ + 2) := by rw [← hT'']; exact hB₁
  have b2_upper_bound : B₂ ≤ ((D.N : ℝ) * D.sc.T ^ k) ^ (c₁ + 2) := by rw [← hT'']; exact hB₂
  have h_lattice_bound : upper_bound_nnreal ≤ ((D.N : ℝ) * D.R * D.sc.T ^ 20) ^ mod_Mprime_lift + (D.sc.T ^ k) ^ (c₁ + 110) := by
    rw [← hT', ← hT'']; exact hRs
  have h_rat_expansion : term_index_type ≤ (D.N : ℝ) * D.sc'.G + ((D.N : ℝ) * D.R * D.sc.T ^ 20) ^ mod_Mprime_lift + D.g.β * (D.sc.T ^ k) ^ c₁ := by
    have := mul_le_mul_of_nonneg_left h_dim_bound_6 valuation_bound_submodule_2.le
    rw [← hT', ← hT'']
    linarith
  have hM := main_complex_inequality.main_complex_inequality_2 iterated_tower_bounds_2 h_supported_by_k_2 c_lt_length beta_in_t D.h_one_le_r D.h_rc_le_beta hN1 h_factorial_bound one_le_pow_bound h_log_bound_138 h_witness_62 hk hc
    hc₁ h_b1_nonneg_2 h_b1_bound h_approx_seq b2_upper_bound h_lattice_le_one h_lattice_bound cartan_nonneg h_rat_expansion
  rw [← hT'', ← hT'] at hM
  rw [hT''] at h_disjoint_surj_4
  have height_bound_witness := weighted_sum_error_bound_2.weighted_sum_error_bound (D.Ps ∪ D.P₂) w.normalized_log_norm_field_ext_galois_submodule D.place_weight_algebraic_independence_transformed_family iterated_tower_bounds_2 h_supported_by_k_2 c_lt_length beta_ne_zero.le tk_plus_one_le hN1 h_card_ge_one norm_nonneg_z
    D.kappa_z_bound D.epsilon_nonneg (fun p _ => hwt p) (fun p _ => place_weight_nonneg p) h_nonneg_sqrt h_disjoint_surj_4 h_comap_ne_zero h_const_apply
  rw [← hT'', ← hT', Finset.sum_union hdisj] at height_bound_witness
  have place_weight_eq_a2 : ∀ p ∈ D.P₂, D.place_weight_algebraic_independence_transformed_family p = D.a₂ := fun p hp => by
    simp [large_construction_data.place_weight_algebraic_independence_transformed_family, hp, Finset.disjoint_right.mp hdisj hp]
  have weight_eq_a2 : ∀ p ∈ D.P₂, ∀ α, D.weight_function_algebraic_independence_transformed_family α p = D.a₂ := fun p hp α => by
    simp [large_construction_data.weight_function_algebraic_independence_transformed_family, hp, Finset.disjoint_right.mp hdisj hp]
  have sum_weighted_log_eq_log_prod : (∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * ((Fintype.card κ : ℝ) * (80 * w.supported_by_K_only ^ 2 * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) = Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.supported_by_K_only ^ 2 * D.ε * D.a₂ * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)) := by
    rw [← h_inverse_transpose, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp => by rw [place_weight_eq_a2 p hp]
  have bounded_section_degree : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((1 - D.g.η) * ∑ α, ((D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) - (Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.a₂ * Real.sqrt D.z)) ≤ (∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, ((D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)).defect_term (D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z)))) := by
    rw [← h_inverse_transpose, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hwt p)
    rw [place_weight_eq_a2 p hp]
    calc (1 - D.g.η) * ∑ α, ((D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) - (Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.a₂ * Real.sqrt D.z)
        = ∑ α, ((1 - D.g.η) * ((D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.a₂ * Real.sqrt D.z)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] <;> ring
      _ ≤ ∑ α, ((D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)).defect_term (D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.a₂ * Real.sqrt D.z)) := Finset.sum_le_sum fun α _ => by
          linarith [(h_exp_bound_36 p hp α).1]
  have q_diagonal_mul_b : -(Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.a₂ * Real.sqrt D.z))) ≤ (∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, (((D.amf_construction α).truncated_function_extension (D.iA α)).defect_term (D.g.β * Real.exp (D.iA α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z)))) := by
    rw [← h_inverse_transpose, neg_mul_eq_mul_neg, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hwt p)
    rw [place_weight_eq_a2 p hp]
    calc -((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.a₂ * Real.sqrt D.z)) = ∑ α, (0 - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.a₂ * Real.sqrt D.z)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul] <;> ring
      _ ≤ ∑ α, (((D.amf_construction α).truncated_function_extension (D.iA α)).defect_term (D.g.β * Real.exp (D.iA α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.a₂ * Real.sqrt D.z)) := Finset.sum_le_sum fun α _ => by
          linarith [(h_exp_bound_36 p hp α).2]
  have mul_le_scaled_4 := mul_le_mul_of_nonneg_left bounded_section_degree valuation_bound_submodule_2.le
  have h_mul_le_left := mul_le_mul_of_nonneg_left q_diagonal_mul_b valuation_bound_submodule_2.le
  have h_sum_bound_4 : (∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.scale_params_2.T + D.scale_params_2.T ^ 9 / (2 * ρ)))) ≤ (D.N : ℝ) * ((Fintype.card κ : ℝ) * D.a₂) := by
    rw [← Finset.sum_mul, h_inverse_transpose]
    have h_delta_bound_3 : 0 < ρ := lt_of_lt_of_le (pow_pos h_pos_dim 10) hρ
    have hX1 : (Fintype.card κ : ℝ) * (D.N : ℝ) / D.scale_params_2.T ≤ (Fintype.card κ : ℝ) * (D.N : ℝ) / (2 * D.sc.T ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) quadratic_dominated
    have hX2 : D.scale_params_2.T ^ 9 / (2 * ρ) ≤ 1 / (2 * D.sc.T ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h_trace_sq_bound : D.sc.T ^ 2 ≤ D.scale_params_2.T := by linarith only [quadratic_dominated, sq_nonneg D.sc.T]
      have h_sub_ne_zero := mul_le_mul_of_nonneg_left h_trace_sq_bound (pow_pos h_pos_dim 9).le
      have e : D.scale_params_2.T ^ 9 * D.scale_params_2.T = D.scale_params_2.T ^ 10 := by ring
      linarith only [h_sub_ne_zero, e, hρ]
    have hY : (Fintype.card κ : ℝ) * (D.N : ℝ) / D.scale_params_2.T + D.scale_params_2.T ^ 9 / (2 * ρ) ≤ ((Fintype.card κ : ℝ) * (D.N : ℝ) + 1) / (2 * D.sc.T ^ 2) := by
      rw [add_div]; linarith
    have hnN : 1 ≤ (Fintype.card κ : ℝ) * (D.N : ℝ) := one_le_mul_of_one_le_of_one_le h_card_ge_one hN1
    calc Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.scale_params_2.T + D.scale_params_2.T ^ 9 / (2 * ρ)))
        ≤ D.sc.T ^ 2 * (D.a₂ * (((Fintype.card κ : ℝ) * (D.N : ℝ) + 1) / (2 * D.sc.T ^ 2))) :=
          mul_le_mul h_mem_cast (mul_le_mul_of_nonneg_left hY step_mean_zero_19) (mul_nonneg step_mean_zero_19 (by positivity)) (by positivity)
      _ = D.a₂ * (((Fintype.card κ : ℝ) * (D.N : ℝ) + 1) / 2) := by field_simp
      _ ≤ (D.N : ℝ) * ((Fintype.card κ : ℝ) * D.a₂) := by nlinarith only [hnN, step_mean_zero_19]
  have evaluate_at_onepoint : 2 * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.a₂ * Real.sqrt D.z))) + D.g.β +
      Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.supported_by_K_only ^ 2 * D.ε * D.a₂ * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)) + (Fintype.card κ : ℝ) * D.a₂ ≤
      (Fintype.card κ : ℝ) * (10 ^ 4 * w.supported_by_K_only ^ 2 * D.ε * D.a₂ * Real.sqrt D.z * Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) + D.a₂ + 10 * D.g.β) := by
    have f1 : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc'.T) ≤ D.g.β := by
      calc Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc'.T) ≤ D.sc'.T * (D.g.β / D.sc'.T) :=
            mul_le_mul_of_nonneg_right (h_mem_cast.trans sc_t_sq_le_sc_t) (div_nonneg beta_ne_zero.le h_prod_measure.le)
        _ = D.g.β := by field_simp
    have f2 : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc.T ^ 3) ≤ D.g.β := by
      have : D.sc.T ^ 2 ≤ D.sc.T ^ 3 := pow_le_pow_right₀ analytic_approx (by norm_num)
      calc Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc.T ^ 3) ≤ D.sc.T ^ 3 * (D.g.β / D.sc.T ^ 3) :=
            mul_le_mul_of_nonneg_right (h_mem_cast.trans this) (div_nonneg beta_ne_zero.le (by positivity))
        _ = D.g.β := by field_simp
    have hQ : 0 ≤ Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (Fintype.card κ : ℝ) * D.ε * D.a₂ * Real.sqrt D.z := by
      have := D.epsilon_nonneg
      positivity
    have swap_first_second_components := mul_le_mul_of_nonneg_right h_sq_ge_self hQ
    have pair_four_eq_and := mul_le_mul_of_nonneg_left f1 h_card_nonneg_2
    have pair_five_eq_ex := mul_le_mul_of_nonneg_left f2 h_card_nonneg_2
    have G_property_6 : D.g.β ≤ (Fintype.card κ : ℝ) * D.g.β := by
      have := mul_le_mul_of_nonneg_right h_card_ge_one beta_ne_zero.le
      linarith only [this]
    have G_property_7 : 0 ≤ (Fintype.card κ : ℝ) * D.g.β := mul_nonneg h_card_nonneg_2 beta_ne_zero.le
    have g_satisfies_property_8 : 0 ≤ w.supported_by_K_only ^ 2 * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (Fintype.card κ : ℝ) * D.ε * D.a₂ * Real.sqrt D.z) := mul_nonneg (by positivity) hQ
    linarith only [swap_first_second_components, pair_four_eq_and, pair_five_eq_ex, G_property_6, G_property_7, g_satisfies_property_8]
  have h_mul_ineq_3 := mul_le_mul_of_nonneg_left evaluate_at_onepoint valuation_bound_submodule_2.le
  have hper : ∀ p ∈ D.Ps, (D.N : ℝ) * (∑ α, ((D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)).defect_term (D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.amf_construction α).truncated_function_extension (D.iA α)).defect_term (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ))) + (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.scale_params_2.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.scale_params_2.T) + (D.N : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.supported_by_K_only ^ 2 * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)) ≤
      (D.N : ℝ) * (∑ α, ((D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)).defect_term (D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (((D.amf_construction α).truncated_function_extension (D.iA α)).defect_term (D.g.β * Real.exp (D.iA α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.supported_by_K_only ^ 2 * D.ε * D.minkowski_construction p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ))) := by
    intro p hp
    have h_witness_2 : ∀ α, D.weight_function_algebraic_independence_transformed_family α p = D.s α p := fun α => by simp [large_construction_data.weight_function_algebraic_independence_transformed_family, hp]
    have b_mem_m : D.place_weight_algebraic_independence_transformed_family p = D.minkowski_construction p := by simp [large_construction_data.place_weight_algebraic_independence_transformed_family, hp]
    simp only [h_witness_2, b_mem_m]
    have hP0 : (0 : ℝ) < ((p.1.P : ℕ) : ℝ) := by exact_mod_cast (p.1.P).2.pos
    have h_beta_exists_2 : 2 * (D.g.β / D.sc'.T) + D.g.β / D.sc.T ^ 3 + D.g.β / D.scale_params_2.T ≤ 3 * D.g.β / D.sc.T := by
      have a1 := ratio_bound_field_galois_approximation beta_ne_zero.le valuation_subring_integral h_degree_bound_41
      have a2 := ratio_bound_field_galois_approximation beta_ne_zero.le valuation_subring_integral h_four_t_le_cube
      have a3 := ratio_bound_field_galois_approximation beta_ne_zero.le valuation_subring_integral h_degree_bound_18
      linarith
    have h_eventually_nhds : 2 * (400 * w.supported_by_K_only * D.ε * D.minkowski_construction p * Real.sqrt D.z) + 80 * w.supported_by_K_only ^ 2 * D.ε * D.minkowski_construction p * Real.sqrt D.z ≤
        10 ^ 4 * w.supported_by_K_only ^ 2 * D.ε * D.minkowski_construction p * Real.sqrt D.z := by
      have hQ : 0 ≤ D.ε * D.minkowski_construction p * Real.sqrt D.z :=
        mul_nonneg (mul_nonneg D.epsilon_nonneg (D.galois_approx_nonneg p)) (Real.sqrt_nonneg _)
      have := mul_le_mul_of_nonneg_right h_sq_ge_self hQ
      have h2 : 0 ≤ w.supported_by_K_only ^ 2 * (D.ε * D.minkowski_construction p * Real.sqrt D.z) := mul_nonneg (by positivity) hQ
      linarith only [this, h2]
    have hL : 200 * Real.log (D.g.β * D.scale_params_2.T) ≤ (c : ℝ) * Real.log (D.g.β * D.sc.T) := by
      have h_n0_lower : 200 * k ≤ c := linear_bound_from_product hc
      have h_200k_le_c : (200 : ℝ) * k ≤ c := by exact_mod_cast h_n0_lower
      have hlb : 0 ≤ Real.log D.g.β := Real.log_nonneg one_le_exp_beta
      have h_u_exists : 0 ≤ Real.log D.sc.T := Real.log_nonneg analytic_approx
      have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      rw [hT'', Real.log_mul beta_ne_zero.ne' (by positivity), Real.log_pow, Real.log_mul beta_ne_zero.ne' valuation_subring_integral.ne']
      nlinarith only [h_200k_le_c, hlb, h_u_exists, from_membership]
    have hα : ∀ α ∈ (Finset.univ : Finset κ),
        2 * (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.minkowski_construction p * Real.sqrt D.z) + (80 * w.supported_by_K_only ^ 2 * D.ε * D.minkowski_construction p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3) +
          D.g.β / D.scale_params_2.T + 3 * D.g.η * D.s α p +
          200 * D.sc.n * Real.log (D.g.β * D.scale_params_2.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) ≤
        3 * D.g.β / D.sc.T + 10 ^ 4 * w.supported_by_K_only ^ 2 * D.ε * D.minkowski_construction p * Real.sqrt D.z + 3 * D.g.η * D.s α p +
          c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) := by
      intro α _
      have nat_le_mul_height_2 : 0 ≤ (D.sc.n : ℝ) * (D.g.β * Real.exp (D.iA α * D.g.η)) / ((p.1.P : ℕ) : ℝ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg beta_ne_zero.le (Real.exp_pos _).le)) hP0.le
      have h2 : 200 * D.sc.n * Real.log (D.g.β * D.scale_params_2.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) ≤
          c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) := by
        calc 200 * D.sc.n * Real.log (D.g.β * D.scale_params_2.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)
            = (200 * Real.log (D.g.β * D.scale_params_2.T)) * ((D.sc.n : ℝ) * (D.g.β * Real.exp (D.iA α * D.g.η)) / ((p.1.P : ℕ) : ℝ)) := by ring
          _ ≤ ((c : ℝ) * Real.log (D.g.β * D.sc.T)) * ((D.sc.n : ℝ) * (D.g.β * Real.exp (D.iA α * D.g.η)) / ((p.1.P : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hL nat_le_mul_height_2
          _ = c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) := by ring
      linarith
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hα) valuation_bound_submodule_2.le
    have h_mem_norm : D.g.β / D.scale_params_2.T ≤ (D.N : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.scale_params_2.T)) := by
      have k_nonneg : 0 ≤ D.g.β / D.scale_params_2.T := div_nonneg beta_ne_zero.le h_pos_dim.le
      have : 1 ≤ (D.N : ℝ) * (Fintype.card κ : ℝ) := one_le_mul_of_one_le_of_one_le hN1 h_card_ge_one
      nlinarith only [this, k_nonneg]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_add, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div] at hsum ⊢
    linarith only [hsum, h_mem_norm]
  have hW := Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hper p hp) (hwt p)
  have e1 : (D.N : ℝ) * (∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, ((D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)).defect_term (D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.amf_construction α).truncated_function_extension (D.iA α)).defect_term (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ)))) + (∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.scale_params_2.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.scale_params_2.T)) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * ((Fintype.card κ : ℝ) * (80 * w.supported_by_K_only ^ 2 * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) =
      ∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * ((D.N : ℝ) * (∑ α, ((D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)).defect_term (D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.amf_construction α).truncated_function_extension (D.iA α)).defect_term (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ))) + (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.scale_params_2.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.scale_params_2.T) + (D.N : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.supported_by_K_only ^ 2 * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have e2 : (D.N : ℝ) * (∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, ((D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)).defect_term (D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, (((D.amf_construction α).truncated_function_extension (D.iA α)).defect_term (D.g.β * Real.exp (D.iA α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.supported_by_K_only ^ 2 * D.ε * D.minkowski_construction p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) =
      ∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * ((D.N : ℝ) * (∑ α, ((D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)).defect_term (D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (((D.amf_construction α).truncated_function_extension (D.iA α)).defect_term (D.g.β * Real.exp (D.iA α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.supported_by_K_only ^ 2 * D.ε * D.minkowski_construction p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  intro main_approx_result
  simp only [Finset.sum_union hdisj, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at main_approx_result
  have h_nonneg_sum : 0 ≤ ((D.N : ℝ) * (D.derivative_extension_analytic - ((∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, ((D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)).defect_term (D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z)))) + (∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, ((D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)).defect_term (D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z)))))) + ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ mod_Mprime_lift) +
        ((D.N : ℝ) * (D.derivation_basis_derivation_wronskian_galois_invariance - ((∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, (((D.amf_construction α).truncated_function_extension (D.iA α)).defect_term (D.g.β * Real.exp (D.iA α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z)))) + (∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, (((D.amf_construction α).truncated_function_extension (D.iA α)).defect_term (D.g.β * Real.exp (D.iA α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z)))))) + ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ mod_Mprime_lift) +
        2 * B₁ + B₂ + 100 * w.supported_by_K_only * upper_bound_nnreal * Real.log (100 * upper_bound_nnreal / (D.scale_params_2.T ^ 20)⁻¹) + 30 * (D.scale_params_2.T ^ 20)⁻¹ * filtered_submodule_sequence +
        (∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.scale_params_2.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.scale_params_2.T)) + (∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.scale_params_2.T + D.scale_params_2.T ^ 9 / (2 * ρ)))) +
        100 * w.supported_by_K_only ^ 3 * (22 * upper_bound_nnreal + 56) * Real.log (100 * w.supported_by_K_only * (22 * upper_bound_nnreal + 56) * (2 * term_index_type + 2 * B₁ +
          100 * w.supported_by_K_only * upper_bound_nnreal * Real.log (100 * upper_bound_nnreal / (D.scale_params_2.T ^ 20)⁻¹) + B₂ + 3) / (D.scale_params_2.T ^ 20)⁻¹) ^ 2 +
        10 * w.supported_by_K_only * (2 * (4 * w.supported_by_K_only * (D.ε + 1 / D.sc'.T) * Real.sqrt ((Fintype.card κ : ℝ) * (D.N : ℝ))) + 30 * (D.scale_params_2.T ^ 20)⁻¹ + E₀ + (D.scale_params_2.T ^ 20)⁻¹) * filtered_submodule_sequence := main_approx_result
  have hM' : 2 * ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ mod_Mprime_lift + 2 * B₁ + B₂ + 100 * w.supported_by_K_only * upper_bound_nnreal * Real.log (100 * upper_bound_nnreal / (D.scale_params_2.T ^ 20)⁻¹) +
      100 * w.supported_by_K_only ^ 3 * (22 * upper_bound_nnreal + 56) * Real.log (100 * w.supported_by_K_only * (22 * upper_bound_nnreal + 56) * (2 * term_index_type + 2 * B₁ +
          100 * w.supported_by_K_only * upper_bound_nnreal * Real.log (100 * upper_bound_nnreal / (D.scale_params_2.T ^ 20)⁻¹) + B₂ + 3) / (D.scale_params_2.T ^ 20)⁻¹) ^ 2 ≤ (D.N : ℝ) * D.g.β := hM
  have complex_bound : 30 * (D.scale_params_2.T ^ 20)⁻¹ * filtered_submodule_sequence + 10 * w.supported_by_K_only * (2 * (4 * w.supported_by_K_only * (D.ε + 1 / D.sc'.T) * Real.sqrt ((Fintype.card κ : ℝ) * (D.N : ℝ))) +
      30 * (D.scale_params_2.T ^ 20)⁻¹ + E₀ + (D.scale_params_2.T ^ 20)⁻¹) * filtered_submodule_sequence ≤ (D.N : ℝ) * ((∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * ((Fintype.card κ : ℝ) * (80 * w.supported_by_K_only ^ 2 * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) + (∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * ((Fintype.card κ : ℝ) * (80 * w.supported_by_K_only ^ 2 * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)))) := height_bound_witness
  have mixed_sub : (D.N : ℝ) * (∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, ((D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)).defect_term (D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.amf_construction α).truncated_function_extension (D.iA α)).defect_term (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ)))) ≤ (D.N : ℝ) * (∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, ((D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)).defect_term (D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, (((D.amf_construction α).truncated_function_extension (D.iA α)).defect_term (D.g.β * Real.exp (D.iA α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.supported_by_K_only ^ 2 * D.ε * D.minkowski_construction p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) -
      (∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.scale_params_2.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.scale_params_2.T)) - (D.N : ℝ) * (∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * ((Fintype.card κ : ℝ) * (80 * w.supported_by_K_only ^ 2 * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) := by linarith only [hW, e1, e2]
  have second_order_expansion_identity_derivation_extension : (D.N : ℝ) * (∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, ((D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)).defect_term (D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, (((D.amf_construction α).truncated_function_extension (D.iA α)).defect_term (D.g.β * Real.exp (D.iA α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z)))) ≤ (D.N : ℝ) * D.derivative_extension_analytic + (D.N : ℝ) * D.derivation_basis_derivation_wronskian_galois_invariance -
      (D.N : ℝ) * (∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, ((D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)).defect_term (D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z)))) - (D.N : ℝ) * (∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, (((D.amf_construction α).truncated_function_extension (D.iA α)).defect_term (D.g.β * Real.exp (D.iA α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z)))) + (2 * ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ mod_Mprime_lift + 2 * B₁ + B₂ + 100 * w.supported_by_K_only * upper_bound_nnreal * Real.log (100 * upper_bound_nnreal / (D.scale_params_2.T ^ 20)⁻¹) +
      100 * w.supported_by_K_only ^ 3 * (22 * upper_bound_nnreal + 56) * Real.log (100 * w.supported_by_K_only * (22 * upper_bound_nnreal + 56) * (2 * term_index_type + 2 * B₁ +
          100 * w.supported_by_K_only * upper_bound_nnreal * Real.log (100 * upper_bound_nnreal / (D.scale_params_2.T ^ 20)⁻¹) + B₂ + 3) / (D.scale_params_2.T ^ 20)⁻¹) ^ 2) + (30 * (D.scale_params_2.T ^ 20)⁻¹ * filtered_submodule_sequence + 10 * w.supported_by_K_only * (2 * (4 * w.supported_by_K_only * (D.ε + 1 / D.sc'.T) * Real.sqrt ((Fintype.card κ : ℝ) * (D.N : ℝ))) +
      30 * (D.scale_params_2.T ^ 20)⁻¹ + E₀ + (D.scale_params_2.T ^ 20)⁻¹) * filtered_submodule_sequence) + (∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.scale_params_2.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.scale_params_2.T)) + (∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.scale_params_2.T + D.scale_params_2.T ^ 9 / (2 * ρ)))) := by
    linarith only [h_nonneg_sum]
  have step3 : -((D.N : ℝ) * (∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, ((D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)).defect_term (D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z))))) - (D.N : ℝ) * (∑ p ∈ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, (((D.amf_construction α).truncated_function_extension (D.iA α)).defect_term (D.g.β * Real.exp (D.iA α * D.g.η)) (D.weight_function_algebraic_independence_transformed_family α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z)))) ≤
      -((D.N : ℝ) * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((1 - D.g.η) * ∑ α, ((D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η)))))) + 2 * ((D.N : ℝ) * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.a₂ * Real.sqrt D.z)))) := by
    linarith only [mul_le_scaled_4, h_mul_le_left]
  refine le_of_mul_le_mul_left ?_ valuation_bound_submodule_2
  show (D.N : ℝ) * (∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, ((D.g.interval_indicator_function (D.iA α) (D.exponential_map_definition α)).defect_term (D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.amf_construction α).truncated_function_extension (D.iA α)).defect_term (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ)))) ≤ (D.N : ℝ) * (D.derivative_extension_analytic + D.derivation_basis_derivation_wronskian_galois_invariance - (1 - D.g.η) * Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ∑ α, ((D.g.β * Real.exp (D.exponential_map_definition α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) + (∑ p ∈ D.Ps, w.normalized_log_norm_field_ext_galois_submodule p * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.supported_by_K_only ^ 2 * D.ε * D.minkowski_construction p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) +
    (Fintype.card κ : ℝ) * (10 ^ 4 * w.supported_by_K_only ^ 2 * D.ε * D.a₂ * Real.sqrt D.z * Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) + D.a₂ + 10 * D.g.β))
  rw [sum_weighted_log_eq_log_prod] at complex_bound
  linarith only [second_order_expansion_identity_derivation_extension, step3, hM', complex_bound, h_sum_bound_4, h_mul_ineq_3, mixed_sub]

end large_construction_data
end additive_combinatorics_sieve.Field.field_galois_approximation
