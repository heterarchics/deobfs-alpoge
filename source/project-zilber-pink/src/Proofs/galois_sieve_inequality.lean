module
public import Proofs.galois_approximation_props
public import Proofs.galois_valuation_product
public import Proofs.field_sieve_construction
public import Proofs.sieve_density_frobenius
public import Proofs.disjoint_support_weighted_sum
public import Proofs.scaling_parameter_bounds
public import Proofs.field_sieve_invariants
public import Proofs.galois_sieve_construction_2
public import Proofs.house_bound_generators
public import Proofs.field_approximation_bounds
public import Proofs.sieve_bound_estimate
public import Proofs.field_galois_approximation_lipschitz
public import Proofs.field_ext_property

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field


theorem field_large_sieve_bound.log_bound_field {s₀ : sieve_parameter_context} {g : Parameters} {c₁ : ℕ} (hc₁ : 100 ≤ c₁) (hr : parameter_constraints_main_result_estimates c₁ s₀ g) :
    Real.log (g.β * s₀.G) ≤ s₀.T := by
  have hT : (100 : ℝ) ≤ s₀.T := s₀.sc_T_lower_bound
  have h_min_spec : 0 < s₀.G := by linarith [s₀.t_upper_bound]
  have beta_ne_zero : 0 < g.β := g.beta_pos_x
  have hΛ : (g.β * s₀.T) ^ c₁ ≤ s₀.Y ^ 2 := hr.2.2.2.2.2.1.trans s₀.lambda_le_Y_squared
  have log_height_nonneg_2 : 0 < s₀.Y := by linarith [s₀.Y_lower_bound_seven]
  have h1 := Real.log_le_log (pow_pos (mul_pos beta_ne_zero (by linarith)) c₁) hΛ
  rw [Real.log_pow, Real.log_pow, Real.log_mul beta_ne_zero.ne' (by linarith)] at h1
  push_cast at h1
  have h_log_abs_norm : 0 ≤ Real.log s₀.T := Real.log_nonneg (by linarith)
  have hY := s₀.log_Y_leq_T
  have hc : (100 : ℝ) ≤ c₁ := by exact_mod_cast hc₁
  have const_fn_bound := s₀.log_ratio_le_two_T
  rw [Real.log_div h_min_spec.ne' s₀.chain_edge_lengths_positive.ne'] at const_fn_bound
  have he1 : s₀.e ≤ 1 := le_trans s₀.degree_bound_under_map_over_morphism (by rw [div_le_one (by linarith)]; linarith)
  have he : Real.log s₀.e ≤ 0 := Real.log_nonpos s₀.chain_edge_lengths_positive.le he1
  rw [Real.log_mul beta_ne_zero.ne' h_min_spec.ne']
  have h_case : 0 ≤ (c₁ : ℝ) * Real.log s₀.T := mul_nonneg (by positivity) h_log_abs_norm
  have log_beta_bound : 100 * Real.log g.β ≤ 2 * s₀.T := by
    rcases le_or_gt 0 (Real.log g.β) with hb | hb
    · nlinarith [mul_le_mul_of_nonneg_right hc hb]
    · linarith
  linarith

theorem main_inequality_with_sieve_weights (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : uniform_nonempty_property L)
    (hC : main_approximation_property_field_galois_approximation L) (hR : local_uniqueness_property L) (h_aux_construction_prop : auxiliary_construction_property_field_galois_approximation L) :
    ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc sc₁ : sieve_parameter_context) (g : Parameters),
      sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ → sc₁.G = sc.G →
      sc₁.lo = sc.lo → sc₁.Y = sc.Y → w.full_approximation_property_field_sieve_construction c sc g → sc.T⁻¹ ≤ g.η →
    ∀ (σ : L ≃ₐ[ℚ] L) (q₀ : Nat.Primes) (p₀ : transcendental_witness L), p₀.1.P = q₀ → (q₀ : ℕ) ∈ totally_split_primes_set L →
      (q₀ : ℝ) ≤ sc.T →
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (Fintype.card κ : ℝ) ≤ sc.T →
    ∀ (Lp : ℕ) (amf_construction : κ → flat_sequence g Lp) (iA commuting_subalgebra_def : κ → ℕ), g.K ≤ 2 * Lp →
      Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T) →
      (∀ α, Lp ≤ iA α ∧ iA α ≤ commuting_subalgebra_def α ∧ commuting_subalgebra_def α ≤ g.K) →
      (∀ α i, iA α ≤ i → i < commuting_subalgebra_def α → (amf_construction α).amf_construction i = 1) → (∀ α i, commuting_subalgebra_def α ≤ i → (amf_construction α).amf_construction i = 0) →
      (∀ α, (amf_construction α).n ≤ sc.n) →
    let d : ℝ := Fintype.card w.D
    let hi : κ → ℝ := fun α => g.β * Real.exp (iA α * g.η)
    let top : κ → ℝ := fun α => g.β * Real.exp (commuting_subalgebra_def α * g.η)
    ∀ (Qs : Finset Nat.Primes),
      (∀ Q ∈ Qs, good_function_structure_probabilistic_independence_bounds L Q ∧ Q ≠ q₀ ∧ (Q : ℝ) ≤ sc.T ∧ ∀ α, 3 * top α ≤ Q * hi α) →
    let N₀ : ℕ := ∏ Q ∈ Qs, (Q : ℕ)
    ∀ (u v' : κ → ℕ) (v₁ : ℕ) (rho_image_in_adjoin : κ → ℕ) [∀ α, NeZero (rho_image_in_adjoin α)] (rho_image_in_ball : ℕ) [NeZero rho_image_in_ball] (z : ℝ),
      (∀ α, rho_image_in_adjoin α = w.m0 * N₀ * u α * v₁) → (∀ α, rho_image_in_ball = rho_image_in_adjoin α * v' α) →
      (∀ α, sc.T ^ c * (q₀ : ℝ) ^ ((((amf_construction α).n : ℝ) + 1) / d) ≤ u α) → sc.T ^ c ≤ (v₁ : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ N₀ →
      d * Real.log rho_image_in_ball ≤ z → z ≤ sc.T →
    ∀ (approx_condition : ∀ α, w.field_sieve_data sc₁ 1 (rho_image_in_adjoin α) (g.interval_indicator_sum (iA α) (commuting_subalgebra_def α)))
      (JB : ∀ α, w.field_sieve_data sc σ rho_image_in_ball ((amf_construction α).truncated_indicator_sum (iA α))) (R derivative_extension_analytic derivation_basis_derivation_wronskian_galois_invariance ε : ℝ),
      w.multi_sieve_quality approx_condition R derivative_extension_analytic ε → w.multi_sieve_quality JB R derivation_basis_derivation_wronskian_galois_invariance ε → 1 ≤ R → R ^ c ≤ g.β → derivative_extension_analytic ≤ sc.G → derivation_basis_derivation_wronskian_galois_invariance ≤ sc.G →
      0 ≤ ε → ε ≤ 1 →
    ∀ (Ps : Finset (transcendental_witness L)),
      (∀ p ∈ Ps, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧ w.supported_by_K_only < (p.1.P : ℕ) ∧
        ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ sc.T ∧ (∀ α, 16 * top α ≤ (p.1.P : ℕ) * hi α) ∧
        p.1.P ∉ Qs) →
    ∀ (s : κ → transcendental_witness L → ℝ) (minkowski_construction : transcendental_witness L → ℝ),
      (∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T) → (∀ α p, s α p ≤ minkowski_construction p) →
      (∀ p, 0 ≤ minkowski_construction p) →
    ∀ a₂ : ℝ, g.β / sc.T ≤ a₂ → a₂ ≤ g.β * sc.T → (∀ α, top α ≤ a₂) →
      ∑ p ∈ Ps, w.normalized_log_norm_field_ext_galois_submodule p * ∑ α,
          ((g.interval_indicator_function (iA α) (commuting_subalgebra_def α)).power_param (top α) (s α p) p.1.P +
            ((amf_construction α).truncated_function_extension (iA α)).power_param (hi α) (s α p) p.1.P - s α p * Real.log (p.1.P : ℕ)) ≤
        derivative_extension_analytic + derivation_basis_derivation_wronskian_galois_invariance - (1 - g.η) * Real.log N₀ * ∑ α, (top α - hi α) +
          ∑ p ∈ Ps, w.normalized_log_norm_field_ext_galois_submodule p * ∑ α, (3 * g.β / sc.T + 10 ^ 4 * w.supported_by_K_only ^ 2 * ε * minkowski_construction p * Real.sqrt z +
            3 * g.η * s α p + c * sc.n * Real.log (g.β * sc.T) * hi α / (p.1.P : ℕ)) +
          Fintype.card κ * (10 ^ 4 * w.supported_by_K_only ^ 2 * ε * a₂ * Real.sqrt z * Real.log N₀ + a₂ + 10 * g.β) := by
  classical
  obtain ⟨C_map_subtype_commutes, operator_sum_decomp⟩ := large_construction_data.existence_of_bounded_parameter_algebraic_independence_transformed_family hC
  obtain ⟨cG, geom_structure⟩ := large_construction_data.main_approximation_existence_field_galois_approximation hH hR h_aux_construction_prop
  obtain ⟨c₁, h_decay_upper, uniform_bound, hc₁⟩ : ∃ c₁ : ℕ, C_map_subtype_commutes ≤ c₁ ∧ cG ≤ c₁ ∧ 100 ≤ c₁ :=
    ⟨C_map_subtype_commutes + cG + 100, by omega, by omega, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 20 * c₁ + 2 := ⟨_, rfl⟩
  obtain ⟨c', hI'⟩ := galois_sieve_construction L c₁ 20 (by omega) (by norm_num)
  obtain ⟨c'', h_index_monotone⟩ := galois_sieve_construction L c₁ k (by omega) (by omega)
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 1000 * (C_map_subtype_commutes + 2) * (k + 2) * (c₁ + 2) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = k * c₁ := ⟨_, rfl⟩
  refine ⟨c' + c'' + A + B + 20 * c₁ + 2, ?_⟩
  intro w sc sc₁ g h1 hω hT he hτ hG hlo hY parameter_constraints_main hη σ q₀ p₀ hp₀ term_nvmhwj hq₀ κ _ _ hκ Lp amf_construction iA commuting_subalgebra_def hK hypothesis_ref h_compat
    h_locally_finite_type_3 h_f_ne_zero_2 val_2 d hi top Qs hQs N₀ u v' v₁ rho_image_in_adjoin _ rho_image_in_ball _ z h_coeff_bounded h_choose_property hu hv₁ hN₀ hz hypothesis_z approx_condition JB R derivative_extension_analytic derivation_basis_derivation_wronskian_galois_invariance ε shift_span_pair_third theta_in_nonunits
    hR1 h_radius_bound_2 hDA h_intro_var2 hε0 epsilon_minus_one_mem Ps hPs s minkowski_construction hs infl_s_le_iterate_2 field_val_2 a₂ ha₂ h_combined_3 htop
  have hermitian_matrix_eq : 1000 * (C_map_subtype_commutes + 2) * (k + 2) * (c₁ + 2) ≤ c' + c'' + A + B + 20 * c₁ + 2 := by rw [← hA]; omega
  have h_nonvanishing_6 : k * c₁ + 1 ≤ c' + c'' + A + B + 20 * c₁ + 2 := by rw [← hB]; omega
  obtain ⟨sc', torsion_pow_bound⟩ := hI' w sc g (main_construction_data_additive_combinatorics_sieve.full_approximation_property_field_sieve_construction.mono w (by omega) parameter_constraints_main)
  obtain ⟨scale_params_2, h_comap_mem⟩ := h_index_monotone w sc g (main_construction_data_additive_combinatorics_sieve.full_approximation_property_field_sieve_construction.mono w (by omega) parameter_constraints_main)
  have house_one_le_one_house_function_and_theta_polynomials : ∀ s₀ : sieve_parameter_context, Real.log s₀.Y ≤ s₀.T := fun s₀ => by
    have h0 := s₀.log_bound_13
    have hn : (1 : ℝ) ≤ s₀.n := by exact_mod_cast s₀.n_at_least_one
    have log_height_nonneg_2 : 0 ≤ Real.log s₀.Y := Real.log_nonneg (by linarith [s₀.Y_lower_bound_seven])
    have h2 := mul_le_mul_of_nonneg_right hn log_height_nonneg_2
    linarith
  let scale_params : sieve_parameter_context := { sc' with n := 1, n_at_least_one := le_rfl, log_bound_13 := by simpa using house_one_le_one_house_function_and_theta_polynomials sc' }
  let scale_params_4 : sieve_parameter_context := { scale_params_2 with n := 1, n_at_least_one := le_rfl, log_bound_13 := by simpa using house_one_le_one_house_function_and_theta_polynomials scale_params_2 }
  have valuation_bound_12 : (1 : ℝ) ≤ sc'.T := by linarith [sc'.sc_T_lower_bound]
  have hN1 : (1 : ℝ) ≤ sc'.T ^ c₁ := one_le_pow₀ valuation_bound_12
  let D : large_construction_data w (c' + c'' + A + B + 20 * c₁ + 2) c₁ k κ rho_image_in_adjoin rho_image_in_ball :=
    { sc := sc, sc₁ := sc₁, g := g, n₁ := h1, ω₁ := hω, T₁ := hT, e₁ := he, τ₁ := hτ, G₁ := hG, lo₁ := hlo,
      Y₁ := hY, jacobian_u_bound_exp := parameter_constraints_main, eta_lower_bound := hη, σ := σ, q₀ := q₀, p₀ := p₀, proj_p_eq_q := hp₀, frob_density_one := term_nvmhwj,
      q_le_two_x := hq₀, card_le := hκ, Lp := Lp, amf_construction := amf_construction, iA := iA, commuting_subalgebra_def := commuting_subalgebra_def, lower_monotone_in_level := hK, exp_upper_bound_4 := hypothesis_ref,
      tiles := h_compat, amf_construction_eq := h_locally_finite_type_3, h_amf_zero := h_f_ne_zero_2, construction_degree_le := val_2, Qs := Qs, h_good_bounds := hQs, u := u, v' := v',
      v₁ := v₁, z := z, bounding_formula := h_coeff_bounded, rho_image_in_ball_2 := h_choose_property, tendsto_bound := hu, t_pow_c_le_v1 := hv₁, h_approx_bound_24 := hN₀, card_log_bound := hz,
      norm_bounds_under_homomorphism := hypothesis_z, approx_condition := approx_condition, JB := JB, R := R, derivative_extension_analytic := derivative_extension_analytic, derivation_basis_derivation_wronskian_galois_invariance := derivation_basis_derivation_wronskian_galois_invariance, ε := ε, multi_sieve_quality_2 := shift_span_pair_third, sieve_quality := theta_in_nonunits,
      h_one_le_r := hR1, h_rc_le_beta := h_radius_bound_2, derivative_bound_2 := hDA, wronskian_bound := h_intro_var2, epsilon_nonneg := hε0, epsilon_at_most_one_over_hundred := epsilon_minus_one_mem, Ps := Ps,
      frobenius_condition := hPs, s := s, minkowski_construction := minkowski_construction, s_bounded := hs, infl_s_le_iterate := infl_s_le_iterate_2, galois_approx_nonneg := field_val_2, a₂ := a₂,
      beta_ratio_le := ha₂, a2_le_gbeta_t := h_combined_3, exp_upper_bound_2 := htop, sc' := sc', scale_params := scale_params, scale_params_2 := scale_params_2, scale_params_4 := scale_params_4,
      inner' := torsion_pow_bound, scaled_config_compat := h_comap_mem, n₁' := rfl, ω₁' := rfl, T₁' := rfl, e₁' := rfl, τ₁' := rfl,
      galois_group_eq := rfl, lo_eq_sc := rfl, Y₁' := rfl, n_eq_one := rfl, omega_eq := rfl, t_eq_2 := rfl, e_field_eq := rfl, tau_eq := rfl,
      g_eq := rfl, lo_eq_field := rfl, y_eq := rfl, N := ⌈sc'.T ^ c₁⌉₊,
      ratio_pos_x := Nat.ceil_pos.mpr (by linarith), dimension_at_least_eight := Nat.le_ceil _,
      cell_dimension_bound := (Nat.ceil_lt_add_one (by linarith)).le }
  obtain ⟨E, -, -, hE, -⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.setup_instance_with_nezero_nat (κ × Fin D.N → uniform_ball w.D rho_image_in_ball) ∅
  let X : κ × Fin D.N → saturation_set → uniform_ball w.D rho_image_in_ball := fun i o => E o i
  have hX : proper_analytic_action_data fun o i => X i o := hE
  obtain ⟨y_coord, Y_function_t_eq_s_plus_one, hyA, h_val_nonneg, h_val_bound_9, h_choose_5, d_le_b, h_dep_2⟩ := operator_sum_decomp D h_decay_upper (by omega) X hX
  obtain ⟨ŷ, pure_shimura_bounds_composite_structure, tiling_type, _, Z, one_point_weighted_sum_probabilistic_independence_bounds, h_morphism_eval, h_shimura_cond, term_kurtfa, h_disjoint_surj_3, hS1, hS2, det_diophantine, h_pair_7, hcap, hip, h_red⟩ :=
    geom_structure D uniform_bound (by omega) h_nonvanishing_6 X hX
  obtain ⟨B₁, B₂, h_b1_nonneg, hB₁, h_approx_seq, hB₂, hΦ₁, hΦ₂, chosen_property⟩ := field_large_sieve_bound.field_large_sieve_bound_2 D hc₁ (by omega) hX
  have h_t_ge_one : (1 : ℝ) ≤ D.scale_params_2.T := by linarith [D.scale_params_2.sc_T_lower_bound]
  have h_supported_by_k_2 : 1 ≤ w.supported_by_K_only := by
    obtain ⟨-, -, m₀, -, -, hm0, unitary_inverse_product, -⟩ := parameter_constraints_main.2.2.1
    have : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm0
    linarith
  have one_le_dim : (1 : ℝ) ≤ D.sc'.T := valuation_bound_12
  have term_hjesdr : (1 : ℝ) ≤ D.N := by exact_mod_cast D.ratio_pos_x
  set R₁ : ℝ := (D.N * D.R * D.sc'.T) ^ C_map_subtype_commutes with hR₁
  have r_one_le : 1 ≤ R₁ :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le term_hjesdr D.h_one_le_r) one_le_dim)
  set eigendecomposition_data : ℝ := max R₁ (D.scale_params_2.T ^ (c₁ + 110)) with hRs
  set cartan_matrix_condition : ℝ := max (max (D.N * D.derivative_extension_analytic + R₁) (D.N * D.derivation_basis_derivation_wronskian_galois_invariance + R₁)) (D.g.β * D.scale_params_2.T ^ c₁) with cartan_matrix_bound
  have h_witness_41 : 0 ≤ D.derivative_extension_analytic := multi_sieve_quality.s_nonneg w D.multi_sieve_quality_2
  have h_wronskian_nonneg : 0 ≤ D.derivation_basis_derivation_wronskian_galois_invariance := multi_sieve_quality.s_nonneg w D.sieve_quality
  have h_lattice_le_one : 1 ≤ eigendecomposition_data := le_max_of_le_left r_one_le
  have t_pow_le_truncation : ∀ j : ℕ, 0 ≤ D.scale_params_2.T ^ j := fun j => pow_nonneg (by linarith) j
  have beta_ne_zero : 0 ≤ D.g.β := D.g.beta_pos_x.le
  have lattice_bound_2 : eigendecomposition_data ≤ R₁ + D.scale_params_2.T ^ (c₁ + 110) :=
    max_le (le_add_of_nonneg_right (t_pow_le_truncation _)) (le_add_of_nonneg_left (by linarith))
  have cartan_nonneg : 0 ≤ cartan_matrix_condition := le_max_of_le_right (mul_nonneg beta_ne_zero (t_pow_le_truncation _))
  have cartan_matrix_bound_2 : cartan_matrix_condition ≤ D.N * D.sc.G + R₁ + D.g.β * D.scale_params_2.T ^ c₁ := by
    have hA' := mul_le_mul_of_nonneg_left D.derivative_bound_2 (Nat.cast_nonneg D.N)
    have hB' := mul_le_mul_of_nonneg_left D.wronskian_bound (Nat.cast_nonneg D.N)
    have beta_in_t := mul_nonneg beta_ne_zero (t_pow_le_truncation c₁)
    have h_min_spec : 0 ≤ (D.N : ℝ) * D.sc.G := mul_nonneg (Nat.cast_nonneg _) (by linarith [D.sc.sc_T_lower_bound, D.sc.t_upper_bound])
    refine max_le (max_le ?_ ?_) ?_ <;> linarith
  have h_mono_prop : ∀ {x : w.W.M.F} {R₀ B₀ e R₂ B₃ : ℝ}, w.approximation_sequence x R₀ B₀ e → R₀ ≤ R₂ → B₀ ≤ B₃ →
      w.approximation_sequence x R₂ B₃ e := fun ⟨y, hy, hd⟩ hR hB => ⟨y, hy.mono hR hB, hd⟩
  have hδ : (0 : ℝ) < (D.scale_params_2.T ^ 20)⁻¹ := inv_pos.mpr (pow_pos (by linarith) _)
  have hδ1 : (D.scale_params_2.T ^ 20)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h_t_ge_one)
  have hρ : (0 : ℝ) < (⌈D.scale_params_2.T ^ 10⌉₊ : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (pow_pos (by linarith) _))
  have h_log_nonneg_29 : 0 ≤ Real.log (100 * eigendecomposition_data / (D.scale_params_2.T ^ 20)⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ h_t_ge_one)
  have h_pow_le_bound_3 : D.scale_params_2.T ^ (c₁ + 110) ≤ 22 * eigendecomposition_data + 56 := by
    have := le_max_right R₁ (D.scale_params_2.T ^ (c₁ + 110)); linarith
  have h_pow_le_pow_6 : D.scale_params_2.T ^ cG ≤ D.scale_params_2.T ^ (c₁ + 110) := pow_le_pow_right₀ h_t_ge_one (by omega)
  have exists_rat_bound : ∃ S₁ : w.W.M.F, w.IsRat S₁ (22 * eigendecomposition_data + 56)
      (2 * cartan_matrix_condition + 2 * B₁ + 100 * w.supported_by_K_only * eigendecomposition_data * Real.log (100 * eigendecomposition_data / (D.scale_params_2.T ^ 20)⁻¹)) ∧
      exists_renaming_stabilizer_probabilistic_independence_bounds_3 S₁ ∧ dist S₁ pure_shimura_bounds_composite_structure ≤ (D.scale_params_2.T ^ 20)⁻¹ := by
    obtain ⟨S₁, hS₁, h_sum_in_span⟩ := h_pair_7
    refine ⟨S₁, hS₁.mono (by linarith) ?_, Ext.finite_step_range_condition.field_ext_property_implies hS₁.fin, h_sum_in_span⟩
    have h1 : D.g.β * D.scale_params_2.T ^ cG ≤ cartan_matrix_condition :=
      le_max_of_le_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_t_ge_one uniform_bound) beta_ne_zero)
    have h2 : 0 ≤ 100 * (w.supported_by_K_only : ℝ) * eigendecomposition_data * Real.log (100 * eigendecomposition_data / (D.scale_params_2.T ^ 20)⁻¹) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h_log_nonneg_29
    linarith
  have hFa : ∃ f : w.W.M.F, w.IsRat f (22 * eigendecomposition_data + 56) B₂ ∧ exists_renaming_stabilizer_probabilistic_independence_bounds_3 f ∧
      dist f ((⌈D.scale_params_2.T ^ 10⌉₊ : ℝ).toNNReal • D.function_definable X) ≤ (D.scale_params_2.T ^ 20)⁻¹ := by
    obtain ⟨f, hf, bilinear_form_action_on_basis⟩ := chosen_property
    exact ⟨f, hf.mono h_pow_le_bound_3 le_rfl, Ext.finite_step_range_condition.field_ext_property_implies hf.fin, bilinear_form_action_on_basis⟩
  have h_deficiency_bound : w.corrected_integral_def (D.ν X) y_coord ≤ D.N * (D.derivative_extension_analytic - ∑ p ∈ D.Ps ∪ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * ∑ α,
      ((D.g.interval_indicator_function (D.iA α) (D.commuting_subalgebra_def α)).power_param (D.g.β * Real.exp (D.commuting_subalgebra_def α * D.g.η)) (D.norm_estimate_quadratic_remainder α p) (p.1.P : ℕ) -
        (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z))) +
      (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ C_map_subtype_commutes := by simpa only [sub_sub] using h_val_bound_9
  have star_map_eq : w.corrected_integral_def (D.ν X) Y_function_t_eq_s_plus_one ≤ D.N * (D.derivation_basis_derivation_wronskian_galois_invariance - ∑ p ∈ D.Ps ∪ D.P₂, w.normalized_log_norm_field_ext_galois_submodule p * ∑ α,
      (((D.amf_construction α).truncated_function_extension (D.iA α)).power_param (D.g.β * Real.exp (D.iA α * D.g.η)) (D.norm_estimate_quadratic_remainder α p) (p.1.P : ℕ) -
        (D.g.β / D.sc'.T + 400 * w.supported_by_K_only * D.ε * D.place_weight_algebraic_independence_transformed_family p * Real.sqrt D.z))) +
      (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ C_map_subtype_commutes := by simpa only [sub_sub] using h_dep_2
  have pairing_nonneg : 0 ≤ 4 * (w.supported_by_K_only : ℝ) * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N) :=
    mul_nonneg (mul_nonneg (by positivity) (add_nonneg D.epsilon_nonneg (one_div_nonneg.mpr (by linarith))))
      (Real.sqrt_nonneg _)
  have h_nonneg_sqrt : 0 ≤ (D.scale_params_2.T ^ 5)⁻¹ * Real.sqrt (Fintype.card κ * D.N) :=
    mul_nonneg (inv_nonneg.mpr (t_pow_le_truncation 5)) (Real.sqrt_nonneg _)
  have main_approx_result := D.main_approximation_theorem_algebraic_independence_transformed_family hX (hyA.mono (le_max_left _ _) (le_max_of_le_left (le_max_left _ _)))
    (h_choose_5.mono (le_max_left _ _) (le_max_of_le_left (le_max_right _ _))) h_deficiency_bound star_map_eq h_val_nonneg d_le_b
    (h_mono_prop hΦ₁ (le_max_right _ _) le_rfl) (h_mono_prop hΦ₂ (le_max_right _ _) le_rfl) one_point_weighted_sum_probabilistic_independence_bounds ⟨h_morphism_eval, h_shimura_cond, term_kurtfa⟩ h_disjoint_surj_3
    ⟨hS1, hS2, det_diophantine⟩ exists_rat_bound hFa hcap hip h_red h_lattice_le_one cartan_nonneg h_b1_nonneg h_approx_seq hδ hδ1 hδ hδ1 hρ pairing_nonneg h_nonneg_sqrt
  have hG' : Real.log (D.g.β * D.sc'.G) ≤ D.sc'.T := field_large_sieve_bound.log_bound_field hc₁ torsion_pow_bound.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact D.field_approximation_bound (iterated_power_tower_bounded_height_finiteness := w.weighted_log_distance (D.ν X)) h_decay_upper (by omega) hermitian_matrix_eq rfl rfl (Nat.le_ceil _) h_b1_nonneg hB₁ h_approx_seq hB₂
    h_nonneg_sqrt le_rfl (additive_combinatorics_sieve.Field.field_galois_approximation.lipschitz_constant_nonneg _) (D.weight_bound_by_primes hX) hG' (fun p hp α => D.exponential_difference_bound hp α)
    D.sum_log_eq_log_norm D.ps_disjoint_p2 hc₁ h_lattice_le_one lattice_bound_2 cartan_nonneg cartan_matrix_bound_2 main_approx_result

end additive_combinatorics_sieve.Field.field_galois_approximation
