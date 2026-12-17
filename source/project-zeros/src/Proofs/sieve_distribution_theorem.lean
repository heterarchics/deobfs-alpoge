module
public import Proofs.crt_triple_reconstruction
public import Proofs.cell_distance_bound
public import Proofs.conditional_projection_equiv
public import Proofs.weighted_integral_cone
public import Proofs.sieve_bound_inequality
public import Proofs.sieve_spectral_inequality
public import Proofs.height_increment_crt
public import Proofs.entropy_prime_bound
public import Proofs.stabilizer_frame_bound
public import Proofs.sieve_tuple_preservation
public import Proofs.cost_upper_bound
public import Proofs.sieve_function_weighted_sum
public import Proofs.sqrt_norm_bounds
public import Proofs.equidistribution_density
public import Proofs.cone_evaluation_bounds_3
public import Proofs.rational_approximation_bounds_5
public import Proofs.integral_element_isometry

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.crt_frame_approximation.sieve_distribution

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation

theorem preservation_of_uniform_distribution {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q q' ceiling_of_N : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (ceiling_of_N α)] [∀ α, NeZero (q' α)] (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1)) (E : ∀ k : σ × Fin N, product_finite_type → ZMod (ceiling_of_N k.1))
    (X' : ∀ k : σ × Fin N, product_finite_type → ZMod (q' k.1)) (hU : uniform_random_variable (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    uniform_random_variable (fun ω k => combine_zmod_values ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (ceiling_of_N k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((ceiling_of_N k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (ceiling_of_N k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (ceiling_of_N k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties.indep_equiv_map hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (combine_zmod_values ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, combine_zmod_values]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact pair_uniformity_implies_first_component h1

theorem nonnegativity_of_sieve_distribution (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : 0 ≤ sum_of_integrals n a :=
  Finset.sum_nonneg fun _ _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ => NNReal.coe_nonneg _

theorem main_sieve_theorem_sieve_distribution (hH : uniform_nonempty_property) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : main_construction_data_additive_combinatorics_sieve), isometry_on_units w.A →
    ∀ (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ), approx_condition_D c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω → 0 < Fintype.card σ →
    ∀ (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.field_sieve_data sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → structure_with_cell_distance_bound w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : product_finite_type → ZMod (q' α)), uniform_random_variable X →
        |norm_from_origin ((ζ' α h).Y X) ^ 2 - weighted_integral_sum_additive_combinatorics_sieve sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : approximation_data_field_sieve_construction w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : product_finite_type → ∀ k : σ × Fin N, ZMod (q k.1), uniform_random_variable X → w.approximation_sequence (y.Y X) R D o ∧
        dist (y.Y X) (w.build_mf_from_j_x N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∀ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z → Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → ∑ j, Real.log (Q j) ≤ 2 * z → (∀ j, A j ⊆ ch) →
      (∀ j, ∀ X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1), uniform_random_variable (fun ω k => X k ω) →
        N * ∑ α ∈ A j, sum_of_integrals sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.apply_pl_b_to_v (Q j) (w.build_mf_from_j_x N J X) (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω (Q j) (A j) X)) →
    ∀ (ceiling_of_N : σ → ℕ) [∀ α, NeZero (ceiling_of_N α)], (∀ α ∈ ch, ceiling_of_N α = product_primes_containing Q A α) →
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (ceiling_of_N α) P) →
      (∀ α ∈ ch, (ceiling_of_N α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : product_finite_type → jacobian_chart_compatibility_lifting N ch q ceiling_of_N) (Z : product_finite_type → weight_function_bounds N ch q q'), uniform_random_variable (shifted_pair C Z) →
      ∃ R₁ D₁ : ℝ, R₁ ≤ 4 * sc.T ^ 2 ∧
        R₁ + 1 ≤ 2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T ∧
        D₁ ≤ 2 * g.β * sc.T ∧
        D₁ ≤ D - N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, sum_of_integrals sc.n (a α) +
          ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) ∧
        w.approximation_sequence (pre N ch q q' ceiling_of_N y (S ^ 10).toNNReal C Z) R₁ D₁ (o + 1 / sc.T) := by
  obtain ⟨group_action_orbit_separation, orbit_separation_2, h_intro_param_3⟩ := main_sieve_bound_existence
  obtain ⟨nat_seq_to_real_seq, hI⟩ := frame_bound.frame_bound_estimate hH
  obtain ⟨tower_height_base, hB⟩ := sieve_tuple_preservation.large_sieve_main_inequality_sieve_tuple_preservation hH
  obtain ⟨cN, h_root_intro⟩ := cost_bounds.main_cost_upper_bound_cost_bounds group_action_orbit_separation orbit_separation_2
  refine ⟨max (max (max nat_seq_to_real_seq tower_height_base) cN) 2, ?_⟩
  intro c hc w hw sc g S z hmid σ _ _ N a q Ω _ hfr hσ J M hM1 hM2 hM3 ch q' _ h_radius hypothesis_6 ζ' hζ' y R D o ε hy
    hR1 valuation_compat hD1 local_cont_diff_congruence_2 h_eq_image surj_witness_3 epsilon_minus_one_mem hε2 m Q A hm hQ pair_second_component hL hA' hprim ceiling_of_N _ h_n_inl hcop h_bound_126 C Z h_param_14
  have h_is_integral_16 : nat_seq_to_real_seq ≤ c := by omega
  have h_nonvanishing_5 : tower_height_base ≤ c := by omega
  have pow_le_house_pow : cN ≤ c := by omega
  have norm_inv_two_complex_le_one : 2 ≤ c := by omega
  have hz : (100 : ℝ) ≤ z := hmid.h_z_lower_bound
  have hS1 : (1 : ℝ) ≤ S := by linarith [hmid.kappa_z_bound]
  have h_s_ge_ten : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ hS1
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hfr.n_at_least_eight
  have hcs : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hσ
  have combined_geometry_hyp : (1 : ℝ) ≤ ((Fintype.card σ * N : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have h_one_le_bound_2 : (1 : ℝ) ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) := by nlinarith
  have h_sqrt_ge_one_3 : (1 : ℝ) ≤ Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) := by
    have := Real.sqrt_le_sqrt h_one_le_bound_2
    rwa [Real.sqrt_one] at this
  have hρ : ((S ^ 10).toNNReal : ℝ) = S ^ 10 := Real.coe_toNNReal _ (by positivity)
  have scaling_factor_nonneg : 0 ≤ scaling_factor_spectral_character_approximation sc g := by
    unfold scaling_factor_spectral_character_approximation
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) g.beta_pos_x.le) (Real.exp_pos _).le
  have ht : ((scaling_factor_spectral_character_approximation sc g).toNNReal : ℝ) = scaling_factor_spectral_character_approximation sc g := Real.coe_toNNReal _ scaling_factor_nonneg
  obtain ⟨X₁, E, X', hU, hrm, -, -, -⟩ := list_decoding_error_bound_2 N ch q q' ceiling_of_N w C Z h_param_14
  have maps_to_approx : uniform_random_variable (fun ω k => lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k) := by
    have e : (fun ω k => lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k) = fun ω k => combine_zmod_values ch X₁ E X' k ω := by
      funext ω k
      exact hrm k ω
    rw [e]
    exact preservation_of_uniform_distribution ch X₁ E X' hU
  obtain ⟨hyA, h_directed⟩ := hy _ maps_to_approx
  have hC : uniform_random_variable C := h_param_14.fst_2
  have h_height_axiom : entropy_decomposition_determinant.probabilistic_independence_bounds.H C ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) :=
    entropy_via_factorization.entropy_bound_via_prime_factorization N ch q ceiling_of_N (by linarith) hfr.log_q_le_t Q A h_n_inl hL C hC
  have hnx : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C) ^ 2 ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) := by
    rw [norm_sq_W_eq_H hC.1]
    exact h_height_axiom
  have h_dioph_approx_cond : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C) ≤ Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hnx)
  have h4 : (1 : ℝ) ≤ 4 * sc.T * S ^ 10 := by nlinarith
  have hδ1 : 1 / (4 * sc.T * S ^ 10) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact h4
  obtain ⟨yr, hyr, hdr, -⟩ := rational_approximation_of_family w.f_prime_additive hC.1 h_sqrt_ge_one_3 (by positivity) hδ1
    (by rw [Real.sq_sqrt (by linarith)]; exact h_height_axiom)
  have h_intro_var_28 : w.approximation_sequence ((S ^ 10).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C)
      (cost_bounds.entropy_bound_term sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)))
      (cost_bounds.scaled_sqrt_bound_cost_bounds S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))) (1 / (4 * sc.T)) := by
    have h0 : w.approximation_sequence ((S ^ 10).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C)
        (((S ^ 10).toNNReal : ℝ) * (20 * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) *
          (1 + Real.log (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10))))))
        (((S ^ 10).toNNReal : ℝ) * (2000 * (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) + 1)))
        (((S ^ 10).toNNReal : ℝ) * (1 / (4 * sc.T * S ^ 10))) :=
      ⟨(S ^ 10).toNNReal • yr, IsRat.smul w.f_prime_additive hyr _, by
        rw [normed_smul_metric_space.dist_smul_nnreal]
        exact mul_le_mul_of_nonneg_left hdr (NNReal.coe_nonneg _)⟩
    refine additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono _ h0 ?_ ?_ ?_
    · rw [hρ]
      exact le_of_eq rfl
    · rw [hρ]
      exact le_of_eq rfl
    · rw [hρ]
      apply le_of_eq
      field_simp
  have h_annihilator_witness : (1 : ℝ) ≤ cost_bounds.entropy_bound_term sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) := by
    unfold cost_bounds.entropy_bound_term
    have pair_fst_arg : (1 : ℝ) ≤ Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10)) := by
      rw [one_div, div_inv_eq_mul]
      exact one_le_mul_of_one_le_of_one_le h_sqrt_ge_one_3 h4
    have hl := Real.log_nonneg pair_fst_arg
    have h1 := mul_le_mul h_sqrt_ge_one_3 (by linarith : (1 : ℝ) ≤ 1 + Real.log
      (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10)))) zero_le_one (by positivity)
    have h2 : (1 : ℝ) ≤ 20 * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) *
        (1 + Real.log (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10)))) := by
      linarith
    exact one_le_mul_of_one_le_of_one_le h_s_ge_ten h2
  have rho_cont_diff : (1 : ℝ≥0) ≤ (S ^ 10).toNNReal := by
    have : (1 : ℝ) ≤ ((S ^ 10).toNNReal : ℝ) := by rw [hρ]; exact h_s_ge_ten
    exact_mod_cast this
  have h_nonneg_defect : o ≤ 1 := surj_witness_3.trans (inv_le_one_of_one_le₀ h_s_ge_ten)
  have h_one_le_pow_13 := h_intro_param_3 w (y.Y fun ω k => lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C) R D o
    (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))
    (cost_bounds.entropy_bound_term sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)))
    (cost_bounds.scaled_sqrt_bound_cost_bounds S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))) sc.T (S ^ 10).toNNReal
    (scaling_factor_spectral_character_approximation sc g).toNNReal (Finset.univ.image Q)
    (fun P => w.apply_pl_b_to_v P (y.Y fun ω k => lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k)
      ((scaling_factor_spectral_character_approximation sc g).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C))
    (y.mean _ maps_to_approx) hyA (to_is_integral hC.1) hnx h_intro_var_28 hR1 h_one_le_bound_2 h_annihilator_witness
    (by unfold cost_bounds.scaled_sqrt_bound_cost_bounds; positivity) hT h_eq_image h_nonneg_defect rho_cont_diff (fun P _ => le_rfl)
  have log_sum_eq : ∑ P ∈ Finset.univ.image Q, Real.log P = ∑ j, Real.log (Q j) :=
    Finset.sum_image fun i _ j _ h => hQ h
  have h_sum_mult_log : ∑ P ∈ Finset.univ.image Q, Real.log P * w.apply_pl_b_to_v P (y.Y fun ω k => lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k)
        ((scaling_factor_spectral_character_approximation sc g).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C) =
      ∑ j, Real.log (Q j) * w.apply_pl_b_to_v (Q j) (y.Y fun ω k => lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k)
        ((scaling_factor_spectral_character_approximation sc g).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C) :=
    Finset.sum_image fun i _ j _ h => hQ h
  have h_log_eq : ∀ j, 0 ≤ Real.log (Q j) := fun j => Real.log_nonneg (by
    have := (Q j).prop.two_le
    exact_mod_cast (by omega : 1 ≤ (Q j : ℕ)))
  have h_diag_eq_pow := hB c h_nonvanishing_5 w hw sc g S z hmid σ N a q Ω hfr J ch q' m Q A hQ pair_second_component hA' hprim ceiling_of_N h_n_inl h_bound_126 C Z h_param_14
    (y.Y fun ω k => lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k) ε (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) epsilon_minus_one_mem h_directed hnx
  have h_sum_integral_eq : N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, sum_of_integrals sc.n (a α) -
      (∑ j, Real.log (Q j)) * (2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 +
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 + ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) *
        scaling_factor_spectral_character_approximation sc g * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))) ≤
      ∑ j, Real.log (Q j) * w.apply_pl_b_to_v (Q j) (y.Y fun ω k => lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k)
        ((scaling_factor_spectral_character_approximation sc g).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (h_diag_eq_pow j) (h_log_eq j)
    linarith
  have hIp := hI c h_is_integral_16 w hw sc g S z hmid σ N a q Ω hfr J M hM1 hM2 hM3 ch q' h_radius hypothesis_6 ζ' hζ' m Q A hm hQ pair_second_component hL
    hA' ceiling_of_N h_n_inl hcop h_bound_126 C Z h_param_14
  have h_inner_bound_6 : inner_product_form (y.Y fun ω k => lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C) ≤
      100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T + ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) *
        Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) := by
    have hd := entropy_decomposition_determinant.normed_smul_metric_space.inner_lipschitz_in_second_arg (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C) (y.Y fun ω k => lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k)
      (w.build_mf_from_j_x N J fun k ω => lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k)
    rw [inner_symm_normed_cone_structure (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C), inner_symm_normed_cone_structure (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C)] at hd
    have hm := mul_le_mul h_dioph_approx_cond h_directed dist_nonneg (Real.sqrt_nonneg _)
    linarith
  have z_in_closed_ball : (sc.n : ℝ) * (g.K * g.η) ≤ z := by
    have h1 := Real.add_one_le_exp (g.K * g.η)
    have h2 : g.K * g.η ≤ 1 := by linarith [hmid.exp_neg_keta_le_three_pow]
    calc (sc.n : ℝ) * (g.K * g.η) ≤ sc.n * 1 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ ≤ z := by linarith [hmid.n_le_two_en]
  have he : 100 * sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ 2)⁻¹ :=
      hmid.beta_T_bounds.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx norm_inv_two_complex_le_one))
    calc 100 * sc.e * sc.T ≤ 100 * (sc.T ^ 2)⁻¹ * sc.T := by gcongr
      _ = 100 / sc.T := by field_simp
      _ ≤ 1 := by rw [div_le_one (by linarith)]; exact hT
  have h_build_mf_eq := spectral_character_approximation.sieve_error_bounds.sieve_weighted_sum_bounds.character_sum_bound w (fun k : σ × Fin N => J k.1) (fun k => hfr.tiles k.1) z_in_closed_ball he
    (fun k ω => lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k) maps_to_approx
  rw [Fintype.card_prod, Fintype.card_fin] at h_build_mf_eq
  have h_strict_witness : norm_from_origin (y.Y fun ω k => lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k) ≤
      Real.sqrt (((Fintype.card σ * N : ℕ) : ℝ) * (z + 1)) + ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
    have h1 := spectral_character_approximation.canonical_submodule_pair.sqrt_norm_bounds.norm_le_norm_add_dist (y.Y fun ω k => lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k)
      (w.build_mf_from_j_x N J fun k ω => lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k)
    have h2 : norm_from_origin (w.build_mf_from_j_x N J fun k ω => lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k) ≤
        Real.sqrt (((Fintype.card σ * N : ℕ) : ℝ) * (z + 1)) := by
      exact h_build_mf_eq
    linarith
  obtain ⟨r_ge_four, hRS, obtain_mid_result, h_diff_det⟩ := h_root_intro c pow_le_house_pow sc g S z hmid σ N a q Ω hfr hσ R D o ε (∑ j, Real.log (Q j))
    (N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, sum_of_integrals sc.n (a α))
    (inner_product_form (y.Y fun ω k => lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C))
    (norm_from_origin (y.Y fun ω k => lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k)) hR1 valuation_compat hD1 local_cont_diff_congruence_2 h_eq_image surj_witness_3 epsilon_minus_one_mem hε2
    (Finset.sum_nonneg fun j _ => h_log_eq j) hL
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (h_log_eq j) (Finset.sum_nonneg fun α _ => nonnegativity_of_sieve_distribution _ _)))
    h_inner_bound_6 (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) h_strict_witness
  refine ⟨_, _, r_ge_four, hRS, obtain_mid_result, h_diff_det, ?_⟩
  refine additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono _ h_one_le_pow_13 le_rfl ?_ le_rfl
  rw [log_sum_eq, h_sum_mult_log, hρ, ht]
  unfold cost_bounds.total_cost_expression
  linarith [h_sum_integral_eq]

end spectral_character_approximation.crt_frame_approximation.sieve_distribution
