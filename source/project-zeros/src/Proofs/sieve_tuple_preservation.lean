module
public import Proofs.crt_triple_reconstruction
public import Proofs.cell_distance_bound
public import Proofs.conditional_projection_equiv
public import Proofs.weighted_integral_cone
public import Proofs.sieve_bound_inequality
public import Proofs.sieve_spectral_inequality
public import Proofs.height_increment_crt
public import Proofs.bilinear_form_lipschitz_bounds
public import Proofs.coboundary_entropy
public import Proofs.cone_evaluation_bounds_3
public import Proofs.equidistribution_density
public import Proofs.projection_orth_decomp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.crt_frame_approximation.sieve_tuple_preservation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation

private theorem transformed_tuple_preserves_property {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q q' ceiling_of_N : σ → ℕ}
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

theorem large_sieve_main_inequality_sieve_tuple_preservation (hH : uniform_nonempty_property) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : main_construction_data_additive_combinatorics_sieve), isometry_on_units w.A →
    ∀ (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ), approx_condition_D c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)]
      (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) →
      (∀ j, ∀ X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1), uniform_random_variable (fun ω k => X k ω) →
        N * ∑ α ∈ A j, sum_of_integrals sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.apply_pl_b_to_v (Q j) (w.build_mf_from_j_x N J X) (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω (Q j) (A j) X)) →
    ∀ (ceiling_of_N : σ → ℕ) [∀ α, NeZero (ceiling_of_N α)], (∀ α ∈ ch, ceiling_of_N α = product_primes_containing Q A α) →
      (∀ α ∈ ch, (ceiling_of_N α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : product_finite_type → jacobian_chart_compatibility_lifting N ch q ceiling_of_N) (Z : product_finite_type → weight_function_bounds N ch q q'), uniform_random_variable (shifted_pair C Z) →
    ∀ (y₀ : w.A.M.F) (ε Hx : ℝ), 0 ≤ ε →
      dist y₀ (w.build_mf_from_j_x N J fun k ω => lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k) ≤
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) →
      norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C) ^ 2 ≤ Hx →
    ∀ j, N * ∑ α ∈ A j, sum_of_integrals sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 -
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 -
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * scaling_factor_spectral_character_approximation sc g * Real.sqrt Hx ≤
      w.apply_pl_b_to_v (Q j) y₀ ((scaling_factor_spectral_character_approximation sc g).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C) := by
  obtain ⟨c₀, hR⟩ := sieve_main_inequality_spectral_character_approximation hH
  refine ⟨c₀, ?_⟩
  intro c hc w hw sc g S z h_card_bound_14 σ _ _ N a q Ω _ h_extra_hypothesis_4 J ch q' _ m Q A hQ pair_second_component hA hyp ceiling_of_N _ h_n_inl h_log_le_transfer C Z h_param_14 y₀ ε Hx
    hε hy₀ h_remaining_26 j
  obtain ⟨X₁, E, X', hU, hrm, h_kernel_bound_2, -, -⟩ := crt_frame_approximation.list_decoding_error_bound_2 N ch q q' ceiling_of_N w C Z h_param_14
  have hUV : uniform_random_variable (fun ω k => combine_zmod_values ch X₁ E X' k ω) := transformed_tuple_preserves_property ch X₁ E X' hU
  have h1 := hyp j (combine_zmod_values ch X₁ E X') hUV
  have h2 := hR c hc w hw sc g S z h_card_bound_14 σ N a q Ω h_extra_hypothesis_4 J ch q' ceiling_of_N m Q A hQ pair_second_component hA h_n_inl h_log_le_transfer X₁ E X' hU j
  rw [← h_kernel_bound_2] at h2
  have h_build_mf_eq : w.build_mf_from_j_x N J (fun k ω => lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k) = w.build_mf_from_j_x N J (combine_zmod_values ch X₁ E X') := by
    congr 1; funext k ω; exact hrm k ω
  rw [h_build_mf_eq] at hy₀
  set y := w.build_mf_from_j_x N J (combine_zmod_values ch X₁ E X') with hy
  set t : ℝ := scaling_factor_spectral_character_approximation sc g with ht
  set x := t.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C with hx
  have height_of_finite_family_nonneg : 0 ≤ t := by
    rw [ht]; unfold scaling_factor_spectral_character_approximation
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) g.beta_pos_x.le) (Real.exp_pos _).le
  have hxm : x.step_mean = 0 := by
    rw [hx, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, localized_coboundary_vanishes w.A.toadmissible_structure_entropy_decomposition_determinant (independent_family_measure.indep_fst h_param_14).1, mul_zero]
  have key := ((w.A.pl (Q j)).g_lipschitz_and_bilinear_bound y y₀).2.2.2.2 ((w.A.pl (Q j)).base_point x) filtration_data_field_galois_approximation.o
    ((w.A.pl (Q j)).g_lipschitz_and_bilinear_bound x x).2.1 (w.A.pl (Q j)).rank_zero_eq_zero
  simp only [(w.A.pl (Q j)).b_at_origin_is_zero, sub_zero] at key
  rw [(w.A.pl (Q j)).dist_projection_to_origin_eq_norm, zero_component_implies_identity_additive_combinatorics_sieve hxm] at key
  have hc' : dist y.is_rat_of y₀.is_rat_of ≤ dist y y₀ := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (submodule_index_one w.A) y y₀
  have log_lead_exists : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C) ≤ Real.sqrt Hx := by
    have := Real.abs_le_sqrt h_remaining_26
    rwa [abs_of_nonneg (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _)] at this
  have hnx : norm_from_origin x = t * norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C) := by
    rw [hx, normed_smul_metric_space.norm_smul_nnreal, Real.coe_toNNReal _ height_of_finite_family_nonneg]
  have hd : dist y y₀ ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by rw [dist_comm]; exact hy₀
  have H_product_rule : dist y.is_rat_of y₀.is_rat_of * norm_from_origin x ≤
      ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * t * Real.sqrt Hx := by
    rw [hnx]
    calc dist y.is_rat_of y₀.is_rat_of * (t * norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C))
        ≤ (ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) * (t * Real.sqrt Hx) :=
          mul_le_mul (hc'.trans hd) (mul_le_mul_of_nonneg_left log_lead_exists height_of_finite_family_nonneg)
            (mul_nonneg height_of_finite_family_nonneg (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _)) (mul_nonneg hε (Real.sqrt_nonneg _))
      _ = ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * t * Real.sqrt Hx := by ring
  have hb : w.apply_pl_b_to_v (Q j) y x - w.apply_pl_b_to_v (Q j) y₀ x ≤
      ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * t * Real.sqrt Hx := by
    unfold main_construction_data_additive_combinatorics_sieve.apply_pl_b_to_v
    exact (le_abs_self _).trans (key.trans H_product_rule)
  linarith

end spectral_character_approximation.crt_frame_approximation.sieve_tuple_preservation
