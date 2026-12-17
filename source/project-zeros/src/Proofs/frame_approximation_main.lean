module
public import Proofs.crt_triple_reconstruction
public import Proofs.cell_distance_bound
public import Proofs.conditional_projection_equiv
public import Proofs.weighted_integral_cone
public import Proofs.rational_approx_bounds
public import Proofs.box_product_factorization
public import Proofs.multi_coord_distance
public import Proofs.noise_shift_invariance
public import Proofs.transform_property_preservation
public import Proofs.conditional_expectation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.crt_frame_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation

theorem frame_approximation_main (hH : uniform_nonempty_property) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : main_construction_data_additive_combinatorics_sieve), isometry_on_units w.A →
    ∀ (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ), approx_condition_D c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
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
    ∀ (ceiling_of_N : σ → ℕ) [∀ α, NeZero (ceiling_of_N α)], (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (ceiling_of_N α) P) →
      (∀ α ∈ ch, (ceiling_of_N α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : product_finite_type → jacobian_chart_compatibility_lifting N ch q ceiling_of_N) (Z : product_finite_type → weight_function_bounds N ch q q'), uniform_random_variable (shifted_pair C Z) →
      dist (preserves_truncation Z (pre N ch q q' ceiling_of_N y (S ^ 10).toNNReal C Z))
          ((approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toapproximation_data_field_sieve_construction)
            (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toapproximation_data_field_sieve_construction)).Y Z) ≤
        (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
  obtain ⟨c₀, hc₀⟩ := rational_approximation_bounds_2.main_approximation_bound_rational_approximation_bounds_4 hH
  refine ⟨c₀, ?_⟩
  intro c hc w hw sc g S z h_card_bound_14 σ _ _ N a q Ω _ h_extra_hypothesis_4 J M hM h_main_hypothesis h_ch_3 ch q' _ h5 approximation_bound_4 ζ' hζ' y R D o ε hy
    hR1 hRT hD0 h_d_in_adjoin h_o_nonneg ho hε0 epsilon_minus_one_mem ceiling_of_N _ hcop h_bound_126 C Z h_param_14
  obtain ⟨X₁, E, X', hU, hrm, h_kernel_bound_2, hch, hoff⟩ := crt_frame_approximation.list_decoding_error_bound_2 N ch q q' ceiling_of_N w C Z h_param_14
  set ρ : ℝ≥0 := (S ^ 10).toNNReal with hρ
  have h_height_bound_6 : (100 : ℝ) ≤ S := h_card_bound_14.h_z_lower_bound.trans h_card_bound_14.kappa_z_bound
  have hT : 0 < sc.T := by linarith [sc.sc_T_lower_bound]
  have rho_cont_diff : 1 ≤ ρ := by
    rw [hρ, ← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal (one_le_pow₀ (by linarith))
  have hδ : ∀ (k : σ × Fin N) (hk : k.1 ∈ ch),
      dist ((J k.1).Y (combine_zmod_values ch X₁ E X' k) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (X₁ k) (E k)))
        ((ζ' k.1 hk).Y (X' k) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (X₁ k) (E k))) ^ 2 ≤ 100 / Real.sqrt sc.T := by
    intro k hk
    have h_upper_bound_7 : uniform_random_variable (fun o => (X₁ k o, E k o, X' k o)) :=
      ((indep_pi_iff (E := fun k o => (X₁ k o, E k o, X' k o))).1 hU).1 k
    have h1 := (hc₀ c hc w hw sc g S z h_card_bound_14 (a k.1) (h_extra_hypothesis_4.tiles k.1) (q k.1) (h_extra_hypothesis_4.log_q_le_t k.1) (J k.1) (M k.1)
      (hM k.1) (h_main_hypothesis k.1) (h_ch_3 k.1) (q' k.1) (h5 k.1 hk) (ζ' k.1 hk) (hζ' k.1 hk) (ceiling_of_N k.1) (hcop k.1 hk)
      (h_bound_126 k.1 hk) (X₁ k) (E k) (X' k) h_upper_bound_7).2 ρ rho_cont_diff
    have hrv : combine_zmod_values ch X₁ E X' k = fun o => X₁ k o + ((E k o).val : ZMod (q k.1)) +
        ((ceiling_of_N k.1 * (X' k o).val : ℕ) : ZMod (q k.1)) := by
      funext o
      simp only [combine_zmod_values, if_pos hk]
    rw [hrv]
    exact h1
  have H_product_rule := product_transform_stability.multi_coordinate_distance_bound J ζ' X₁ E X' hU ρ (by positivity) hδ
  have fiber_product_construction := product_transform_stability.box_product_factorization J ζ' Z X₁ E X' hU (fun k hk ω => (hch k hk ω).2.2) hoff
  have u_r_nonneg : uniform_random_variable (fun ω k => combine_zmod_values ch X₁ E X' k ω) := product_transform_stability.transformed_tuple_preserves_property X₁ E X' hU
  have h_directed := (hy (fun ω k => combine_zmod_values ch X₁ E X' k ω) u_r_nonneg).2
  have lifted_eval_eq_combine : (fun o => crt_frame_approximation.lifted_one_point_eval N ch q q' ceiling_of_N (C o, Z o)) = fun o k => combine_zmod_values ch X₁ E X' k o := by
    funext o k
    exact hrm k o
  have hpre : crt_frame_approximation.pre N ch q q' ceiling_of_N y ρ C Z =
      y.Y (fun o k => combine_zmod_values ch X₁ E X' k o) ⊞₂ ρ • w.build_mf_from_x1_e ch X₁ E := by
    unfold crt_frame_approximation.pre
    rw [lifted_eval_eq_combine, h_kernel_bound_2]
  have hcan := product_transform_stability.noise_stability_under_shift (w := w)
    (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toapproximation_data_field_sieve_construction)
      (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toapproximation_data_field_sieve_construction)) C Z h_param_14 ρ
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ ((Fintype.card σ * N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsq : (sc.T ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.sqrt sc.T)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hT.le]
    norm_num
  have s_pow_20_pos : (100 : ℝ) ≤ S ^ 20 := h_height_bound_6.trans (le_self_pow₀ (by linarith) (by norm_num))
  have key : 100 / Real.sqrt sc.T ≤ (S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [mul_pow, hsq, ← pow_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right s_pow_20_pos (inv_nonneg.2 (Real.sqrt_nonneg _))
  have hB : 0 ≤ S ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg hT.le _)) (Real.sqrt_nonneg _)
  have h2 : dist (w.build_mf_from_j_x N J (combine_zmod_values ch X₁ E X') ⊞₂ ρ • w.build_mf_from_x1_e ch X₁ E)
      ((span_of_finset_pairwise Finset.univ fun k : σ × Fin N =>
        if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂ ρ • w.build_mf_from_x1_e ch X₁ E) ≤
      S ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
    refine (pow_le_pow_iff_left₀ dist_nonneg hB two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt quadratic_form_real_part_nonnegativity]
    calc _ ≤ ((Fintype.card σ * N : ℕ) : ℝ) * (100 / Real.sqrt sc.T) := H_product_rule
      _ ≤ ((Fintype.card σ * N : ℕ) : ℝ) * (S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left key quadratic_form_real_part_nonnegativity
      _ = _ := mul_comm _ _
  have h1 : dist (y.Y (fun o k => combine_zmod_values ch X₁ E X' k o) ⊞₂ ρ • w.build_mf_from_x1_e ch X₁ E)
      (w.build_mf_from_j_x N J (combine_zmod_values ch X₁ E X') ⊞₂ ρ • w.build_mf_from_x1_e ch X₁ E) ≤
      ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) :=
    (entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds.add_left_lipschitz _ _ _).trans h_directed
  calc dist (preserves_truncation Z (crt_frame_approximation.pre N ch q q' ceiling_of_N y ρ C Z))
        ((approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toapproximation_data_field_sieve_construction)
          (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toapproximation_data_field_sieve_construction)).Y Z)
      = dist (preserves_truncation Z (crt_frame_approximation.pre N ch q q' ceiling_of_N y ρ C Z))
        (preserves_truncation Z ((approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toapproximation_data_field_sieve_construction)
          (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toapproximation_data_field_sieve_construction)).Y Z ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C)) := by
        rw [hcan]
    _ ≤ dist (crt_frame_approximation.pre N ch q q' ceiling_of_N y ρ C Z)
        ((approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toapproximation_data_field_sieve_construction)
          (approximation_data_field_sieve_construction.iInf_mem_x fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toapproximation_data_field_sieve_construction)).Y Z ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C) :=
        entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds.conditional_expectation_is_contraction Z _ _
    _ ≤ dist (y.Y (fun o k => combine_zmod_values ch X₁ E X' k o) ⊞₂ ρ • w.build_mf_from_x1_e ch X₁ E)
          (w.build_mf_from_j_x N J (combine_zmod_values ch X₁ E X') ⊞₂ ρ • w.build_mf_from_x1_e ch X₁ E) +
        dist (w.build_mf_from_j_x N J (combine_zmod_values ch X₁ E X') ⊞₂ ρ • w.build_mf_from_x1_e ch X₁ E)
          ((span_of_finset_pairwise Finset.univ fun k : σ × Fin N =>
            if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂ ρ • w.build_mf_from_x1_e ch X₁ E) := by
        rw [hpre, h_kernel_bound_2, fiber_product_construction]
        exact dist_triangle _ _ _
    _ ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) +
        S ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := add_le_add h1 h2
    _ = (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by ring

end spectral_character_approximation.crt_frame_approximation
