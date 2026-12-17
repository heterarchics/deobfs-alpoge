module

public import Proofs.zeta_approximation_sieve
public import Proofs.box_lift_integral_sums
public import Proofs.multidim_sieve_data
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.multidimensional_sieve_approximation
public import Proofs.digit_exponentiation_modulus

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.main_estimate_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

theorem main_estimate_bound_2 (hS : uniform_nonempty_property) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_pl_type] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      global_zeta_properties.sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (ζ : ∀ α, structure_with_cell_distance_bound w sc (N α) (st α)), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
    ∀ {v : ℤ} {Hn J₀ ϖ : ℝ}, 0 ≤ v → (v : ℝ) ≤ Hn → Hn ≤ H → 4 ≤ J₀ →
      (∀ π, Hn * J₀ * N (e.lo π) ≤ N (e.up π)) → ϖ ^ 2 = 10 * Real.log J₀ / J₀ → 0 ≤ ϖ →
      corner_distance_structure (e.x_implies_M v (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)) (global_zeta_properties.step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) v N)
        (9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T) := by
  obtain ⟨c₀, hc₀⟩ := global_zeta_properties.approximation_error_bound_multidimensional_sieve hS
  refine ⟨c₀, ?_⟩
  intro c hc w sc g hR hG σ Pl h_pl_type _ _ _ _ _ e st m l L q₀ N Q _ _ H h_set_eq_singleton J ζ _ v Hn J₀ ϖ boolean_component_weight h_bounded_growth term_odirzr hJ₀ sieve_nonzero_cond hϖ h_varpi_ne_zero
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have habs : ((|v| : ℤ) : ℝ) = (v : ℝ) := by rw [abs_of_nonneg boolean_component_weight]
  have h_discrepancy_bound := hc₀ c hc w sc g hR hG e st m l L q₀ N Q H h_set_eq_singleton J v
    (by simp only [Int.cast_abs] at habs ⊢; rw [habs]; linarith) ζ J₀ (by linarith) (by
      intro π
      have h1 := sieve_nonzero_cond π
      have hN : (0 : ℝ) ≤ (N (e.lo π) : ℝ) := Nat.cast_nonneg _
      simp only [Int.cast_abs] at habs ⊢
      rw [habs, mul_one]
      have : (v : ℝ) * J₀ * N (e.lo π) ≤ Hn * J₀ * N (e.lo π) := by
        apply mul_le_mul_of_nonneg_right _ hN
        exact mul_le_mul_of_nonneg_right h_bounded_growth (by linarith)
      linarith)
  have h_aux_2 : √(10 * Real.log J₀ / J₀) = ϖ := by
    rw [← hϖ, Real.sqrt_sq h_varpi_ne_zero]
  rw [h_aux_2] at h_discrepancy_bound
  have hcard : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    rw [← h]
    push_cast
    linarith [(Nat.cast_nonneg (Fintype.card h_pl_type) : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _)]
  intro X hX
  have hw := h_discrepancy_bound X hX
  have h_unit_modulation : entropy_decomposition_determinant.probabilistic_independence_bounds.H (fun o => e.box_sign_indicator v (X o)) ≤ Fintype.card Pl * (10 * Real.log J₀ / J₀) :=
    root_continuity_and_factorization.entropy_bound_box_lifting_fundamentals_2 e boolean_component_weight h_bounded_growth (by linarith) X hX sieve_nonzero_cond
  have hloc : Loc (fun o => e.box_sign_indicator v (X o)) := hX.1.comp fun x => e.box_sign_indicator v x
  have h_red : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.box_sign_indicator v (X o)) ^ 2 ≤ (ϖ * √(Fintype.card σ)) ^ 2 := by
    rw [norm_sq_W_eq_H hloc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hϖ, mul_comm]
    exact h_unit_modulation.trans (mul_le_mul_of_nonneg_right hcard (by rw [← hϖ]; positivity))
  have h_norm_sq_eq_bilinear : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.box_sign_indicator v (X o)) ≤ ϖ * √(Fintype.card σ) :=
    (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) (by positivity) two_ne_zero).1 h_red
  have almost_every : dist ((e.x_implies_M v (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)).Y X)
      ((global_zeta_properties.lift_zmod_to_box e (fun α => (ζ α).toapproximation_data_field_sieve_construction) v).Y X) ≤ ϖ * √(Fintype.card σ) := by
    change dist ((global_zeta_properties.lift_zmod_to_box e (fun α => (ζ α).toapproximation_data_field_sieve_construction) v).Y X ⊞₂
      (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.box_sign_indicator v (X o)) _ ≤ _
    rw [dist_comm, entropy_decomposition_determinant.normed_smul_metric_space.dist_op_right, entropy_decomposition_determinant.normed_smul_metric_space.norm_smul_nnreal, NNReal.coe_one, one_mul]
    exact h_norm_sq_eq_bilinear
  have hs : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have t_inv_span_singleton : 10 / sc.T ≤ 20 / sc.T := by
    apply div_le_div_of_nonneg_right (by norm_num) (by linarith)
  calc dist ((e.x_implies_M v (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)).Y X)
        ((global_zeta_properties.step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) v N).Y X)
      ≤ dist ((e.x_implies_M v (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)).Y X)
          ((global_zeta_properties.lift_zmod_to_box e (fun α => (ζ α).toapproximation_data_field_sieve_construction) v).Y X) +
        dist ((global_zeta_properties.lift_zmod_to_box e (fun α => (ζ α).toapproximation_data_field_sieve_construction) v).Y X)
          ((global_zeta_properties.step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) v N).Y X) := dist_triangle _ _ _
    _ ≤ ϖ * √(Fintype.card σ) + √(Fintype.card σ) * (5 * ϖ + 10 / sc.T) := by
        rw [dist_comm ((global_zeta_properties.lift_zmod_to_box e _ v).Y X)]
        exact add_le_add almost_every hw
    _ ≤ 9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T := by
        have h1 : √(Fintype.card σ : ℝ) * (10 / sc.T) ≤ √(Fintype.card σ : ℝ) * (20 / sc.T) :=
          mul_le_mul_of_nonneg_left t_inv_span_singleton hs
        have h2 : 0 ≤ ϖ * √(Fintype.card σ : ℝ) := mul_nonneg h_varpi_ne_zero hs
        have e1 : 20 * Real.sqrt (Fintype.card σ) / sc.T = √(Fintype.card σ : ℝ) * (20 / sc.T) := by ring
        rw [e1]
        nlinarith

end spectral_character_approximation.canonical_submodule_pair.main_estimate_bound
