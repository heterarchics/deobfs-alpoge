module

public import Proofs.box_lift_integral_sums
public import Proofs.cell_distance_bound
public import Proofs.sieve_weighted_measure
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.multidim_sieve_data
public import Proofs.sieve_equidistribution_bounds
public import Proofs.character_sum_bound
public import Proofs.weighted_integral_cone
public import Proofs.independence_factorization

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem equidistribution_error_bound_sieve_equidistribution_uniqueness (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ Z : product_finite_type → Box N, uniform_random_variable Z →
        |norm_from_origin ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z) ^ 2 - sum_st_diagonal sc.n st| ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨tuple_x, hb⟩ := main_inequality_k_points hS (c₁ + 2)
  refine ⟨max tuple_x (c₁ + 4), ?_⟩
  intro c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu Z one_point_weighted_sum_probabilistic_independence_bounds
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have he0 : 0 < sc.e := sc.chain_edge_lengths_positive
  set t : ℝ := (sc.T ^ c₁)⁻¹ with ht
  have height_of_finite_family_nonneg : 0 < t := by positivity
  have hee : sc.e * sc.T ^ 4 ≤ t := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    have h2 : sc.T ^ (c₁ + 4) ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) (by omega)
    have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ (c₁ + 4))⁻¹ := inv_anti₀ (by positivity) h2
    have h5 : (sc.T ^ (c₁ + 4))⁻¹ * sc.T ^ 4 = t := by rw [ht, pow_add]; field_simp
    calc sc.e * sc.T ^ 4 ≤ (sc.T ^ (c₁ + 4))⁻¹ * sc.T ^ 4 :=
          mul_le_mul_of_nonneg_right (h1.trans h3) (by positivity)
      _ = t := h5
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have finrank_eq_card_x : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨B', hB', h_omega_bound_2⟩ := exists_independent_rename (Box Q) one_point_weighted_sum_probabilistic_independence_bounds.1
  have hP : uniform_random_variable (shifted_pair B' Z) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hB', one_point_weighted_sum_probabilistic_independence_bounds, h_omega_bound_2⟩
  have hd := hb c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z hP
  set h := (lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (B' o) (Z o)) with hh
  set cc := (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z with hcc
  set F := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B' with hF
  have hV : uniform_random_variable (fun o => zmod_shift_add (B' o) (Z o)) :=
    matrix_word_data.composition_preserves_property_predicate_height_bounds box_pair_to_product_map (shifted_pair B' Z) hP
  have apply_extension := character_sum_box_bound.multi_dim_char_sum_bound e J u _ hV
  have hcF : inner_product_form cc F = 0 := (indep_conditional_expectation_orthogonality h_omega_bound_2.symm ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).fix Z one_point_weighted_sum_probabilistic_independence_bounds)).2
  have norm_inv_two_complex_le_one : norm_from_origin (cc ⊞₂ F) ^ 2 = norm_from_origin cc ^ 2 + norm_from_origin F ^ 2 := by rw [norm_sq_expansion, hcF]; ring
  have h_infimum : norm_from_origin (h ⊞₂ F) ^ 2 = norm_from_origin h ^ 2 + norm_from_origin F ^ 2 + 2 * inner_product_form h F := norm_sq_expansion h F
  have h_index_lt_chain : inner_product_form F (cc ⊞₂ F) = norm_from_origin F ^ 2 := by
    have h1 := dist_sq_expansion_normed_cone_structure F (cc ⊞₂ F)
    have h2 : dist F (cc ⊞₂ F) = norm_from_origin cc := by rw [op_commutativity]; exact dist_op_right F cc
    rw [h2, norm_inv_two_complex_le_one] at h1; linarith
  have ip_form_orthocomp : inner_product_form F (h ⊞₂ F) = norm_from_origin F ^ 2 + inner_product_form h F := by
    have h1 := dist_sq_expansion_normed_cone_structure F (h ⊞₂ F)
    have h2 : dist F (h ⊞₂ F) = norm_from_origin h := by rw [op_commutativity]; exact dist_op_right F h
    rw [h2, h_infimum] at h1; linarith
  have zmod_two_2 : norm_from_origin F ^ 2 ≤ sc.T ^ 2 := by
    rw [hF, norm_sq_W_eq_H hB'.1, uniform_random_variable.H hB', Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_q_bound_4 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T * (sc.T / 100) := by gcongr
      _ ≤ sc.T ^ 2 := by nlinarith
  have rational_in_zmultiples_implies_zero : 0 ≤ norm_from_origin F := norm_nonneg_normed_cone_structure_3 F
  have h_exists_21 : norm_from_origin F ≤ sc.T := by nlinarith
  have gram_det_result : ∀ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (st α) (st α) ≤ 5 * sc.T := by
    intro α
    obtain ⟨E, hE, -⟩ := exists_independent_rename (ZMod (Q α)) one_point_weighted_sum_probabilistic_independence_bounds.1
    have h1 := (J α).squared_norm_approx_error_bound w hE
    have h2 := (J α).ball_bounds w hE
    have h3 : norm_from_origin ((J α).Y E) ^ 2 ≤ 4 * sc.T := by
      have h5 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) h2 2
      rw [mul_pow, Real.sq_sqrt valuation_subring_integral.le] at h5
      linarith
    have h4 : 100 * sc.e * sc.T ≤ sc.T := by
      have : sc.e * sc.T ^ 4 ≤ 1 := hee.trans (by rw [ht]; exact inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx))
      have cumulative_implication : 100 ≤ sc.T ^ 4 := le_trans hT (le_self_pow₀ analytic_approx (by norm_num))
      have lam_ge_hundred : 100 * sc.e ≤ 1 := by nlinarith
      nlinarith
    have := (abs_le.1 h1).1
    linarith
  have hS : sum_st_diagonal sc.n st ≤ 5 * sc.T ^ 2 := by
    unfold sum_st_diagonal
    calc ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (st α) (st α) ≤ ∑ _α : σ, 5 * sc.T := Finset.sum_le_sum fun α _ => gram_det_result α
      _ = Fintype.card σ * (5 * sc.T) := by simp
      _ ≤ sc.T * (5 * sc.T) := by gcongr
      _ = 5 * sc.T ^ 2 := by ring
  have fourier_parity : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) ≤ t / 100 := by
    have h1 : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) ≤ sc.T * (100 * sc.e * sc.T) := by gcongr
    have h2 : sc.T * (100 * sc.e * sc.T) * sc.T ^ 2 ≤ 100 * t := by
      have : sc.T * (100 * sc.e * sc.T) * sc.T ^ 2 = 100 * (sc.e * sc.T ^ 4) := by ring
      rw [this]; linarith
    have h3 : 100 * 100 ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul hT hT (by norm_num) (by linarith)
    have h0 : 0 ≤ sc.T * (100 * sc.e * sc.T) := by positivity
    have h4 := mul_le_mul_of_nonneg_left h3 h0
    linarith
  set o : ℝ := (sc.T ^ (c₁ + 2))⁻¹ with ho
  have h_bound_127 : o * sc.T ^ 2 = t := by
    rw [ho, ht, pow_add]; field_simp
  have h_o_nonneg : 0 ≤ o := by positivity
  have hip : |inner_product_form h F| ≤ norm_from_origin F * o := by
    have h1 := cross_inner_product_approx F (h ⊞₂ F) (cc ⊞₂ F)
    rw [ip_form_orthocomp, h_index_lt_chain] at h1
    have h2 : norm_from_origin F * dist (h ⊞₂ F) (cc ⊞₂ F) ≤ norm_from_origin F * o := mul_le_mul_of_nonneg_left hd rational_in_zmultiples_implies_zero
    simp only [add_sub_cancel_left] at h1
    exact h1.trans h2
  have hab : |norm_from_origin (h ⊞₂ F) - norm_from_origin (cc ⊞₂ F)| ≤ o :=
    (abs_dist_sub_le (h ⊞₂ F) (cc ⊞₂ F) 0).trans hd
  have hy := abs_le.1 apply_extension
  have abs_le_bound := abs_le.1 hip
  have corollary_Q : 0 ≤ norm_from_origin (h ⊞₂ F) := norm_nonneg_normed_cone_structure_3 _
  have ha0 : 0 ≤ norm_from_origin (cc ⊞₂ F) := norm_nonneg_normed_cone_structure_3 _
  have h_eq_image : o ≤ 1 := by rw [ho]; exact inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
  have h_growth_bound_13 : norm_from_origin (h ⊞₂ F) ≤ 3 * sc.T := by
    have height_eq_one_when_in_ring : t ≤ 1 := by rw [ht]; exact inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
    have hpo : norm_from_origin F * o ≤ sc.T := by
      have := mul_le_mul h_exists_21 h_eq_image h_o_nonneg (by linarith)
      linarith
    have h_indep_family_2 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ analytic_approx (by norm_num)
    have : norm_from_origin (h ⊞₂ F) ^ 2 ≤ (3 * sc.T) ^ 2 := by
      rw [h_infimum]
      have : (3 * sc.T) ^ 2 = 9 * sc.T ^ 2 := by ring
      rw [this]
      linarith [hy.2, abs_le_bound.2]
    exact (sq_le_sq₀ corollary_Q (by positivity)).1 this
  have second_component := abs_le.1 hab
  have hsq : |norm_from_origin (cc ⊞₂ F) ^ 2 - norm_from_origin (h ⊞₂ F) ^ 2| ≤ o * (7 * sc.T) := by
    rw [show norm_from_origin (cc ⊞₂ F) ^ 2 - norm_from_origin (h ⊞₂ F) ^ 2 =
      (norm_from_origin (cc ⊞₂ F) - norm_from_origin (h ⊞₂ F)) * (norm_from_origin (cc ⊞₂ F) + norm_from_origin (h ⊞₂ F)) by ring, abs_mul]
    have h1 : |norm_from_origin (cc ⊞₂ F) - norm_from_origin (h ⊞₂ F)| ≤ o := by rw [abs_sub_comm]; exact hab
    have h2 : |norm_from_origin (cc ⊞₂ F) + norm_from_origin (h ⊞₂ F)| ≤ 7 * sc.T := by
      rw [abs_of_nonneg (by positivity)]; linarith [second_component.2, h_growth_bound_13, h_eq_image]
    exact mul_le_mul h1 h2 (abs_nonneg _) h_o_nonneg
  have h_abs_le_8 := abs_le.1 hsq
  have v_le_bound_expr : norm_from_origin cc ^ 2 - sum_st_diagonal sc.n st =
      (norm_from_origin (cc ⊞₂ F) ^ 2 - norm_from_origin (h ⊞₂ F) ^ 2) + 2 * inner_product_form h F + (norm_from_origin h ^ 2 - sum_st_diagonal sc.n st) := by
    rw [norm_inv_two_complex_le_one, h_infimum]; ring
  have h_le_inv_t : o * (9 * sc.T) ≤ t * 9 / 100 := by
    have h1 : o * sc.T * 100 ≤ o * sc.T * sc.T := mul_le_mul_of_nonneg_left hT (by positivity)
    have h2 : o * sc.T * sc.T = t := by rw [← h_bound_127]; ring
    have h3 : o * (9 * sc.T) = 9 * (o * sc.T) := by ring
    linarith
  have hpo : norm_from_origin F * o ≤ sc.T * o := mul_le_mul_of_nonneg_right h_exists_21 h_o_nonneg
  rw [abs_le, v_le_bound_expr]
  constructor <;> linarith [h_abs_le_8.1, h_abs_le_8.2, abs_le_bound.1, abs_le_bound.2, hy.1, hy.2]

end spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness
