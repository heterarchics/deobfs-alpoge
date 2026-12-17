module

public import Proofs.bounded_points_existence
public import Proofs.energy_estimate_sieve
public import Proofs.admissible_parameters
public import Proofs.box_lift_integral_sums
public import Proofs.structured_bound_free_lattice
public import Proofs.distance_bound_embedding
public import Proofs.box_projection_bounds
public import Proofs.digit_exponentiation_modulus
public import Proofs.embedding_height_approximation
public import Proofs.admissible_function_sieve
public import Proofs.energy_bound_decay
public import Proofs.monotone_approximability_radius
public import Proofs.truncation_vanishing
public import Proofs.independence_norm_bounds
public import Proofs.step_projection_volume
public import Proofs.step_function_lipschitz
public import Proofs.projection_orth_decomp
public import Proofs.admissible_density_projection
public import Proofs.independent_rename_partition
public import Proofs.independent_family_props
public import Proofs.kernel_equivariance_local
public import Proofs.energy_decomposition_bound_2
public import Proofs.normed_cone_structure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.sqrt_norm_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.canonical_submodule_pair

theorem le_sqrt_sq (x : ℝ) : x ≤ Real.sqrt x ^ 2 := by
  rcases le_or_gt 0 x with h | h
  · rw [Real.sq_sqrt h]
  · rw [Real.sqrt_eq_zero'.mpr h.le]
    nlinarith

theorem le_sqrt_add_r {x z r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (h : x ^ 2 ≤ z + r ^ 2) :
    x ≤ Real.sqrt z + r := by
  have h0 := Real.sqrt_nonneg z
  have h1 := le_sqrt_sq z
  rw [← Real.sqrt_sq hx, ← Real.sqrt_sq (add_nonneg h0 hr)]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg h0 hr])

theorem sqrt_le_add_r {x y r : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ r) (h : x ≤ y ^ 2 + r ^ 2) :
    Real.sqrt x ≤ y + r := by
  rw [← Real.sqrt_sq (add_nonneg hy hr)]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hy hr])

theorem norm_le_norm_add_dist {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (x y : w.A.M.F) : norm_from_origin x ≤ norm_from_origin y + dist x y := by
  show dist x 0 ≤ dist y 0 + dist x y
  linarith [dist_triangle x y 0, dist_comm x y]

theorem upper_monotone {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {y : approximation_data_field_sieve_construction w Γ} {R o o' : ℝ} (h : approximable_by_ball y R o)
    (ho : o ≤ o') : approximable_by_ball y R o' := fun X hX => by
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu, hd.trans ho⟩

theorem squared_norm_minus_sum_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ]
    {hensel_lift_main : σ → ℕ} [∀ α, NeZero (hensel_lift_main α)] {p' : σ → ℕ → ℝ → ℝ≥0} {ζ : ∀ α, structure_with_cell_distance_bound w sc (hensel_lift_main α) (p' α)}
    (hζ : ∀ α, approximation_structure_zmod_equidistribution_main (ζ α)) {E : product_finite_type → ∀ α, ZMod (hensel_lift_main α)} (hE : uniform_random_variable E) :
    |norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y E) ^ 2 - ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p' α) (p' α)| ≤
      Fintype.card σ * (1 / sc.T) := by
  have hDs := (indep_pi_iff (E := fun α o => E o α)).1 hE
  have mZ : ∀ α, (ζ α).Y (fun o => E o α) ∈ zero_valued_set w.A (fun o => E o α) :=
    fun α => ⟨(ζ α).toapproximation_data_field_sieve_construction.fix _ (hDs.1 α), (ζ α).toapproximation_data_field_sieve_construction.mean _ (hDs.1 α)⟩
  have hZ2 : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y E) ^ 2 = ∑ α, norm_from_origin ((ζ α).Y fun o => E o α) ^ 2 := by
    rw [← norm_sq_eq_sq_norm]
    simp only [← norm_sq_eq_sq_norm]
    exact independence_norm_misc.prod_sum_2 hDs.2 mZ mZ
  rw [hZ2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun α _ => (hζ α).sq_norm_eq_integral_sq _ (hDs.1 α)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem eval_bound_by_two_times_degree_sqrt_norm_bounds {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : root_continuity_and_factorization Pl h_pl_type σ) {a : ℕ} (ha : a ≤ 2) (q : σ → ℕ) (α : σ) : e.rescale_modulus a q α ≤ 2 * q α := by
  unfold root_continuity_and_factorization.rescale_modulus
  split
  · split_ifs
    · exact Nat.mul_le_mul_right _ ha
    · exact (Nat.div_le_self _ _).trans (by omega)
  · omega

theorem card_pl_le_half_card_sigma {σ Pl h_pl_type : Type} [Fintype σ] [Fintype Pl] (e : root_continuity_and_factorization Pl h_pl_type σ) :
    2 * (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
  have h := Fintype.card_le_of_injective (fun p : Pl × Fin 2 => e (Sum.inl p))
    (fun p p' h => Sum.inl_injective (e.injective h))
  rw [Fintype.card_prod, Fintype.card_fin] at h
  have h' : 2 * Fintype.card Pl ≤ Fintype.card σ := by omega
  exact_mod_cast h'

theorem o_one_lower_bound_sqrt_norm_bounds {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) : 100 * sc.T ^ (-(1 / 2 : ℝ)) ≤ o₁ sc := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have cast_expansion_eq : (10 : ℝ) ^ 8 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have lam_ge_hundred : (100 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
    have h' : ((10 : ℝ) ^ 8) ^ (1 / 4 : ℝ) = 100 := by
      rw [show ((10 : ℝ) ^ 8) = (100 : ℝ) ^ ((4 : ℕ) : ℝ) by rw [Real.rpow_natCast]; norm_num,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h']
    exact Real.rpow_le_rpow (by positivity) cast_expansion_eq (by norm_num)
  have hsplit : sc.T ^ (-(1 / 4 : ℝ)) = sc.T ^ (1 / 4 : ℝ) * sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add valuation_subring_integral]
    norm_num
  have exp_nilpotent_intertiner : sc.T ^ (-(1 / 4 : ℝ)) ≤ o₁ sc := by
    unfold o₁ zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hpos : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := by positivity
  nlinarith

theorem varpi_le_two_sqrt_varpi {J ϖ : ℝ} (left_kernel_of_one_minus_eps : 4 ≤ J) (hϖ : ϖ ^ 2 = 10 * Real.log J / J) (h_varpi_ne_zero : 0 ≤ ϖ) :
    ϖ ≤ 2 * Real.sqrt ϖ := by
  have hl := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < J)
  have h1 : ϖ ^ 2 ≤ 10 := by
    rw [hϖ, div_le_iff₀ (by linarith)]
    nlinarith
  have h4 : ϖ ≤ 4 := by nlinarith
  have hs := Real.sq_sqrt h_varpi_ne_zero
  have hs0 := Real.sqrt_nonneg ϖ
  have pfaffian_as_determinant_of_submatrix : Real.sqrt ϖ ≤ 2 := by nlinarith
  nlinarith

theorem sqrt_le_self_sqrt_norm_bounds {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  have h1 : 1 ≤ Real.sqrt x := by rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hx
  calc Real.sqrt x = Real.sqrt x * 1 := (mul_one _).symm
    _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = x := Real.mul_self_sqrt (by linarith)

theorem norm_bound_via_sqrt_expression {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {σ Pl h_pl_type : Type} [Fintype σ]
    [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {e : root_continuity_and_factorization Pl h_pl_type σ} {f : σ → ℤ → ℕ} {A : ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    {D R o ε radius_val : ℝ} (hH : hypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (ht : sc.T ≤ (t : ℝ))
    (h_m_ge_one : (1 : ℝ) ≤ Fintype.card σ) (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hδr : radius_val ≤ (sc.T)⁻¹)
    (s : approximation_data_admissible_function_sieve w sc h η (step_indicator_matrix A f) q D R o ε) (X₀ : product_finite_type → Box q) (h_x_nonneg : uniform_random_variable X₀) (shifted_argument : Fin k → w.A.M.F)
    (h_extra_34 : ∀ v, dist (shifted_argument v) (t • (e.x_implies_M (ν v) s.y).Y X₀) ≤ t * (o + 3 * radius_val) + 4) (v : Fin k) :
    norm_from_origin (shifted_argument v) ≤ t * (Real.sqrt (global_zeta_properties.sum_st_diagonal sc.n (approx_bound_fn h η (step_indicator_matrix A f))) +
      (ε + 2 * ϖ + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ)) := by
  have hT : zmod_equidistribution_main.sieve_condition sc := hH.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by linarith
  have b_mem_m : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt h_m_ge_one
  have sqrt_sq_card : Real.sqrt (Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt (by positivity)
  set s2 : ℝ := sc.T ^ (-(1 / 2 : ℝ)) with pfaffian_as_determinant_of_submatrix
  have h_s2_nonneg : 0 ≤ s2 := by positivity
  have h_s2_sq_eq : s2 ^ 2 = sc.T⁻¹ := by
    rw [pfaffian_as_determinant_of_submatrix, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num [Real.rpow_neg_one]
  have lam_ge_hundred : 100 * s2 ≤ o₁ sc := o_one_lower_bound_sqrt_norm_bounds hT
  have h_o_nonneg_3 : 0 ≤ o₁ sc := by unfold o₁ zmod_equidistribution_main.sieve_decay_power; positivity
  have habs : 300 * sc.T⁻¹ ≤ o₁ sc := o_one_lower_bound_admissible_function_sieve hT le_rfl
  have h_smooth_scale_invariant : (t : ℝ)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ valuation_subring_integral ht
  have h_norm_sq_nonneg : (t : ℝ) * (t : ℝ)⁻¹ = 1 := mul_inv_cancel₀ height_of_finite_family_nonneg.ne'
  have h_sqrt_card_le_2 : Real.sqrt (Fintype.card Pl : ℝ) ≤ Real.sqrt (Fintype.card σ : ℝ) :=
    Real.sqrt_le_sqrt (by linarith [card_pl_le_half_card_sigma e, (Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _)])
  have h_sqrt_pos : global_zeta_properties.sum_st_diagonal sc.n (approx_bound_fn h η (step_indicator_matrix A f)) =
      ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n ((step_indicator_matrix A f α).iterative_join h η) ((step_indicator_matrix A f α).iterative_join h η) := rfl
  have h_norm_bound_19 : ∀ X : product_finite_type → Box q, uniform_random_variable X → norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction).Y X) ≤
      Real.sqrt (global_zeta_properties.sum_st_diagonal sc.n (approx_bound_fn h η (step_indicator_matrix A f))) + Real.sqrt (Fintype.card σ : ℝ) * s2 := by
    intro X hX
    have h1 := (abs_le.1 (sqrt_norm_bounds.squared_norm_minus_sum_bound s.good hX)).2
    apply sqrt_norm_bounds.le_sqrt_add_r (norm_nonneg_normed_cone_structure_3 _) (by positivity)
    rw [mul_pow, sqrt_sq_card, h_s2_sq_eq, h_sqrt_pos]
    have : (Fintype.card σ : ℝ) * (1 / sc.T) = Fintype.card σ * sc.T⁻¹ := by ring
    linarith
  have hX' : uniform_random_variable fun o => e.rel_update (ν v) (X₀ o) := composition_preserves_property_predicate_height_bounds (e.box_translation_preserves_uniform_fiber_cardinality (ν v)) X₀ h_x_nonneg
  have h_kernel_bound_2 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.box_sign_indicator (ν v) (X₀ o)) ≤
      Real.sqrt (Fintype.card Pl : ℝ) * ϖ := by
    have h_local_analytic_frac : Loc (fun o => e.box_sign_indicator (ν v) (X₀ o)) := h_x_nonneg.1.comp (e.box_sign_indicator (ν v))
    have hsq := norm_sq_W_eq_H (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_local_analytic_frac
    have cons_le_sum_pairs : (0 : ℤ) ≤ ν v := by have := (hH.nodes v).1; omega
    have h_apply_3 := e.entropy_bound_box_lifting_fundamentals_2 cons_le_sum_pairs (hH.nodes v).2 hH.U36_one_plus_U_bound X₀ h_x_nonneg hH.distance_p1X_2L
    rw [← hH.quadratic_form_eq] at h_apply_3
    have h0 := norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.box_sign_indicator (ν v) (X₀ o))
    rw [← Real.sqrt_sq h0, ← Real.sqrt_sq hH.weight_nonneg_x, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [hsq]
    exact h_apply_3
  have hL : norm_from_origin ((e.x_implies_M (ν v) s.y).Y X₀) ≤
      norm_from_origin (s.y.Y fun o => e.rel_update (ν v) (X₀ o)) + Real.sqrt (Fintype.card Pl : ℝ) * ϖ := by
    change norm_from_origin (s.y.Y (fun o => e.rel_update (ν v) (X₀ o)) ⊞₂
      (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => e.box_sign_indicator (ν v) (X₀ o)) ≤ _
    refine (iterated_step.norm_subadditive_norm_group_action_properties _ _).trans ?_
    rw [norm_smul_nnreal]
    simp only [NNReal.coe_one, one_mul]
    linarith
  have hN := sqrt_norm_bounds.norm_le_norm_add_dist (s.y.Y fun o => e.rel_update (ν v) (X₀ o))
    ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction).Y fun o => e.rel_update (ν v) (X₀ o))
  have box_extension_bound := s.Z_satisfies_relation _ hX'
  have hpi := h_norm_bound_19 _ hX'
  have hz := sqrt_norm_bounds.norm_le_norm_add_dist (shifted_argument v) (t • (e.x_implies_M (ν v) s.y).Y X₀)
  rw [norm_smul_nnreal] at hz
  have dist_index_map_bound := h_extra_34 v
  have inner_product_nonneg := norm_nonneg_normed_cone_structure_3 ((e.x_implies_M (ν v) s.y).Y X₀)
  have hbound : norm_from_origin ((e.x_implies_M (ν v) s.y).Y X₀) ≤
      Real.sqrt (global_zeta_properties.sum_st_diagonal sc.n (approx_bound_fn h η (step_indicator_matrix A f))) + Real.sqrt (Fintype.card σ : ℝ) * s2 +
        ε * Real.sqrt (Fintype.card σ : ℝ) + Real.sqrt (Fintype.card σ : ℝ) * ϖ := by
    have := mul_le_mul_of_nonneg_right h_sqrt_card_le_2 hH.weight_nonneg_x
    linarith
  have v_le_bound_expr : Real.sqrt (Fintype.card σ : ℝ) * s2 + o + 3 * radius_val + 4 * (t : ℝ)⁻¹ ≤
      o₁ sc * Real.sqrt (Fintype.card σ : ℝ) := by
    have e1 : Real.sqrt (Fintype.card σ : ℝ) * s2 ≤ Real.sqrt (Fintype.card σ : ℝ) * (o₁ sc / 100) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    have e2 : o₁ sc ≤ o₁ sc * Real.sqrt (Fintype.card σ : ℝ) := le_mul_of_one_le_right h_o_nonneg_3 b_mem_m
    have eval_rename_sum_inr_eq_aeval_map : o ≤ s2 := ho
    linarith
  have h_map_ne_zero_3 : 0 ≤ ϖ * Real.sqrt (Fintype.card σ : ℝ) := mul_nonneg hH.weight_nonneg_x (Real.sqrt_nonneg _)
  have height_eq_one_when_in_ring := mul_le_mul_of_nonneg_left hbound height_of_finite_family_nonneg.le
  have height_of_pair_u_one := mul_le_mul_of_nonneg_left v_le_bound_expr height_of_finite_family_nonneg.le
  have max_coefficient_norm : (t : ℝ) * (ϖ * Real.sqrt (Fintype.card σ : ℝ)) ≥ 0 := mul_nonneg height_of_finite_family_nonneg.le h_map_ne_zero_3
  have h4 : (t : ℝ) * (4 * (t : ℝ)⁻¹) = 4 := by rw [mul_left_comm, h_norm_sq_nonneg, mul_one]
  linarith only [hz, dist_index_map_bound, height_eq_one_when_in_ring, height_of_pair_u_one, max_coefficient_norm, h4]


end spectral_character_approximation.canonical_submodule_pair.sqrt_norm_bounds
