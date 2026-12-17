module

public import Proofs.pushforward_divergence_bound
public import Proofs.inner_product_shift_bound
public import Proofs.good_regime_eventual_bounds
public import Proofs.conditional_expectation
public import Proofs.kernel_equivariance_local

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting.pushforward_distance_error_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space katet_metric_space

variable (A : matroid_structure_entropy_decomposition_determinant_3) {type_2 term_ptvhrw index_type h_integral_valuation_lift w_type_var type_fintype_x type_var ty_2 : Type} [Fintype type_2] [Fintype term_ptvhrw] [Fintype index_type] [Fintype h_integral_valuation_lift]

set_option maxHeartbeats 800000 in
theorem distance_triangle_inequality_pushforward_distance_error_bounds {r : product_finite_type → type_2} {B'' : product_finite_type → term_ptvhrw} {X' : product_finite_type → index_type} {c : product_finite_type → h_integral_valuation_lift} {B' : product_finite_type → w_type_var}
    {X : product_finite_type → type_fintype_x} {V : product_finite_type → type_var} {W : product_finite_type → ty_2}
    (hU : uniform_random_variable (fun o => (r o, B'' o, X' o, c o)))
    (measurable_shifted_pair_2 : measurable_wrt B' (shifted_pair r (shifted_pair B'' c))) (h_ih_result : measurable_wrt (shifted_pair r (shifted_pair B'' c)) (shifted_pair B' c))
    (h_surj_8 : Indep B' (shifted_pair X' c)) (h_last_mul_zero : measurable_wrt X (shifted_pair X' c)) (trans_basis_struct : measurable_wrt V (shifted_pair B'' X'))
    (w_continuous_on : Indep W c)
    {f x y z : A.M.F} (rational_in_zmultiples_implies_zero : f.step_mean = 0) (hx0 : x.step_mean = 0) (hy0 : y.step_mean = 0) (norm_nonneg_z : z.step_mean = 0)
    (hff : stabilizer_of_coloring W f) (hxf : stabilizer_of_coloring V x) (hyf : stabilizer_of_coloring X y) (hzf : stabilizer_of_coloring X' z)
    {ε o δ ℓ Λ T : ℝ} (hε : 0 ≤ ε) (ho : 0 ≤ o) (hΛ : 1 ≤ Λ) (h_continuous_on : H c ≤ T) (h_b_le_t : H B' ≤ T)
    (h1 : dist (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') (y ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ≤ ε)
    (h2 : dist (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) ≤ ε)
    (h3 : inner_product_form x (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'') ≤ o)
    (hC : dist (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'') (z ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'') ≤ δ)
    (ideal_restriction_norm_bound : -ℓ ≤ inner_product_form f (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' c))) :
    dist (y ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) (z ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) ≤
      δ + 2 * ε +
        √(2 * (2 * Λ * (o + ε * √(H (shifted_pair r (shifted_pair B'' c)))) + T / (2 * Λ) + ε * (1 + Λ) * √T +
          ε * √(H c))) +
        √(2 * (o + ε * √(H (shifted_pair B'' c))) + 2 * ℓ) := by
  classical
  let eA : type_2 × term_ptvhrw × index_type × h_integral_valuation_lift ≃ h_integral_valuation_lift × ((term_ptvhrw × index_type) × type_2) :=
    { toFun := fun t => (t.2.2.2, ((t.2.1, t.2.2.1), t.1))
      invFun := fun s => (s.2.2, s.2.1.1, s.2.1.2, s.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eB : type_2 × term_ptvhrw × index_type × h_integral_valuation_lift ≃ ((term_ptvhrw × index_type) × h_integral_valuation_lift) × type_2 :=
    { toFun := fun t => (((t.2.1, t.2.2.1), t.2.2.2), t.1)
      invFun := fun s => (s.2, s.1.1.1, s.1.1.2, s.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let mod_qn_lift : type_2 × term_ptvhrw × index_type × h_integral_valuation_lift ≃ (term_ptvhrw × index_type) × (type_2 × h_integral_valuation_lift) :=
    { toFun := fun t => ((t.2.1, t.2.2.1), (t.1, t.2.2.2))
      invFun := fun s => (s.2.1, s.1.1, s.1.2, s.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let scaled_product_param : type_2 × term_ptvhrw × index_type × h_integral_valuation_lift ≃ term_ptvhrw × ((type_2 × index_type) × h_integral_valuation_lift) :=
    { toFun := fun t => (t.2.1, ((t.1, t.2.2.1), t.2.2.2))
      invFun := fun s => (s.2.1.1, s.1, s.2.1.2, s.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_val_bound_6 : uniform_random_variable (shifted_pair c (shifted_pair (shifted_pair B'' X') r)) := indep_equiv_map hU eA
  have h_dep : uniform_random_variable (shifted_pair (shifted_pair (shifted_pair B'' X') c) r) := indep_equiv_map hU eB
  have complement_exists_2 : uniform_random_variable (shifted_pair (shifted_pair B'' X') (shifted_pair r c)) := indep_equiv_map hU mod_qn_lift
  have h_u_le_d : uniform_random_variable (shifted_pair B'' (shifted_pair (shifted_pair r X') c)) := indep_equiv_map hU scaled_product_param
  have analytic_function_properties : Indep c (shifted_pair (shifted_pair B'' X') r) := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_val_bound_6).2.2
  have doubled_fin : Indep (shifted_pair (shifted_pair B'' X') c) r := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_dep).2.2
  have theta_vanishing_on_family_theta_vanishing_modular_invariance_3 : Indep (shifted_pair B'' X') (shifted_pair r c) := (indep_pair_iff_probabilistic_independence_bounds_3.1 complement_exists_2).2.2
  have modular_form_estimates : Indep B'' (shifted_pair (shifted_pair r X') c) := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_u_le_d).2.2
  have h_measurable_shifted_6 : measurable_wrt (shifted_pair B'' c) (shifted_pair (shifted_pair B'' X') c) := by
    intro ω ω' h; simp only [shifted_pair, Prod.mk.injEq] at h ⊢; exact ⟨h.1.1, h.2⟩
  have full_sum_bounds_and_degree_inequality : Indep r (shifted_pair B'' c) := doubled_fin.symm.mono (indep_self _) h_measurable_shifted_6
  have index_type_sum_torus_fourier_theta_series : Indep c (shifted_pair B'' X') := analytic_function_properties.mono (indep_self _) (indep_left _ _)
  have rational_zmult_zero : Indep B'' c := modular_form_estimates.mono (indep_self _) (indep_right _ _)
  have h_measurable_24 : measurable_wrt (shifted_pair r c) (shifted_pair (shifted_pair r X') c) := by
    intro ω ω' h; simp only [shifted_pair, Prod.mk.injEq] at h ⊢; exact ⟨h.1.1, h.2⟩
  have h_theta_vanishing : Indep B'' (shifted_pair r c) := modular_form_estimates.mono (indep_self _) h_measurable_24
  have independence_or_degeneracy_alias : Indep (shifted_pair X' c) B' := h_surj_8.symm
  have doubled_fin_pair : Indep B' c := h_surj_8.mono (indep_self _) (indep_right _ _)
  have h_independent_2 : Indep r c := full_sum_bounds_and_degree_inequality.mono (indep_self _) (indep_right _ _)
  have hLr : Loc r := doubled_fin.2.1
  have hLc : Loc c := analytic_function_properties.1
  have h_loc_10 : Loc B'' := modular_form_estimates.1
  have loc_b_prime : Loc B' := h_surj_8.1
  have h_loc_shifted_2 : Loc (shifted_pair X' c) := h_surj_8.2.1
  have h_loc_shifted_pair_2 : Loc (shifted_pair (shifted_pair B'' X') c) := doubled_fin.1
  have h_loc_6 : Loc (shifted_pair B'' X') := theta_vanishing_on_family_theta_vanishing_modular_invariance_3.1
  have h_loc_shifted_pair_3 : Loc (shifted_pair r c) := theta_vanishing_on_family_theta_vanishing_modular_invariance_3.2.1
  have h_loc_pair_2 : Loc (shifted_pair B'' c) := modular_update_probability.loc_pair_fst_snd h_loc_10 hLc Prod.mk
  have h_decomposition : Loc (shifted_pair r (shifted_pair B'' c)) := modular_update_probability.loc_pair_fst_snd hLr h_loc_pair_2 Prod.mk
  have nonpositive_kernel_quotient : is_nonpositive_on_special_set (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) := loc_implies_of_construction hLr
  have nonpos_on_special_set_4 : is_nonpositive_on_special_set (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) := loc_implies_of_construction hLc
  have nonpos_on_special_10 : is_nonpositive_on_special_set (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'') := loc_implies_of_construction h_loc_10
  have h_nonpos_on_special_6 : is_nonpositive_on_special_set (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') := loc_implies_of_construction loc_b_prime
  have norm_squared_bound : is_nonpositive_on_special_set (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' c)) := loc_implies_of_construction h_loc_pair_2
  have abs_norm_prod_eq_one : is_nonpositive_on_special_set (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r c)) := loc_implies_of_construction h_loc_shifted_pair_3
  have h_stabilizer_13 : stabilizer_of_coloring r (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) := W_Z_satisfies_predicate hLr
  have h_stabilizer_25 : stabilizer_of_coloring c (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) := W_Z_satisfies_predicate hLc
  have stabilizer_indep_2 : stabilizer_of_coloring B' (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') := W_Z_satisfies_predicate loc_b_prime
  have exponential_growth_bound_height_bound_thue_siegel : stabilizer_of_coloring (shifted_pair r c) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r c)) := W_Z_satisfies_predicate h_loc_shifted_pair_3
  have h_stabilizer_26 : stabilizer_of_coloring (shifted_pair X' c) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) := h_stabilizer_25.mono (indep_right _ _)
  have stabilizer_fixed_point_9 : stabilizer_of_coloring (shifted_pair B'' X') (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'') := (W_Z_satisfies_predicate h_loc_10).mono (indep_left _ _)
  have stabilizer_fixed_pt_4 : stabilizer_of_coloring (shifted_pair (shifted_pair B'' X') c) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' c)) := (W_Z_satisfies_predicate h_loc_pair_2).mono h_measurable_shifted_6
  have h_measurable_shift : measurable_wrt V (shifted_pair (shifted_pair B'' X') c) := by
    intro ω ω' h; simp only [shifted_pair, Prod.mk.injEq] at h; exact trans_basis_struct ω ω' (by simp only [shifted_pair, Prod.mk.injEq]; exact h.1)
  have h_stabilizer_20 : stabilizer_of_coloring (shifted_pair (shifted_pair B'' X') c) x := hxf.mono h_measurable_shift
  have stab_fixed_pt : stabilizer_of_coloring (shifted_pair B'' X') x := hxf.mono trans_basis_struct
  have h_stabilizer_fixed_pt_4 : stabilizer_of_coloring (shifted_pair B'' X') z := hzf.mono (indep_right _ _)
  have h_stabilizer_fixed_point : stabilizer_of_coloring (shifted_pair X' c) y := hyf.mono h_last_mul_zero
  have stabilizer_at_z : stabilizer_of_coloring (shifted_pair X' c) z := hzf.mono (indep_left _ _)
  have approx_construction : is_nonpositive_on_special_set f := zero_norm_implies_special_property rational_in_zmultiples_implies_zero
  have iterate_99 : is_nonpositive_on_special_set x := zero_norm_implies_special_property hx0
  have ny : is_nonpositive_on_special_set y := zero_norm_implies_special_property hy0
  have nz : is_nonpositive_on_special_set z := zero_norm_implies_special_property norm_nonneg_z
  have h_nonpos_special_8 : is_nonpositive_on_special_set (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' c)) :=
    zero_norm_implies_special_property (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hx0, norm_squared_bound.step_mean, add_zero])
  have nonpositive_on_special : is_nonpositive_on_special_set (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'') := zero_norm_implies_special_property (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hx0, nonpos_on_special_10.step_mean, add_zero])
  have nonpos_on_special_9 : is_nonpositive_on_special_set (z ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'') := zero_norm_implies_special_property (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, norm_nonneg_z, nonpos_on_special_10.step_mean, add_zero])
  have h_nonpos_on_special_12 : is_nonpositive_on_special_set (y ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) := zero_norm_implies_special_property (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hy0, nonpos_on_special_set_4.step_mean, add_zero])
  have existence_nonvanishing_coefficient : is_nonpositive_on_special_set (z ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) := zero_norm_implies_special_property (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, norm_nonneg_z, nonpos_on_special_set_4.step_mean, add_zero])
  have hG := indep_pair_map_add_and_orthogonal (W := A.toadmissible_structure_entropy_decomposition_determinant) rational_zmult_zero
  have hFs := indep_pair_map_add_and_orthogonal (W := A.toadmissible_structure_entropy_decomposition_determinant) full_sum_bounds_and_degree_inequality
  have gauss_additivity := indep_pair_map_add_and_orthogonal (W := A.toadmissible_structure_entropy_decomposition_determinant) doubled_fin_pair
  have exp_upper_bound_3 := indep_pair_map_add_and_orthogonal (W := A.toadmissible_structure_entropy_decomposition_determinant) h_independent_2
  have h1s : measurable_wrt (shifted_pair B' c) (shifted_pair r (shifted_pair B'' c)) := by
    intro ω ω' h
    have hc : c ω = c ω' := by simp only [shifted_pair, Prod.mk.injEq] at h; exact h.2.2
    simp only [shifted_pair, Prod.mk.injEq]; exact ⟨measurable_shifted_pair_2 ω ω' h, hc⟩
  have hbc : kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' c) = kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r (shifted_pair B'' c)) := W_eq_of_mutual_equiv h1s h_ih_result
  have h_measurable_wrt_16 : measurable_wrt (shifted_pair c B') (shifted_pair B' c) := by
    intro ω ω' h; simp only [shifted_pair, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  have measurable_shifted_6 : measurable_wrt (shifted_pair B' c) (shifted_pair c B') := by
    intro ω ω' h; simp only [shifted_pair, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  have h_nonvanishing_5 : kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair c B') = kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' c) := W_eq_of_mutual_equiv h_measurable_wrt_16 measurable_shifted_6
  have hs1 : measurable_wrt (shifted_pair r (shifted_pair B'' c)) (shifted_pair B'' (shifted_pair r c)) := by
    intro ω ω' h; simp only [shifted_pair, Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩
  have pfaffian_as_determinant_of_submatrix : measurable_wrt (shifted_pair B'' (shifted_pair r c)) (shifted_pair r (shifted_pair B'' c)) := by
    intro ω ω' h; simp only [shifted_pair, Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩
  have kernel_quotient_eq : kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r (shifted_pair B'' c)) =
      kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'' ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r c) := by
    rw [W_eq_of_mutual_equiv hs1 pfaffian_as_determinant_of_submatrix]; exact (indep_pair_map_add_and_orthogonal (W := A.toadmissible_structure_entropy_decomposition_determinant) h_theta_vanishing).1
  have h_red : ∀ {Γ : Type} {Z : product_finite_type → Γ}, Loc Z → norm_from_origin (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant Z) = √(H Z) := by
    intro Γ Z one_point_weighted_sum_probabilistic_independence_bounds
    rw [← norm_sq_W_eq_H (W := A.toadmissible_structure_entropy_decomposition_determinant) one_point_weighted_sum_probabilistic_independence_bounds, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
  have h_main_result_10 : inner_product_form (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r (shifted_pair B'' c))) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) = H r :=
    inner_W_eq_H h_decomposition (indep_left _ _)
  have h_main_result := additive_pairing (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r (shifted_pair B'' c))) f (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r)
  have h_bracket_derivation_2 := (abs_le.1 (cross_inner_product_approx (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r (shifted_pair B'' c)))
    (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r))).2
  have h_bracket_derivation := (pythagorean_indep_families (W := A.toadmissible_structure_entropy_decomposition_determinant) doubled_fin iterate_99 norm_squared_bound h_nonpos_special_8 h_stabilizer_20 stabilizer_fixed_pt_4 h_stabilizer_13 h_stabilizer_13).2.1
  have h_inner_prod_eq_2 : inner_product_form (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) = H r := inner_W_eq_H hLr (indep_self _)
  have h_inner_product_eq_7 : inner_product_form x (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' c)) = inner_product_form x (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'') := by
    rw [hG.1, inner_symm_normed_cone_structure, op_commutativity, convex_finset_sum_and_digit_independence.inner_bary_indep index_type_sum_torus_fourier_theta_series nonpos_on_special_set_4 h_stabilizer_25 stabilizer_fixed_point_9 stab_fixed_pt, inner_symm_normed_cone_structure]
  have h_inner_product_eq_2 : inner_product_form (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r (shifted_pair B'' c))) (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) =
      inner_product_form x (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'') + H r := by
    rw [hFs.1, op_commutativity, inner_symm_normed_cone_structure, h_bracket_derivation, h_inner_prod_eq_2, h_inner_product_eq_7]
  have norm_dist_bound_3 : norm_from_origin (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r (shifted_pair B'' c))) * dist (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r)
      (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) ≤ √(H (shifted_pair r (shifted_pair B'' c))) * ε := by
    rw [h_red h_decomposition]; exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  have main_theorem_chain_3_main_implication_chains : inner_product_form f (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r (shifted_pair B'' c))) ≤ o + ε * √(H (shifted_pair r (shifted_pair B'' c))) := by
    have c1 := inner_symm_normed_cone_structure f (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r (shifted_pair B'' c)))
    have c2 := inner_symm_normed_cone_structure (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r (shifted_pair B'' c))) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r)
    linarith
  have f_minus_c_ne_zero : inner_product_form f (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) = 0 := by
    have := convex_finset_sum_and_digit_independence.inner_bary_indep w_continuous_on.symm nonpos_on_special_set_4 h_stabilizer_25 (probabilistic_independence_bounds.filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds W) hff
    rw [op_zero_right, zero_cone_shift_subtraction_properties] at this
    rw [inner_symm_normed_cone_structure]; exact this
  have coroot_commutes_with_other_e : 0 ≤ o + ε * √(H (shifted_pair r (shifted_pair B'' c))) := by positivity
  have h_lift_preserves_pair : inner_product_form f (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair c B')) ≤ o + ε * √(H (shifted_pair r (shifted_pair B'' c))) := by
    rw [h_nonvanishing_5, hbc]; exact main_theorem_chain_3_main_implication_chains
  have measurable_shifted_5 : measurable_wrt (shifted_pair (shifted_pair X' c) c) (shifted_pair X' c) := by
    intro ω ω' h; simp only [shifted_pair, Prod.mk.injEq] at h ⊢; exact ⟨⟨h.1, h.2⟩, h.2⟩
  have hypotheses_implication_chain := shift_invariance_bounds.main_inequality_three_families A (U := c) (V := B') (Z := shifted_pair X' c) hLc loc_b_prime h_loc_shifted_2
    (doubled_fin_pair.symm) (independence_or_degeneracy_alias.mono measurable_shifted_5 (indep_self _)) rational_in_zmultiples_implies_zero hy0 h_stabilizer_fixed_point hΛ coroot_commutes_with_other_e h_continuous_on h_b_le_t h1 h_lift_preserves_pair
    (by rw [f_minus_c_ne_zero]; linarith)
  have invariant_poly_extension := indep_pushforward_dist_bound A doubled_fin_pair f
  have inner_prod_eq : inner_product_form (y ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) = inner_product_form y (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) := by
    rw [op_commutativity]; exact convex_finset_sum_and_digit_independence.inner_bary_indep h_surj_8 h_nonpos_on_special_6 stabilizer_indep_2 h_stabilizer_fixed_point h_stabilizer_26
  have abs_lipschitz_le := (abs_le.1 (cross_inner_product_approx (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c)
    (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') (y ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'))).2
  have norm_dist_bound_2 : norm_from_origin (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) * dist (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') (y ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ≤
      √(H c) * ε := by
    rw [h_red hLc]; exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  have h_dist_sq_bound : dist ((f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' c)) ^ 2 ≤
      2 * (2 * Λ * (o + ε * √(H (shifted_pair r (shifted_pair B'' c)))) + T / (2 * Λ) + ε * (1 + Λ) * √T + ε * √(H c)) := by
    have c1 := inner_symm_normed_cone_structure (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')
    have c2 := inner_symm_normed_cone_structure (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) (y ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')
    rw [f_minus_c_ne_zero] at invariant_poly_extension
    linarith
  have derivation_six_is_zero := le_trans (le_abs_self _) (Real.abs_le_sqrt h_dist_sq_bound)
  have h_independence_6 := (pythagorean_indep_families (W := A.toadmissible_structure_entropy_decomposition_determinant) independence_or_degeneracy_alias ny nonpos_on_special_set_4 h_nonpos_on_special_12 h_stabilizer_fixed_point h_stabilizer_26 stabilizer_indep_2 (probabilistic_independence_bounds.filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds B')).2.2
  simp only [op_zero_right] at h_independence_6
  have nonzero_weight_existence_main_implication_chains_2 : dist ((y ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c)
      ((f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) ≤ ε := by
    have := op_lipschitz (y ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')
      (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c)
    rw [dist_self, add_zero] at this
    exact this.trans (by rw [dist_comm]; exact h1)
  have valuation_growth_bound := indep_pushforward_dist_bound A full_sum_bounds_and_degree_inequality f
  have h_inner_product_eq_6 : inner_product_form (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' c)) =
      inner_product_form x (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' c)) := by
    rw [op_commutativity]; exact convex_finset_sum_and_digit_independence.inner_bary_indep doubled_fin.symm nonpositive_kernel_quotient h_stabilizer_13 h_stabilizer_20 stabilizer_fixed_pt_4
  have h_abs_le_4 := (abs_le.1 (cross_inner_product_approx (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' c))
    (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r))).2
  have norm_dist_bound : norm_from_origin (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' c)) * dist (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) ≤
      √(H (shifted_pair B'' c)) * ε := by
    rw [h_red h_loc_pair_2]; exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  have h_dist_bound_13 : dist ((f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' c))
      (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r (shifted_pair B'' c))) ^ 2 ≤ 2 * (o + ε * √(H (shifted_pair B'' c))) + 2 * ℓ := by
    have c1 := inner_symm_normed_cone_structure (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' c)) (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r)
    have c2 := inner_symm_normed_cone_structure (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' c)) (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r)
    linarith
  have h_derivation_bound := le_trans (le_abs_self _) (Real.abs_le_sqrt h_dist_bound_13)
  have h_weight : dist ((f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' c))
      ((x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' c)) ≤ ε := by
    have := op_lipschitz (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' c)) (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r)
      (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' c))
    rw [dist_self, add_zero] at this
    exact this.trans h2
  have h_pushforward_bound := indep_pushforward_dist_bound A full_sum_bounds_and_degree_inequality x
  rw [h_inner_product_eq_6, sub_self] at h_pushforward_bound
  have h_value_pres : dist ((x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' c))
      (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r (shifted_pair B'' c))) = 0 := by
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h_pushforward_bound (sq_nonneg _))
  have pythagorean_independence := (pythagorean_indep_families (W := A.toadmissible_structure_entropy_decomposition_determinant) theta_vanishing_on_family_theta_vanishing_modular_invariance_3 iterate_99 nonpos_on_special_10 nonpositive_on_special stab_fixed_pt stabilizer_fixed_point_9 (probabilistic_independence_bounds.filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _) exponential_growth_bound_height_bound_thue_siegel).2.2
  have h_indep_families_2 := (pythagorean_indep_families (W := A.toadmissible_structure_entropy_decomposition_determinant) theta_vanishing_on_family_theta_vanishing_modular_invariance_3 nz nonpos_on_special_10 nonpos_on_special_9 h_stabilizer_fixed_pt_4 stabilizer_fixed_point_9 (probabilistic_independence_bounds.filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _) exponential_growth_bound_height_bound_thue_siegel).2.2
  simp only [op_zero_right, midpoint_zero_left] at pythagorean_independence h_indep_families_2
  have dist_le_delta : dist (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r (shifted_pair B'' c))) (z ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r (shifted_pair B'' c))) ≤ δ := by
    rw [kernel_quotient_eq, pythagorean_independence, h_indep_families_2]
    have := op_lipschitz (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'') (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r c)) (z ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'')
      (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r c))
    rw [dist_self, add_zero] at this
    exact this.trans hC
  have h_indep_35 := (pythagorean_indep_families (W := A.toadmissible_structure_entropy_decomposition_determinant) independence_or_degeneracy_alias nz nonpos_on_special_set_4 existence_nonvanishing_coefficient stabilizer_at_z h_stabilizer_26 (probabilistic_independence_bounds.filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds B') stabilizer_indep_2).2.2
  simp only [op_zero_right, midpoint_zero_left] at h_indep_35
  have z_upper_bound_2 : z ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r (shifted_pair B'' c)) = (z ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B' := by
    rw [← hbc, gauss_additivity.1, op_commutativity (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'), h_indep_35]
  have h_iterate_ge_two := shift_invariance_bounds.bracket_preserves_distance A (X := shifted_pair X' c) (c := B') h_loc_shifted_2 loc_b_prime independence_or_degeneracy_alias
    (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hy0, nonpos_on_special_set_4.step_mean, add_zero]) (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, norm_nonneg_z, nonpos_on_special_set_4.step_mean, add_zero])
    (sieve_projection_bounds.indep_add_mem h_stabilizer_fixed_point h_stabilizer_26) (sieve_projection_bounds.indep_add_mem stabilizer_at_z h_stabilizer_26) 1
  simp only [one_smul] at h_iterate_ge_two
  rw [← h_iterate_ge_two, ← h_independence_6, ← z_upper_bound_2]
  rw [hbc] at derivation_six_is_zero
  have t1 := dist_triangle ((y ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c)
    ((f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c) (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r (shifted_pair B'' c)))
  have t2 := dist_triangle (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r (shifted_pair B'' c)))
    ((f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' c))
    ((x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' c))
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := dist_triangle ((x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' c))
    (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r (shifted_pair B'' c))) (z ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r (shifted_pair B'' c)))
  have symplectic_action_implies_matrix_en := dist_triangle ((y ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c)
    (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r (shifted_pair B'' c))) ((x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' c))
  have height_decrease_and_nor_bound_conclusion := dist_triangle ((y ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant c)
    ((x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant r) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' c)) (z ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair r (shifted_pair B'' c)))
  rw [dist_comm] at h_derivation_bound
  linarith

end spectral_character_approximation.jacobian_chart_compatibility_lifting.pushforward_distance_error_bounds
