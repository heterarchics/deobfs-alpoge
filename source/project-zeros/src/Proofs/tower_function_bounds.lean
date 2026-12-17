module
public import Proofs.fiber_split_bijection
public import Proofs.independence_norm_bounds
public import Proofs.product_metric_decomp
public import Proofs.event_probability_bounds
public import Proofs.good_regime_eventual_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.product_sum_tower_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.global_zeta_properties.partition_equidistribution

section Laws

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem finset_sum_distance_triangle_inequality {κ : Type} [Fintype κ] {Γ : κ → Type} {set_mapped_x : ∀ k, product_finite_type → Γ k} (hX : mutually_independent set_mapped_x)
    {x x' : κ → w.A.M.F} (hx : ∀ k, stabilizer_of_coloring (set_mapped_x k) (x k) ∧ (x k).step_mean = 0)
    (hx' : ∀ k, stabilizer_of_coloring (set_mapped_x k) (x' k) ∧ (x' k).step_mean = 0) :
    dist (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ x') ≤ ∑ k, dist (x k) (x' k) := by
  obtain ⟨-, hd, -, -⟩ := full_fold_box_metric_identities (W := w.A.toadmissible_structure_entropy_decomposition_determinant) (Z' := fun _ : product_finite_type => ()) hX
    (modular_update_probability.indep_trivial (Loc.iInf_mem_x hX.1)) (fun k => admissible_set_property w.A (set_mapped_x k))
    (fun k y hy => ⟨zero_norm_implies_special_property hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds (X := w.A.M.F) _)
    (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds (X := w.A.M.F) _)
  have h2 : dist (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
    simpa using hd
  have hS : 0 ≤ ∑ k, dist (x k) (x' k) := Finset.sum_nonneg fun k _ => dist_nonneg
  have hsq : ∑ k, dist (x k) (x' k) ^ 2 ≤ (∑ k, dist (x k) (x' k)) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => dist (x j) (x' j)) (fun j _ => dist_nonneg) (Finset.mem_univ k))
      dist_nonneg
  have h0 := dist_nonneg (x := span_of_finset_pairwise Finset.univ x) (y := span_of_finset_pairwise Finset.univ x')
  nlinarith [sq_nonneg (dist (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ x') - ∑ k, dist (x k) (x' k))]

variable {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ]
  [DecidableEq (Pl ⊕ h_pl_type)] (e : root_continuity_and_factorization Pl h_pl_type σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)]

theorem tower_function_product_decomposition (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N) (h_omega_bound_2 : uniform_random_variable (shifted_pair B' Z)) (d : Pl ⊕ h_pl_type → w.A.M.F)
    (hd : ∀ x, stabilizer_of_coloring (fun o => split e Q (zmod_shift_add (B' o) (Z o)) x) (d x) ∧ (d x).step_mean = 0) :
    inner_product_form (span_of_finset_pairwise Finset.univ d) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') =
      ∑ x, inner_product_form (d x) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => split e Q (B' o) x) := by
  set joint_eigenvector : ∀ x : Pl ⊕ h_pl_type, product_finite_type → fiber_type_product_sum_tower_bounds e Q x × fiber_type_product_sum_tower_bounds e N x :=
    fun x o => (split e Q (B' o) x, split e N (Z o) x) with aeval_sum_elim_eq
  have hΦ : Function.Bijective fun V : Box Q × Box N =>
      (Equiv.arrowProdEquivProdArrow _ _ _).symm (Prod.map (split e Q) (split e N) V) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.bijective.comp ((split_bijective e Q).prodMap (split_bijective e N))
  have h_unique_2 : uniform_random_variable fun o x => joint_eigenvector x o :=
    matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid (Equiv.ofBijective _ hΦ)) _ h_omega_bound_2
  obtain ⟨-, h_weight_bounded_3⟩ := indep_pi_iff.mp h_unique_2
  obtain ⟨proper_analytic_data_4, -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h_omega_bound_2
  have hsB : uniform_random_variable fun o => split e Q (B' o) := split_preserves_property e Q proper_analytic_data_4
  obtain ⟨indep_pi_family_3, h_indep_16⟩ := indep_pi_iff (E := fun x o => split e Q (B' o) x) |>.mp hsB
  have h_kernel_quotient_eq_3 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B' = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => split e Q (B' o)) := by
    have h_sum_elim_eq : measurable_wrt (fun o => split e Q (B' o)) B' := fun ω ω' h => by simp only [h]
    have h := dist_sq_W_eq_H_diff (W := w.A.toadmissible_structure_entropy_decomposition_determinant) proper_analytic_data_4.1 h_sum_elim_eq
    rw [uniform_random_variable.H proper_analytic_data_4, uniform_random_variable.H hsB, Fintype.card_of_bijective (split_bijective e Q), sub_self] at h
    exact dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)
  have h_kernel_quotient : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => split e Q (B' o)) =
      span_of_finset_pairwise Finset.univ fun x => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => split e Q (B' o) x :=
    (additive_combinatorics_sieve.product_of_local_spaces w.A h_indep_16 (fun x => (indep_pi_family_3 x).1)).symm
  rw [h_kernel_quotient_eq_3, h_kernel_quotient]
  apply spectral_character_approximation.zmod_equidistribution_main.independence_norm_misc.prod_sum_2 h_weight_bounded_3
  · intro x
    refine ⟨spectral_character_approximation.zmod_equidistribution_main.independence_norm_misc.dense_map_preserves_approx ?_ (hd x).1, (hd x).2⟩
    intro ω ω' h
    simp only [aeval_sum_elim_eq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    cases x with
    | inl π =>
      simp only [split] at h1 h2 ⊢
      funext i
      have a := congrFun h1 i
      have b := congrFun h2 i
      simp only [zmod_shift_add]
      rw [a, b]
    | inr i =>
      simp only [split] at h1 h2 ⊢
      simp only [zmod_shift_add]
      rw [h1, h2]
  · intro x
    refine ⟨spectral_character_approximation.zmod_equidistribution_main.independence_norm_misc.dense_map_preserves_approx ?_ (W_Z_satisfies_predicate (indep_pi_family_3 x).1), matrix_word_data.tow_mean_of_local_zero _ (indep_pi_family_3 x).1⟩
    intro ω ω' h
    exact congrArg Prod.fst h

theorem tower_function_volume_formula (B : product_finite_type → Box Q) (hB : uniform_random_variable B) :
    norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) = √(∑ α, Real.log (Q α)) := by
  have h1 := norm_sq_W_eq_H (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hB.1
  rw [uniform_random_variable.H hB, Fintype.card_pi] at h1
  simp only [ZMod.card] at h1
  rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α))] at h1
  rw [← h1, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]

end Laws

section large_parameter_constraints

theorem ratio_lower_bound {T G t : ℝ} {R n : ℕ} (hT : 100 ≤ T) (h_ideal_gen_prop : T ≤ G) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (norm_eq_self_2 : (n : ℝ) ≤ T) (hR : t * G ^ 5 + 2 ≤ R) : 2 * (t * G + 2) ≤ ((R / n : ℕ) : ℝ) := by
  have quadratic_form_real_part_nonnegativity : 0 < n := hn
  have hlt : R < R / n * n + n := Nat.lt_div_mul_add quadratic_form_real_part_nonnegativity
  have h_q_lt : (R : ℝ) < ((R / n : ℕ) : ℝ) * n + n := by exact_mod_cast hlt
  have hG : 100 ≤ G := le_trans hT h_ideal_gen_prop
  have cont_diff_composed : (n : ℝ) ≤ G := le_trans norm_eq_self_2 h_ideal_gen_prop
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h_min_spec : 0 ≤ G := by linarith
  have height_of_finite_family_nonneg : 0 ≤ t := by linarith
  have term_pfijol : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have g2_bound : 100 * G ≤ G ^ 2 := by nlinarith
  have key : (n : ℝ) * (2 * (t * G + 2) + 1) ≤ R := by
    have h1 : (n : ℝ) * (2 * (t * G + 2) + 1) ≤ G * (2 * (t * G + 2) + 1) :=
      mul_le_mul_of_nonneg_right cont_diff_composed (by positivity)
    have h2 : G * (2 * (t * G + 2) + 1) ≤ t * G ^ 5 := by
      have h3 : G * (2 * (t * G + 2) + 1) = 2 * t * G ^ 2 + 5 * G := by ring
      rw [h3]
      have h4 : 5 * G ≤ 5 * t * G := by nlinarith
      have h5 : t * G ^ 2 * 7 ≤ t * G ^ 5 := by
        have : 7 * G ^ 2 ≤ G ^ 5 := by
          have reduction_coordinate_height_dichotomy : G ^ 5 = G ^ 2 * G ^ 3 := by ring
          have h7 : 7 ≤ G ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hG 3]
          rw [reduction_coordinate_height_dichotomy]; nlinarith [sq_nonneg G]
        nlinarith
      have z_sub_x_ne_zero : 5 * t * G ≤ 5 * t * G ^ 2 := by
        have : G ≤ G ^ 2 := by nlinarith
        nlinarith
      nlinarith
    linarith
  by_contra h_not_le_2
  have hcon := not_le.mp h_not_le_2
  have : (R : ℝ) < (2 * (t * G + 2) + 1) * n := by nlinarith
  nlinarith

theorem bound_N_times_T_inv {T t o h_finite_place_log : ℝ} {p i M c c₁ : ℕ} (hT : 100 ≤ T) (ht : 1 ≤ t) (ho : 0 ≤ o)
    (h_bound_127 : o ≤ 2 * (T ^ c)⁻¹) (hc : c₁ + 10 ≤ c) (hM : M = 2 * p + i) (h_le_submodule : (M : ℝ) ≤ T ^ ((1 : ℝ) / 100))
    (log_lead_exists : 0 ≤ h_finite_place_log) (h_kernel_norm_sq : h_finite_place_log ^ 2 ≤ M * T) :
    i * (T ^ (c₁ + 2))⁻¹ + h_finite_place_log * ((2 * o + 22 / t) * (p + i) + (p * (4 * o + 4 / t) + i * (2 * o + 22 / t))) ≤
      (T ^ c₁)⁻¹ + 60 * M * h_finite_place_log / t := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : 0 < T := by linarith
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have h_bound_m_le_t : (M : ℝ) ≤ T := by
    have h := Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rw [Real.rpow_one] at h
    linarith
  have h_mem_filter_snd : (p : ℝ) ≤ M := by rw [hM]; push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i), (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  have h_i_le_m : (i : ℝ) ≤ M := by rw [hM]; push_cast; linarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  have scaled_torsion_identity : (M : ℝ) = 2 * p + i := by rw [hM]; push_cast; ring
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have omega1_relation : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h_le_t_3 : h_finite_place_log ≤ T := by
    have h1 : h_finite_place_log ^ 2 ≤ T ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ log_lead_exists valuation_subring_integral.le (by norm_num)).mp h1
  have hsplit : h_finite_place_log * ((2 * o + 22 / t) * (p + i) + (p * (4 * o + 4 / t) + i * (2 * o + 22 / t))) =
      h_finite_place_log * o * (6 * p + 4 * i) + h_finite_place_log / t * (26 * p + 44 * i) := by
    field_simp
    ring
  rw [hsplit]
  have hA : h_finite_place_log / t * (26 * p + 44 * i) ≤ 60 * M * h_finite_place_log / t := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right height_of_finite_family_nonneg, scaled_torsion_identity]
    nlinarith
  set u : ℝ := (T ^ c₁)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hpow2 : (T ^ (c₁ + 2))⁻¹ = u / T ^ 2 := by
    rw [hu, pow_add, mul_inv, div_eq_mul_inv]
  have h_continuous_3 : (T ^ c)⁻¹ ≤ u / T ^ 10 := by
    have h1 : T ^ (c₁ + 10) ≤ T ^ c := pow_le_pow_right₀ analytic_approx hc
    have h2 : (T ^ c)⁻¹ ≤ (T ^ (c₁ + 10))⁻¹ := inv_anti₀ (by positivity) h1
    rw [pow_add, mul_inv] at h2
    rw [hu, div_eq_mul_inv]
    exact h2
  have hB : (i : ℝ) * (T ^ (c₁ + 2))⁻¹ ≤ u / 100 := by
    rw [hpow2]
    have h1 : (i : ℝ) * (u / T ^ 2) ≤ T * (u / T ^ 2) := mul_le_mul_of_nonneg_right (le_trans h_i_le_m h_bound_m_le_t) (by positivity)
    have h2 : T * (u / T ^ 2) = u / T := by field_simp
    have h3 : u / T ≤ u / 100 := div_le_div_of_nonneg_left hu0.le (by norm_num) hT
    linarith
  have hC : h_finite_place_log * o * (6 * p + 4 * i) ≤ u / 100 := by
    have reduction_coordinate_height_dichotomy : 6 * (p : ℝ) + 4 * i ≤ 4 * M := by rw [scaled_torsion_identity]; linarith
    have h1 : h_finite_place_log * o * (6 * p + 4 * i) ≤ T * (2 * (u / T ^ 10)) * (4 * T) := by
      have surj_witness_3 : o ≤ 2 * (u / T ^ 10) := le_trans h_bound_127 (by linarith)
      have hpos : 0 ≤ 6 * (p : ℝ) + 4 * i := by positivity
      calc h_finite_place_log * o * (6 * p + 4 * i) ≤ T * (2 * (u / T ^ 10)) * (6 * p + 4 * i) := by
            apply mul_le_mul_of_nonneg_right _ hpos
            exact mul_le_mul h_le_t_3 surj_witness_3 ho valuation_subring_integral.le
        _ ≤ T * (2 * (u / T ^ 10)) * (4 * T) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    have h2 : T * (2 * (u / T ^ 10)) * (4 * T) = 8 * u / T ^ 8 := by field_simp; ring
    have h3 : 8 * u / T ^ 8 ≤ u / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h4 : (100 : ℝ) ^ 8 ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT 8
      nlinarith
    linarith
  linarith

end large_parameter_constraints

end spectral_character_approximation.product_sum_tower_bounds
