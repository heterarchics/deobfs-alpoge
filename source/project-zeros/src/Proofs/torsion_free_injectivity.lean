module

public import Proofs.box_approximation_construction
public import Proofs.sieve_hypothesis_bundle
import Proofs.sieving_existence
import Proofs.exponential_weight_bounds
import Proofs.lattice_point_distance
import Proofs.cone_eval_mod_p
import Proofs.det_truncation_invariance
import Proofs.binomial_interpolation_bounds
import Proofs.step_function_evaluation
import Proofs.cone_decomposition_validity
import Proofs.sum_map_equivariance
import Proofs.finset_sum_cone_lemmas
import Proofs.normed_cone_structure
import Proofs.independent_family_props
import Proofs.approximation_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.main_approximation_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

private theorem monotone_torsion_free_submodule_injectivity {m n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop m b) (hmn : m ≤ n) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun k hk => hb.2.2.2 k (le_trans hmn hk)⟩

private def unit_prod_equiv (q m : ℕ) : (Unit × Fin (m + 1) → ZMod q) ≃ (Fin (m + 1) → ZMod q) where
  toFun x l := x ((), l)
  invFun y u := y u.2
  left_inv _ := rfl
  right_inv _ := rfl

private theorem surj_zmod_to (p : ℕ) [NeZero p] (u : OnePoint (ZMod p)) : ∃ s : option_int_type, s.mk_word p = u := by
  induction u using OnePoint.rec with
  | infty => exact ⟨none, rfl⟩
  | coe x => exact ⟨some ((x.val : ℕ) : ℤ), by simp [option_int_type.mk_word]⟩

private theorem injectivity_small_gap {p : ℕ} (hp : 7 ≤ p) {x y : ℤ} (h0 : y - x ≠ 0) (h7 : |y - x| < 7) :
    option_int_type.mk_word p (some x) ≠ option_int_type.mk_word p (some y) := by
  intro h
  have h' : ((x : ZMod p) : OnePoint (ZMod p)) = ((y : ZMod p) : OnePoint (ZMod p)) := h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).1 (OnePoint.coe_injective h')
  have hle := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hd)
  have : (7 : ℤ) ≤ p := by exact_mod_cast hp
  linarith

private theorem injective_on_fin3 {p : ℕ} (hp : 7 ≤ p) :
    Function.Injective fun v : Fin 3 => option_int_type.mk_word p (some (three_point_finset v)) := by
  intro a b hab
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ a b : Fin 3, |three_point_finset b - three_point_finset a| < 7 := by decide
  have hinj : ∀ a b : Fin 3, three_point_finset b - three_point_finset a = 0 → a = b := by decide
  by_contra kernel_nonzero_2
  exact injectivity_small_gap hp (fun h => kernel_nonzero_2 (hinj a b h)) (aeval_homogeneous_scaling_span_integrality_transcendence a b) hab

private theorem sys_eq {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {m n : ℕ} (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (a : Unit → mono_data m)
    (E : product_finite_type → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) (v : option_int_type) :
    sieve_equidistribution.conditional_main_term (w := w) P n a E v = cone_family_by_option_int (w.sys P hP) n (a ()) (fun o l => E o ((), l)) v := by
  unfold sieve_equidistribution.conditional_main_term
  rw [dif_pos hP, Finset.univ_unique]
  exact finprod_singleton _ _

private theorem multilinear_eval_rewrite {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hr : 1 ≤ r) (i : ℕ) :
    sieve_equidistribution.scaled_weight_family (2 * r : ℝ≥0) (fun b : Unit × Fin (ceiling_step_count β r + 1) => matrix_to_function_main_approximation_existence h η β r k₀ i (b.2 : ℕ)) () =
      is_rat_approximation_projection_norm_quasirandom_bounds.weight_function_linear (ceiling_step_count β r) ((conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i)).iterative_join h η)
        ((conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i)).iterative_join h η) := by
  funext l j μ
  have hr0 : (0 : ℝ≥0) < r := by exact_mod_cast hr
  have hpos : (((ceiling_step_count β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 := (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  simp only [sieve_equidistribution.scaled_weight_family, matrix_to_function_main_approximation_existence, weighted_average_matrix_entry, grid_function_type.iterative_join, is_rat_approximation_projection_norm_quasirandom_bounds.weight_function_linear, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · field_simp
  · simp

private theorem scalar_smul_congruence {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}
    (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) {n m : ℕ} {a : mono_data m} (ha : all_satisfy_predicate n a) (g : equiv_relabeling_as_monodromy_matrix) {E : product_finite_type → Fin (m + 1) → ZMod (p ^ n)}
    (hE : uniform_random_variable E) (u : option_int_type) : g • cone_family_by_option_int S n a E u = cone_family_by_option_int S n a (loc_action g E) u := by
  cases u with
  | none => exact (additive_combinatorics_sieve.Cone.transform_preserves_validity S (fun i => ha _)).eqv g E hE
  | some v => exact (additive_combinatorics_sieve.Cone.transform_preserves_validity S ha).eqv g _ (finsupp_weight_graded_submodule.elementary_map_preserves_property hE _)

theorem main_existence_with_approximation_main_approximation_existence : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ,
      approx_pair_shift_probabilistic_independence_bounds_2 (zmod_equidistribution_main.sieve_decay_power sc 1) (scaled_vandermonde_construction h η β r k₀ w sc.n i P)
                                                            (fun E => (((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r)⁻¹ •
                                                              sieve_equidistribution.conditional_main_term (w := w) P sc.n (fun _ : Unit => upper_bound_function_main_sieve_estimate h η β r k₀ i) E (some 0)) ∧
        approx_pair_shift_probabilistic_independence_bounds_2 (zmod_equidistribution_main.sieve_decay_power sc 1) (scaled_vandermonde_construction h η β r k₀ w sc.n i P)
          (fun E => sieve_equidistribution.conditional_main_term (w := w) P sc.n (fun _ : Unit => fun _ => indicator_matrix_to_function h η r k₀) E (some 0)) ∧
        Eqv (scaled_vandermonde_construction h η β r k₀ w sc.n i P) ∧
        (∀ E, uniform_random_variable E → stabilizer_of_coloring E (scaled_vandermonde_construction h η β r k₀ w sc.n i P E)) := by
  classical
  obtain ⟨c, hc⟩ := sieving_existence_2.sieving_existence
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ inst1 inst2 k₀ Θ z lo U h_real_value US zc hN quadratic_fourier_bound P hP i
  obtain ⟨h_beta_sq_le_lo, h_one_le_lo_cubed, complex_structure_sq, h_aeval_in_p_2, h_sum_bound_3⟩ := hc hN quadratic_fourier_bound P hP
  have h_card_bound_8 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  haveI : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hrn : r ≤ sc.n := quadratic_fourier_bound.r_le
  obtain ⟨L, h_analytic_on_ball, -, log_ratio_nonneg_2, h_good_structure_bound, hLc, h_last_component_15, m_eq_n_mul_two_t, hypothesis_component, combined_geometry_hyp, hc₀, h_last_obtain⟩ :=
    main_existence_theorem_main_sieve_estimate_2 hN (p := (P : ℕ)) (n := sc.n) h_beta_sq_le_lo h_one_le_lo_cubed hrn le_rfl complex_structure_sq i
  have rho_cont_diff : 1 ≤ total_step_count β r := by unfold total_step_count; have := hN.h_r_ge_one_2; omega
  have hρ : (0 : ℝ) < (total_step_count β r : ℝ) := by exact_mod_cast rho_cont_diff
  have a_not_mem_w : 0 < scaled_height h := by unfold scaled_height; have := hN.h_pos; positivity
  have complexification_tensor_lift : L.a = scaled_product_as_nonneg_real h β r * ((total_step_count β r : ℕ) : ℝ≥0)⁻¹ := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, scaled_product_as_nonneg_real,
      Real.coe_toNNReal _ (mul_nonneg a_not_mem_w.le hρ.le), h_analytic_on_ball]
    field_simp
  have h_div_le_one_2 : ((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    unfold scaled_product_as_nonneg_real
    exact (Real.toNNReal_pos.2 (mul_pos a_not_mem_w hρ)).ne'
  let N : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v : Fin 3 => option_int_type.mk_word (P : ℕ) (some (three_point_finset v))
  let ℓ : OnePoint (ZMod (P : ℕ)) → option_int_type := fun u =>
    if hu : ∃ v : Fin 3, option_int_type.mk_word (P : ℕ) (some (three_point_finset v)) = u then some (three_point_finset hu.choose)
    else (surj_zmod_to (P : ℕ) u).choose
  have hℓ : ∀ u, (ℓ u).mk_word (P : ℕ) = u := by
    intro u
    simp only [ℓ]
    split_ifs with hu
    · exact hu.choose_spec
    · exact (surj_zmod_to (P : ℕ) u).choose_spec
  have hNcard : N.card = 3 := by
    simp only [N]
    rw [Finset.card_image_of_injective _ (injective_on_fin3 h_card_bound_8)]
    simp
  have h_all_satisfy_2 : all_satisfy_predicate sc.n (is_rat_approximation_projection_norm_quasirandom_bounds.weight_function_linear (ceiling_step_count β r) L.b L.c) := fun l =>
    monotone_torsion_free_submodule_injectivity (is_rat_approximation_projection_norm_quasirandom_bounds.binomial_matrix_interpolation_properties.interpolation_preserves_property_binomial_matrix_interpolation_properties L.valuation_growth_b L.truncated_sequence_prop l) (by rw [log_ratio_nonneg_2]; exact hrn)
  have h_all_satisfy_3 : all_satisfy_predicate sc.n ((L.a : ℝ≥0) • is_rat_approximation_projection_norm_quasirandom_bounds.weight_function_linear (ceiling_step_count β r) L.b L.c) := fun l =>
    is_rat_approximation_projection_norm_quasirandom_bounds.binomial_matrix_interpolation_properties.scalar_mult_preserves_condition_scalar_mult_equiv_constructions (h_all_satisfy_2 l) L.a
  have h_prop_analytic : ∀ E : product_finite_type → Unit × Fin (ceiling_step_count β r + 1) → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable E →
      uniform_random_variable fun o l => E o ((), l) :=
    fun E hE => hE.comp (entropy_decomposition_determinant.probabilistic_independence_bounds.equiv_is_valid (unit_prod_equiv ((P : ℕ) ^ sc.n) (ceiling_step_count β r)))
  have last_component_7 : ∀ E : product_finite_type → Unit × Fin (ceiling_step_count β r + 1) → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable E →
      scaled_vandermonde_construction h η β r k₀ w sc.n i P E = (((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r)⁻¹ •
        lattice_approximation_constructions.convolution_mixture (w.sys P h_card_bound_8) L (ceiling_step_count β r) N ℓ (fun _ => 0) (fun o l => E o ((), l)) (some 0) := by
    intro E hE
    have one_point_weighted_sum_probabilistic_independence_bounds := h_prop_analytic E hE
    have existence_special_eigenvector : sieve_equidistribution.projective_point_mod_p_sieve_equidistribution (P : ℕ) (0, 1) = option_int_type.mk_word (P : ℕ) (some 0) := by
      simp [sieve_equidistribution.projective_point_mod_p_sieve_equidistribution, option_int_type.mk_word]
    unfold scaled_vandermonde_construction lattice_approximation_constructions.convolution_mixture
    rw [existence_special_eigenvector]
    refine congrArg (HSMul.hSMul ((((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r)⁻¹)) ?_
    refine dense_module_embedding.sum_congr_fun _ (fun u hu => ?_) _
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
    have hex : ∃ v' : Fin 3, option_int_type.mk_word (P : ℕ) (some (three_point_finset v')) = option_int_type.mk_word (P : ℕ) (some (three_point_finset v)) :=
      ⟨v, rfl⟩
    have h_split_eval_ne_zero : ℓ (option_int_type.mk_word (P : ℕ) (some (three_point_finset v))) = some (three_point_finset hex.choose) := dif_pos hex
    simp only [sieve_equidistribution.one_point_weighted_sum_sieve_equidistribution, normed_smul_metric_space.op_zero_right]
    rw [dif_pos hex, h_split_eval_ne_zero, linear_in_first_arg (w.sys P h_card_bound_8) h_all_satisfy_2 L.a one_point_weighted_sum_probabilistic_independence_bounds, sys_eq P h_card_bound_8, multilinear_eval_rewrite hN.h_r_ge_one_2,
      ← h_good_structure_bound, ← hLc, complexification_tensor_lift]
  have key : ∀ involution_properties : mono_data (ceiling_step_count β r), all_satisfy_predicate sc.n involution_properties →
      (∀ l j μ, μ ∈ lattice_approximation_constructions.large_mu_set L.a → lattice_approximation_constructions.tensor_entry_construction (ceiling_step_count β r) L.a L.b L.c l j μ ≤ involution_properties l j μ) →
      (∀ l j μ, μ ∉ lattice_approximation_constructions.large_mu_set L.a → involution_properties l j μ = involution_properties 0 j μ) →
      (∀ j μ, μ ∉ lattice_approximation_constructions.large_mu_set L.a → j < L.integral_closure_level_bounds → L.c 0 μ ≠ 0 →
        3 * (L.a : ℝ) * ((2 * r : ℝ) + ceiling_step_count β r / 2) + μ * ceiling_step_count β r / 2 ≤ involution_properties 0 j μ) →
      ∀ E E' : product_finite_type → Unit × Fin (ceiling_step_count β r + 1) → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable (shifted_pair E E') →
        dist (scaled_vandermonde_construction h η β r k₀ w sc.n i P (fun ω => E ω + E' ω) ⊞₂
            (((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r)⁻¹ • cone_family_by_option_int (w.sys P h_card_bound_8) sc.n involution_properties (fun o l => E' o ((), l)) (some 0))
          (scaled_vandermonde_construction h η β r k₀ w sc.n i P E ⊞₂
            (((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r)⁻¹ • cone_family_by_option_int (w.sys P h_card_bound_8) sc.n involution_properties (fun o l => E' o ((), l)) (some 0)) ≤
          zmod_equidistribution_main.sieve_decay_power sc 1 := by
    intro involution_properties h_involution_2 hhi hcst ideal_restriction_norm_bound E E' h_idempotent
    rw [last_component_7 _ (independent_family_measure.indep_fst (convex_finset_sum_and_digit_independence.pairwise_indep_sum h_idempotent)), last_component_7 _ (independent_family_measure.indep_fst h_idempotent),
      ← normed_smul_metric_space.smul_dist_add, ← normed_smul_metric_space.smul_dist_add, normed_smul_metric_space.dist_smul_nnreal, dist_comm]
    have h_transform_inv_cancel : uniform_random_variable fun ω => ((fun l => E ω ((), l)), (fun l => E' ω ((), l))) :=
      convex_finset_sum_and_digit_independence.approximation_mapsto_under_morphisms h_idempotent (entropy_decomposition_determinant.probabilistic_independence_bounds.equiv_is_valid (unit_prod_equiv _ _))
        (entropy_decomposition_determinant.probabilistic_independence_bounds.equiv_is_valid (unit_prod_equiv _ _))
    have add_order_eq_n := lattice_approximation_constructions.shifted_lattice_point_distance_bound (w.sys P h_card_bound_8) w.rational_linear_map_integrality sc.n_at_least_one h_card_bound_8 h_aeval_in_p_2 L hNcard ℓ hℓ h_transform_inv_cancel h_last_component_15 h_involution_2 hhi hcst
      hc₀ ideal_restriction_norm_bound (some 0)
    calc _ ≤ (((((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r)⁻¹ : ℝ≥0) : ℝ) * (2 * √(lattice_approximation_constructions.log_bound_expression_lattice_approximation_constructions (P : ℕ) (ceiling_step_count β r) sc.n)) :=
          mul_le_mul_of_nonneg_left add_order_eq_n (NNReal.coe_nonneg _)
      _ ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := h_sum_bound_3
  have h_equiv_up : Eqv (scaled_vandermonde_construction h η β r k₀ w sc.n i P) := by
    intro g E hE
    rw [last_component_7 E hE, last_component_7 _ (hE.loc_action g), smul_comm g]
    refine congrArg (HSMul.hSMul ((((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r)⁻¹)) ?_
    unfold lattice_approximation_constructions.convolution_mixture
    rw [sum_map_equivariance]
    refine dense_module_embedding.sum_congr_fun _ (fun u _ => ?_) _
    simp only [normed_smul_metric_space.op_zero_right]
    exact scalar_smul_congruence (w.sys P h_card_bound_8) h_all_satisfy_3 g (h_prop_analytic E hE) (ℓ u)
  have h_reindex : additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n (indicator_matrix_to_function h η r k₀) := by
    unfold indicator_matrix_to_function
    refine monotone_torsion_free_submodule_injectivity (grid_function_type.S_is (k₀ := k₀) (k₁ := log_two_over_eta_ceil η) ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hjk => ?_⟩ h η) hrn
    · intro a b hab
      dsimp only
      split_ifs with hb ha
      · exact le_rfl
      · exact absurd ⟨lt_of_le_of_lt hab hb.1, hb.2⟩ ha
      · simp
      · exact le_rfl
    · split_ifs <;> simp
    · exact if_neg fun hh => absurd hh.1 (not_lt.2 hj)
    · split_ifs at hjk with hh
      · exact hh.2
      · exact absurd rfl hjk
  have hle : ∀ l j μ, upper_bound_function_main_sieve_estimate h η β r k₀ i l j μ ≤
      ((((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r) • fun _ : Fin (ceiling_step_count β r + 1) => indicator_matrix_to_function h η r k₀) l j μ := by
    intro l j μ
    simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using exponential_interval_weight_bounds.weight_bound_by_three_times_product hN i l j μ
  refine ⟨?_, ?_, h_equiv_up, fun E hE => h_equiv_up.span_implies hE⟩
  · intro E E' h_idempotent
    simp only [sys_eq P h_card_bound_8]
    exact key _ m_eq_n_mul_two_t hypothesis_component combined_geometry_hyp h_last_obtain E E' h_idempotent
  · intro E E' h_idempotent
    have hZ' := h_prop_analytic E' (independent_family_measure.pair_independent_snd h_idempotent)
    have h_log_height : sieve_equidistribution.conditional_main_term (w := w) P sc.n (fun _ : Unit => fun _ => indicator_matrix_to_function h η r k₀) E' (some 0) =
        (((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r)⁻¹ • cone_family_by_option_int (w.sys P h_card_bound_8) sc.n
          ((((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r) • fun _ : Fin (ceiling_step_count β r + 1) => indicator_matrix_to_function h η r k₀)
          (fun o l => E' o ((), l)) (some 0) := by
      rw [sys_eq P h_card_bound_8, linear_in_first_arg (w.sys P h_card_bound_8) (fun _ => h_reindex) _ hZ', smul_smul, inv_mul_cancel₀ h_div_le_one_2,
        one_smul]
    simp only [h_log_height]
    exact key _ (fun l => is_rat_approximation_projection_norm_quasirandom_bounds.binomial_matrix_interpolation_properties.scalar_mult_preserves_condition_scalar_mult_equiv_constructions h_reindex _)
      (fun l j μ hμ => (hypothesis_component l j μ hμ).trans (hle l j μ)) (fun _ _ _ _ => rfl)
      (fun j μ hμ hj hc => (h_last_obtain j μ hμ hj hc).trans (NNReal.coe_le_coe.2 (hle 0 j μ))) E E' h_idempotent

end spectral_character_approximation.main_sieve_estimate.main_approximation_existence
