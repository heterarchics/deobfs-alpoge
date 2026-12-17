module

public import Proofs.box_approximation_construction
public import Proofs.sieve_hypothesis_bundle
public import Proofs.tensor_solution_construction
import Proofs.sieving_existence
import Proofs.lattice_point_distance
import Proofs.cone_eval_mod_p
import Proofs.binomial_interpolation_bounds
import Proofs.step_function_evaluation
import Proofs.cone_decomposition_validity
import Proofs.independent_family_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.torsion_free_submodule_injectivity

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate spectral_character_approximation.main_sieve_estimate.main_approximation_existence spectral_character_approximation.lattice_approximation_constructions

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
  have hpos : (((ceiling_step_count β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  simp only [sieve_equidistribution.scaled_weight_family, matrix_to_function_main_approximation_existence, weighted_average_matrix_entry, grid_function_type.iterative_join, is_rat_approximation_projection_norm_quasirandom_bounds.weight_function_linear, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · field_simp
  · simp

private theorem monotone_torsion_free_submodule_injectivity {m n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop m b) (hmn : m ≤ n) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun k hk => hb.2.2.2 k (le_trans hmn hk)⟩

theorem main_existence_bound_torsion_free_submodule_injectivity : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ, ∃ (h7 : 7 ≤ (P : ℕ)) (L : tensor_parameter_structure (P : ℕ) sc.n) (B : Set ℝ)
      (N : Finset (OnePoint (ZMod (P : ℕ)))) (ℓ : OnePoint (ZMod (P : ℕ)) → option_int_type) (s : option_int_type),
      1 ≤ sc.n ∧ ceiling_step_count β r < (P : ℕ) ∧ N.card = 3 ∧ (∀ v, (ℓ v).mk_word (P : ℕ) = v) ∧ measurable_set_condition_lattice_approximation_constructions L B ∧
      ∀ E : product_finite_type → Unit × Fin (ceiling_step_count β r + 1) → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable E →
        scaled_vandermonde_construction h η β r k₀ w sc.n i P E = (((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r)⁻¹ •
          convolution_mixture (w.sys P h7) L (ceiling_step_count β r) N ℓ (fun _ => 0) (fun o l => E o ((), l)) s := by
  classical
  obtain ⟨c, hc⟩ := sieving_existence_2.sieving_existence
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ inst1 inst2 k₀ Θ z lo U h_real_value US zc hN quadratic_fourier_bound P hP i
  obtain ⟨h_beta_sq_le_lo, h_one_le_lo_cubed, complex_structure_sq, h_aeval_in_p_2, -⟩ := hc hN quadratic_fourier_bound P hP
  have h_card_bound_8 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  haveI : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hrn : r ≤ sc.n := quadratic_fourier_bound.r_le
  obtain ⟨L, h_analytic_on_ball, -, log_ratio_nonneg_2, h_good_structure_bound, hLc, h_last_component_15, -⟩ :=
    main_existence_theorem_main_sieve_estimate_2 hN (p := (P : ℕ)) (n := sc.n) h_beta_sq_le_lo h_one_le_lo_cubed hrn le_rfl complex_structure_sq i
  have rho_cont_diff : 1 ≤ total_step_count β r := by unfold total_step_count; have := hN.h_r_ge_one_2; omega
  have hρ : (0 : ℝ) < (total_step_count β r : ℝ) := by exact_mod_cast rho_cont_diff
  have a_not_mem_w : 0 < scaled_height h := by unfold scaled_height; have := hN.h_pos; positivity
  have complexification_tensor_lift : L.a = scaled_product_as_nonneg_real h β r * ((total_step_count β r : ℕ) : ℝ≥0)⁻¹ := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, scaled_product_as_nonneg_real,
      Real.coe_toNNReal _ (mul_nonneg a_not_mem_w.le hρ.le), h_analytic_on_ball]
    field_simp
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
  refine ⟨h_card_bound_8, L, exponential_interval_set h η k₀, N, ℓ, some 0, sc.n_at_least_one, h_aeval_in_p_2, hNcard, hℓ, h_last_component_15, fun E hE => ?_⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun o l => E o ((), l) :=
    hE.comp (entropy_decomposition_determinant.probabilistic_independence_bounds.equiv_is_valid (Equiv.arrowCongr (Equiv.punitProd (Fin (ceiling_step_count β r + 1))) (Equiv.refl _)))
  have existence_special_eigenvector : sieve_equidistribution.projective_point_mod_p_sieve_equidistribution (P : ℕ) (0, 1) = option_int_type.mk_word (P : ℕ) (some 0) := by
    simp [sieve_equidistribution.projective_point_mod_p_sieve_equidistribution, option_int_type.mk_word]
  unfold scaled_vandermonde_construction lattice_approximation_constructions.convolution_mixture
  rw [existence_special_eigenvector]
  refine congrArg (fun x => (((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r)⁻¹ • x) ?_
  refine dense_module_embedding.sum_congr_fun _ (fun u hu => ?_) _
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
  have hex : ∃ v' : Fin 3, option_int_type.mk_word (P : ℕ) (some (three_point_finset v')) = option_int_type.mk_word (P : ℕ) (some (three_point_finset v)) :=
    ⟨v, rfl⟩
  have h_split_eval_ne_zero : ℓ (option_int_type.mk_word (P : ℕ) (some (three_point_finset v))) = some (three_point_finset hex.choose) := dif_pos hex
  simp only [sieve_equidistribution.one_point_weighted_sum_sieve_equidistribution, normed_smul_metric_space.op_zero_right]
  rw [dif_pos hex, h_split_eval_ne_zero, linear_in_first_arg (w.sys P h_card_bound_8) h_all_satisfy_2 L.a one_point_weighted_sum_probabilistic_independence_bounds, sys_eq P h_card_bound_8, multilinear_eval_rewrite hN.h_r_ge_one_2,
    ← h_good_structure_bound, ← hLc, complexification_tensor_lift]

end spectral_character_approximation.main_sieve_estimate.torsion_free_submodule_injectivity
