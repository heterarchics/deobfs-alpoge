module

public import Proofs.sieve_truncated_sequence
public import Proofs.upper_triangular_shear
public import Proofs.step_function_transforms
public import Proofs.truncation_ergodic_convergence
public import Proofs.height_volume_scaling
public import Proofs.martingale_eval_projection
public import Proofs.matrix_map_submodule_elimination
public import Proofs.padic_matrix_height_bounds
public import Proofs.padic_relative_measure
public import Proofs.step_function_measure_bounds
public import Proofs.step_val_injectivity

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

variable {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes)

def basis_to_module_map (𝔟 : integral_element_structure A.M) : compatible_family_truncated_gauge_approximation (A.res P).M := fun e => A.red P (𝔟.b e)

theorem restrict_basis_is_basis (𝔟 : integral_element_structure A.M) : (basis_to_module_map P 𝔟).is_stable_under_polynomials := by
  intro α β e
  have hcast : ∀ (R : Type) [CommRing R] (a b : ℤ), matrix_map_int_to_ring R (bidiagonal_matrix a b e) = bidiagonal_matrix (a : R) (b : R) e := by
    intro R _ a b
    ext i j
    simp only [matrix_map_int_to_ring, Matrix.map_apply, bidiagonal_matrix]
    split_ifs <;> simp
  have key : ∀ a b : ℤ,
      (A.red P (𝔟.b e)).map (bidiagonal_matrix (a : algebraic_closure_zmod P) (b : algebraic_closure_zmod P) e) ≤ A.red P (𝔟.b (e + 1)) := by
    intro a b
    have h1 := (A.image_map_matrix_compatibility P (bidiagonal_matrix a b e) (𝔟.b e)).1
    rw [hcast] at h1
    refine h1.trans ((A.red P).monotone ?_)
    rw [hcast]
    exact 𝔟.sat.mul _ _ e
  have hsplit : bidiagonal_matrix α β e = α • bidiagonal_matrix (1 : algebraic_closure_zmod P) 0 e + β • bidiagonal_matrix (0 : algebraic_closure_zmod P) 1 e := by
    ext i j
    simp only [bidiagonal_matrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  show (A.red P (𝔟.b e)).map (bidiagonal_matrix α β e) ≤ A.red P (𝔟.b (e + 1))
  rw [hsplit]
  refine (padic_matrix_height_bounds.submodule_map_add_subadditive _ _ _).trans (sup_le ?_ ?_)
  · refine (matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_le _ _ _).trans ?_
    simpa using key 1 0
  · refine (matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_le _ _ _).trans ?_
    simpa using key 0 1

def restrict_basis (𝔟 : integral_element_structure A.M) : integral_element_structure (A.res P).M := integral_element_structure.gen (basis_to_module_map P 𝔟) (restrict_basis_is_basis P 𝔟)

theorem basis_map_norm_bound {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {a : compatible_family_truncated_gauge_approximation M} (h : a.is_stable_under_polynomials) {ρ : ℝ}
    (hlg : ∀ e : ℕ, finite_strict_complete_distance.theta_log_map (a e) ≤ e * ρ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    finite_strict_complete_distance.theta_log_map (M := M) ((a e).map (row_vector_from_pair p e)) ≤ ρ := by
  set L := finite_strict_complete_distance.theta_log_map (M := M) ((a e).map (row_vector_from_pair p e))
  have step : ∀ j : ℕ, finite_strict_complete_distance.theta_log_map (a (e + j)) + L ≤ finite_strict_complete_distance.theta_log_map (a (e + j + 1)) := by
    intro j
    have h1 := linear_product_factorization_valuations.decomposition_linear_product_factorization_valuations (M := M) hp (a (e + j + 1))
    have h2 : a (e + j) ≤ (a (e + j + 1)).preimage_2 (bidiagonal_matrix p.2 (-p.1) (e + j)) :=
      matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 (h _ _ _)
    have h3 : (a e).map (row_vector_from_pair p e) ≤ (a (e + j + 1)).map (row_vector_from_pair p (e + j + 1)) :=
      linear_product_factorization_valuations.evaluation_mono h hp (by omega)
    have h4 := finite_strict_complete_distance.rank_monotone_in_naturals h2
    have h5 := finite_strict_complete_distance.rank_monotone_in_naturals h3
    linarith
  have ind : ∀ j : ℕ, j * L + finite_strict_complete_distance.theta_log_map (a e) ≤ finite_strict_complete_distance.theta_log_map (a (e + j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := step j
      have h' : finite_strict_complete_distance.theta_log_map (a (e + (j + 1))) = finite_strict_complete_distance.theta_log_map (a (e + j + 1)) := rfl
      push_cast
      linarith
  have hj : ∀ j : ℕ, (j : ℝ) * L ≤ (e + j) * ρ := by
    intro j
    have := ind j
    have := hlg (e + j)
    have := finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule (a e)
    push_cast at *
    linarith
  by_contra hc
  push_neg at hc
  obtain ⟨j, hj'⟩ := exists_nat_gt ((e * ρ) / (L - ρ))
  have hpos : 0 < L - ρ := by linarith
  have := hj j
  rw [div_lt_iff₀ hpos] at hj'
  nlinarith

theorem restrict_basis_properties {𝔟 : integral_element_structure A.M} (h : 𝔟.bdd_above_condition) :
    (restrict_basis P 𝔟).bdd_above_condition ∧ (restrict_basis P 𝔟).rank_in_subset = 𝔟.rank_in_subset ∧ (restrict_basis P 𝔟).digit_weighted_with_piecewise_gamma ≤ 𝔟.digit_weighted_with_piecewise_gamma ∧
      ∀ e, basis_to_module_map P 𝔟 e ≤ (restrict_basis P 𝔟).b e := by
  have h0 : finite_strict_complete_distance.theta_log_map (𝔟.b 0) = 0 := linear_product_factorization_valuations.size_zero_submodule_is_zero _
  have hle : ∀ e : ℕ, finite_strict_complete_distance.theta_log_map (basis_to_module_map P 𝔟 e) ≤ e * 𝔟.rank_in_subset := by
    intro e
    have := 𝔟.monotone_e_step_size_minus_norm_b (Nat.zero_le e)
    simp only [basis_to_module_map, A.preserves_lattice_configuration_box_element]
    simp only [Nat.cast_zero, zero_mul, h0] at this
    linarith
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ s e, finite_strict_complete_distance.theta_log_map (M := (A.res P).M) ((basis_to_module_map P 𝔟 e).map (row_vector_from_pair (scaled_y0 s) e)) ≤ 𝔟.rank_in_subset :=
    fun s e => basis_map_norm_bound (restrict_basis_is_basis P 𝔟) hle (one_point_coord_nonzero s) e
  have hlg : ∀ e : ℕ, e * 𝔟.rank_in_subset - 𝔟.digit_weighted_with_piecewise_gamma ≤ finite_strict_complete_distance.theta_log_map (basis_to_module_map P 𝔟 e) := by
    intro e
    simp only [basis_to_module_map, A.preserves_lattice_configuration_box_element]
    have := le_ciSup h e
    unfold integral_element_structure.digit_weighted_with_piecewise_gamma
    linarith
  obtain ⟨h1, h2, h3, h4, -⟩ := integral_element_structure.gen_properties_prime_ideal_variety_degree (restrict_basis_is_basis P 𝔟) 𝔟.rank_in_subset 𝔟.digit_weighted_with_piecewise_gamma homogeneous_form_eval_diophantine_approximation_main_2 hlg
  exact ⟨h1, h2, h3, h4⟩

theorem restrict_basis_monotone {𝔟 approx_extension : integral_element_structure A.M} (h : 𝔟 ≤ approx_extension) : restrict_basis P 𝔟 ≤ restrict_basis P approx_extension := by
  rw [integral_element_structure.le_iff_forall_b_le]
  intro e
  show (basis_to_module_map P 𝔟).polynomial_closure_of_family e ≤ (basis_to_module_map P approx_extension).polynomial_closure_of_family e
  rw [linear_product_factorization_valuations.ideal_col_rank_sup_formula, linear_product_factorization_valuations.ideal_col_rank_sup_formula]
  refine iSup_mono fun x => ?_
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ ((A.red P).monotone (integral_element_structure.le_iff_forall_b_le.1 h _))

theorem restrict_basis_eval_monotone (p : algebraic_closure_zmod P × algebraic_closure_zmod P) : Monotone fun 𝔟 : integral_element_structure A.M => (restrict_basis P 𝔟).box_sum_over_finite_set p :=
  fun _ _ h => integral_element_structure.monotone_in_height_filtration_winding_number_lattice (restrict_basis_monotone P h) p

theorem restrict_top_basis_eval_is_top {p : algebraic_closure_zmod P × algebraic_closure_zmod P} (hp : p ≠ 0) :
    (restrict_basis P (integral_element_structure.const (⊤ : A.M.Sub Unit))).box_sum_over_finite_set p = ⊤ := by
  obtain ⟨-, hrk, -, -⟩ := restrict_basis_properties P (integral_element_structure.const_satisfies_with_zero_limit (⊤ : A.M.Sub Unit)).1
  apply cocycle_rotation_degree_bounds.eq_of_le_and_rank_le_cocycle_rotation_degree_bounds le_top
  rw [(restrict_basis P _).norm_of_eq_step_size hp, hrk, integral_element_structure.const_step_size_eq_norm_S, ← A.preserves_lattice_configuration_box_element P (⊤ : A.M.Sub Unit), matroid_structure_entropy_decomposition_determinant_3.red_top_is_top_ring_hom_reduction_properties]

theorem restrict_bot_basis_eval_is_bot (p : algebraic_closure_zmod P × algebraic_closure_zmod P) : (restrict_basis P (integral_element_structure.const (⊥ : A.M.Sub Unit))).box_sum_over_finite_set p = ⊥ := by
  obtain ⟨-, hrk, -, -⟩ := restrict_basis_properties P (integral_element_structure.const_satisfies_with_zero_limit (⊥ : A.M.Sub Unit)).1
  rw [integral_element_structure.const_step_size_eq_norm_S, finite_strict_complete_distance.rank_bot_zero] at hrk
  have hb : ∀ e, (restrict_basis P (integral_element_structure.const (⊥ : A.M.Sub Unit))).b e = ⊥ := by
    intro e
    have := (restrict_basis P (integral_element_structure.const (⊥ : A.M.Sub Unit))).monotone_e_step_size_minus_norm_b (Nat.zero_le e)
    have h0 := linear_product_factorization_valuations.size_zero_submodule_is_zero (M := (A.res P).M) ((restrict_basis P (integral_element_structure.const (⊥ : A.M.Sub Unit))).b 0)
    simp only [Nat.cast_zero, zero_mul, h0, hrk, mul_zero] at this
    exact (cocycle_rotation_degree_bounds.eq_of_le_and_rank_le_cocycle_rotation_degree_bounds bot_le (by rw [finite_strict_complete_distance.rank_bot_zero]; linarith)).symm
  simp [integral_element_structure.box_sum_over_finite_set, hb]

open Classical in
def filtration_from_basis (c : step_function_structure_matrix_step_filtration_foundations A.M) (p : algebraic_closure_zmod P × algebraic_closure_zmod P) : (A.res P).M.F :=
  if hp : p ≠ 0 then (c.monotone_map_preserves_step _ (restrict_basis_eval_monotone P p) (restrict_top_basis_eval_is_top P hp) (restrict_bot_basis_eval_is_bot P p)).to_module_map else 0

theorem step_eval_commute_additive_combinatorics_sieve (c : step_function_structure_matrix_step_filtration_foundations A.M) {p : algebraic_closure_zmod P × algebraic_closure_zmod P} (hp : p ≠ 0) (a : ℝ) :
    (filtration_from_basis P c p).step a = (restrict_basis P (c.step a)).box_sum_over_finite_set p := by
  simp [filtration_from_basis, hp]

theorem z_function_equality (c : step_function_structure_matrix_step_filtration_foundations A.M) {p : algebraic_closure_zmod P × algebraic_closure_zmod P} (hp : p ≠ 0) {p' : ℚ × ℚ} (hp' : p' ≠ 0) :
    (filtration_from_basis P c p).measure_m_equals_opaque_constant = (c.box_sum_over_finite_set p').measure_m_equals_opaque_constant := by
  apply step_val_determines_state
  intro a
  rw [step_eval_commute_additive_combinatorics_sieve P c hp a, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold, (restrict_basis P _).norm_of_eq_step_size hp,
    (restrict_basis_properties P (c.deg a)).2.1, show (c.box_sum_over_finite_set p').step a = (c.step a).box_sum_over_finite_set p' from step_function_props.step_eval_eq _ a,
    (c.step a).norm_of_eq_step_size hp']

end additive_combinatorics_sieve
