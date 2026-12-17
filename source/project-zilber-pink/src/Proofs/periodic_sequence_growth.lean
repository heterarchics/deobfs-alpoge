module
public import Proofs.basis_change_generator
public import Proofs.rank_filtration_monotone
public import Proofs.pi_map_submodule_rank
public import Proofs.linear_factor_splits
public import Proofs.bidiagonal_valuation_decomp
public import Proofs.trunc_coeff_matrix
public import Proofs.submodule_matrix_rank_properties

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

section valuation_linear_combination_transcendence
open Polynomial

theorem one_point_map_nonzero_field_valuation_galois_3 {K : Type} [Field K] (s : OnePoint K) : scaled_y0 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [scaled_y0]
  | coe a => simp [scaled_y0]

theorem linear_polynomial_coefficient_identity {K : Type} [Field K] (α β : K) (n : ℕ) :
    poly_coeff_matrix_matrix_step_filtration_foundations (C α * X + C β) n (n + 1) = bidiagonal_matrix α β n := by
  ext i j
  simp only [poly_coeff_matrix_matrix_step_filtration_foundations, bidiagonal_matrix, add_mul, mul_assoc, ← pow_succ', coeff_add, coeff_C_mul, coeff_X_pow,
    mul_ite, mul_one, mul_zero]

theorem truncation_cone_approximation.periodic_sequence_product_shift {K : Type} [Field K] {N : finite_strict_complete_distance.{0} K} {a : compatible_family_truncated_gauge_approximation N} (h : a.truncation_cone_approximation) :
    ∀ (m : ℕ) (l : Fin m → K × K), (∀ i, l i ≠ 0) → ∀ e : ℕ,
      (a (e + m)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (∏ i, (C (l i).1 * X + C (l i).2)) e (e + m)) = a e := by
  intro m
  induction m with
  | zero =>
    intro l _ e
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    show (a e).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (1 : K[X]) e e) = a e
    rw [cocycle_rotation_degree_bounds.trunc_one_diag_eq_one, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection]
  | succ m ih =>
    intro l hl e
    have total_coeff_degree : (∏ i : Fin m, (C (l i.succ).1 * X + C (l i.succ).2)).natDegree + e ≤ e + m := by
      have := (linear_product_factorization_valuations.product_linear_splits (fun i : Fin m => l i.succ) fun i => hl _).splits_as_degree_bound
      omega
    rw [Fin.prod_univ_succ, ← cocycle_rotation_degree_bounds.trunc_mul_trunc_eq_trunc_product _ total_coeff_degree, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose]
    show ((a (e + m + 1)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (C (l 0).1 * X + C (l 0).2) (e + m) (e + m + 1))).preimage_2 _ = a e
    rw [linear_polynomial_coefficient_identity, h _ _ _ (hl 0)]
    exact ih _ (fun i => hl _) e

theorem truncation_cone_approximation.periodic_sequence_idempotent {K : Type} [Field K] {N : finite_strict_complete_distance.{0} K} {a : compatible_family_truncated_gauge_approximation N} (h : a.truncation_cone_approximation) : a.polynomial_closure_of_family = a := by
  funext e
  refine le_antisymm ?_ (linear_product_factorization_valuations.le_linear_product_factorization_valuations a e)
  exact iSup_le fun m => iSup_le fun l => iSup_le fun hl => (truncation_cone_approximation.periodic_sequence_product_shift h m l hl e).le


theorem growth_bound_under_linear_map {K : Type} [Field K] {N : finite_strict_complete_distance.{0} K} {a : compatible_family_truncated_gauge_approximation N} (h : a.is_stable_under_polynomials) {ρ : ℝ}
    (hlg : ∀ e : ℕ, finite_strict_complete_distance.theta_log_map (a e) ≤ e * ρ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    finite_strict_complete_distance.theta_log_map (M := N) ((a e).map (row_vector_from_pair p e)) ≤ ρ := by
  set L := finite_strict_complete_distance.theta_log_map (M := N) ((a e).map (row_vector_from_pair p e))
  have step : ∀ j : ℕ, finite_strict_complete_distance.theta_log_map (a (e + j)) + L ≤ finite_strict_complete_distance.theta_log_map (a (e + j + 1)) := by
    intro j
    have h1 := linear_product_factorization_valuations.decomposition_linear_product_factorization_valuations (M := N) hp (a (e + j + 1))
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
  rw [not_le] at hc
  obtain ⟨j, hj'⟩ := exists_nat_gt ((e * ρ) / (L - ρ))
  have hpos : 0 < L - ρ := by linarith
  have := hj j
  rw [div_lt_iff₀ hpos] at hj'
  nlinarith

end valuation_linear_combination_transcendence


namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

theorem red_of_bot_is_bot {κ : Type} [Fintype κ] : Z.red (⊥ : M.Sub κ) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt => ?_).symm
  have h := finite_strict_complete_distance.val_strictMono_x hlt
  rw [Z.preserves_lattice_configuration_box_element, finite_strict_complete_distance.rank_bot_zero, finite_strict_complete_distance.rank_bot_zero] at h
  exact lt_irrefl _ h

theorem red_map_le_map_red {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ') :
    Z.red (S.preimage_2 (toF t)) ≤ (Z.red S).preimage_2 (t.map ι) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 ((Z.image_map_matrix_compatibility t _).trans (Z.red.monotone (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.2 le_rfl)))

theorem red_of_iInf_eq_iInf_red {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    Z.red (singletons_iInf U) = singletons_iInf fun j => Z.red (U j) := by
  classical
  have hle : Z.red (singletons_iInf U) ≤ singletons_iInf fun j => Z.red (U j) := by
    refine le_iInf fun j => ?_
    let t : Matrix Unit J O := Matrix.of fun _ i => if i = j then 1 else 0
    have ht : toF t = (fun (_ : Unit) i => if i = j then (1 : 𝔽) else 0) := by
      ext _ i; simp only [t, toF, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
    have ht' : t.map ι = (fun (_ : Unit) i => if i = j then (1 : algebraic_closure_zmod P) else 0) := by
      ext _ i; simp only [t, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
    refine (Z.red.monotone (iInf_le _ j)).trans ?_
    have := Z.red_map_le_map_red t (U j)
    rw [ht, ht'] at this
    exact this
  refine cocycle_rotation_degree_bounds.eq_of_le_and_rank_le_cocycle_rotation_degree_bounds hle (le_of_eq ?_)
  rw [Z.preserves_lattice_configuration_box_element, card_pi_unit_eq_sum, card_pi_unit_eq_sum]
  exact Finset.sum_congr rfl fun j _ => Z.preserves_lattice_configuration_box_element _

theorem restrict_basis_properties {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) :
    (Z.restrict_basis 𝔟).bdd_above_condition ∧ (Z.restrict_basis 𝔟).rank_in_subset = 𝔟.rank_in_subset ∧ (Z.restrict_basis 𝔟).digit_weighted_with_piecewise_gamma ≤ 𝔟.digit_weighted_with_piecewise_gamma ∧
      ∀ e, Z.basis_to_module_map 𝔟 e ≤ (Z.restrict_basis 𝔟).b e := by
  have h0 : finite_strict_complete_distance.theta_log_map (𝔟.b 0) = 0 := linear_product_factorization_valuations.size_zero_submodule_is_zero _
  have hle : ∀ e : ℕ, finite_strict_complete_distance.theta_log_map (Z.basis_to_module_map 𝔟 e) ≤ e * 𝔟.rank_in_subset := by
    intro e
    have := 𝔟.monotone_e_step_size_minus_norm_b (Nat.zero_le e)
    simp only [basis_to_module_map, Z.preserves_lattice_configuration_box_element]
    simp only [Nat.cast_zero, zero_mul, h0] at this
    linarith
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ s e, finite_strict_complete_distance.theta_log_map (M := R) ((Z.basis_to_module_map 𝔟 e).map (row_vector_from_pair (scaled_y0 s) e)) ≤ 𝔟.rank_in_subset :=
    fun s e => growth_bound_under_linear_map (Z.restrict_basis_is_basis 𝔟) hle (one_point_map_nonzero_field_valuation_galois_3 s) e
  have hlg : ∀ e : ℕ, e * 𝔟.rank_in_subset - 𝔟.digit_weighted_with_piecewise_gamma ≤ finite_strict_complete_distance.theta_log_map (Z.basis_to_module_map 𝔟 e) := by
    intro e
    simp only [basis_to_module_map, Z.preserves_lattice_configuration_box_element]
    have := le_ciSup h e
    unfold integral_element_structure.digit_weighted_with_piecewise_gamma
    linarith
  obtain ⟨h1, h2, h3, h4, -⟩ := integral_element_structure.gen_properties_prime_ideal_variety_degree (Z.restrict_basis_is_basis 𝔟) 𝔟.rank_in_subset 𝔟.digit_weighted_with_piecewise_gamma homogeneous_form_eval_diophantine_approximation_main_2 hlg
  exact ⟨h1, h2, h3, h4⟩

theorem restrict_basis_monotone {𝔟 approx_extension : integral_element_structure M} (h : 𝔟 ≤ approx_extension) : Z.restrict_basis 𝔟 ≤ Z.restrict_basis approx_extension := by
  rw [integral_element_structure.le_iff_forall_b_le]
  intro e
  show (Z.basis_to_module_map 𝔟).polynomial_closure_of_family e ≤ (Z.basis_to_module_map approx_extension).polynomial_closure_of_family e
  rw [linear_product_factorization_valuations.ideal_col_rank_sup_formula, linear_product_factorization_valuations.ideal_col_rank_sup_formula]
  refine iSup_mono fun x => ?_
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ (Z.red.monotone (integral_element_structure.le_iff_forall_b_le.1 h _))

theorem reduction_of_const_submodule (S : M.Sub Unit) : Z.restrict_basis (integral_element_structure.const S) = integral_element_structure.const (Z.red S) := by
  have weighted_monomial_function : Z.basis_to_module_map (integral_element_structure.const S) = (integral_element_structure.const (Z.red S)).b := by
    funext e
    exact Z.red_of_iInf_eq_iInf_red _
  apply integral_element_structure.ext
  show (Z.basis_to_module_map (integral_element_structure.const S)).polynomial_closure_of_family = _
  rw [weighted_monomial_function]
  exact truncation_cone_approximation.periodic_sequence_idempotent (integral_element_structure.const (Z.red S)).sat

end reduction_data_field_valuation_galois

end additive_combinatorics_sieve.Field
