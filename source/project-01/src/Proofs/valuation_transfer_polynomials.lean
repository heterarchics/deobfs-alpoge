import Mathlib
import Proofs.ten_var_poly_valuation
import Proofs.matrix_derivation_solution
import Proofs.log_height_bounds
import Proofs.homogeneous_substitution_inverse
import Proofs.adic_valuation_sum_bound
import Proofs.derivation_chain_rule_3
import Proofs.univariate_substitution_lifting
import Proofs.valuation_height_main_2
import Proofs.derivation_nonvanishing
import Proofs.iterated_derivative_eval
import Proofs.subunitary_factorization
import Proofs.place_wise_matrix_height
import Proofs.derivation_nonvanishing_valuation
import Proofs.matrix_property_instance
import Proofs.multivariate_degree_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.X.log_height_valuation_transfer

open MvPolynomial NumberField IsDedekindDomain elliptic_torsion_conjecture.G elliptic_torsion_conjecture.E

noncomputable section

theorem valuation_aeval_bound_log_height_valuation_transfer {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    {ι : Type} (x : ι → F) (hx : ∀ i, w.valuation F (x i) ≤ 1) (P : MvPolynomial ι ℤ) :
    w.valuation F (aeval x P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    have h := w.valuation_le_one (K := F) (a : 𝓞 F)
    exact_mod_cast h
  | add p r hp hr =>
    rw [map_add]
    exact (Valuation.map_add _ _ _).trans (max_le hp hr)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Valuation.map_mul]
    exact mul_le_one' hp (hx i)

theorem bind1_inverse_left_log_height_valuation_transfer (h_substitution_degree : substitution_degree_bounds) (j : Fin 10) (c : Fin 10 → ℕ) (P : ten_var_poly) :
    bind₁ (minus_endomorphism j c) (bind₁ (shear_map j c) P) = P :=
  (h_substitution_degree 10 j c (Finset.univ.sup c) (fun i => Finset.le_sup (Finset.mem_univ i)) P).2.2.2.2.2.1

theorem bind1_inverse_right_log_height_valuation_transfer (h_substitution_degree : substitution_degree_bounds) (j : Fin 10) (c : Fin 10 → ℕ) (P : ten_var_poly) :
    bind₁ (shear_map j c) (bind₁ (minus_endomorphism j c) P) = P :=
  (h_substitution_degree 10 j c (Finset.univ.sup c) (fun i => Finset.le_sup (Finset.mem_univ i)) P).2.2.2.2.1

theorem aeval_bind1_substitution_log_height_valuation_transfer (h_substitution_degree : substitution_degree_bounds) {R : Type} [CommRing R] (η : Fin 10 → R) (j : Fin 10)
    (c : Fin 10 → ℕ) (P : ten_var_poly) :
    aeval (fun i => aeval η (minus_endomorphism j c i)) (bind₁ (shear_map j c) P) = aeval η P := by
  have h := aeval_bind₁ η (minus_endomorphism j c) (bind₁ (shear_map j c) P)
  rw [bind1_inverse_left_log_height_valuation_transfer h_substitution_degree] at h
  exact h.symm

theorem aeval_bind1_composition {R : Type} [CommRing R] (η : Fin 10 → R) (j : Fin 10)
    (c : Fin 10 → ℕ) (P : ten_var_poly) :
    aeval η (bind₁ (minus_endomorphism j c) P) = aeval (fun i => aeval η (minus_endomorphism j c i)) P :=
  aeval_bind₁ η (minus_endomorphism j c) P

theorem transfer {F : Type} [Field F] [CharZero F] {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor]
    {z δ : ℕ} {ξ : Fin 10 → F} {m : Fin 10 → ten_var_poly} {η : Fin 10 → slash_automatic_continuation_factor} (hG : global_witt_condition z δ ξ m η)
    (P : ten_var_poly) (hP : aeval η P = 0) : aeval ξ P = 0 := by
  have h := hG.2.2.2.2.2.2 (MvPolynomial.map (algebraMap ℤ ℚ) P)
    (by rw [MvPolynomial.aeval_map_algebraMap]; exact hP)
  rwa [MvPolynomial.aeval_map_algebraMap] at h

theorem map_eval_aeval_commute_log_height_valuation_transfer {R : Type} [CommRing R] (η : Fin 10 → R) (N : Polynomial ten_var_poly) (u : ten_var_poly) :
    (N.map (ev η)).eval (aeval η u) = aeval η (N.eval u) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_hom (ev η) u

theorem homogeneous_form_expansion {R : Type} [CommRing R] (eigenvector_equation : Polynomial ten_var_poly) (η : Fin 10 → R) (U V : ten_var_poly) :
    homogeneous_eval_valuation_height_main eigenvector_equation η (aeval η U) (aeval η V) =
      aeval η (∑ n ∈ Finset.range (eigenvector_equation.natDegree + 1),
        eigenvector_equation.coeff n * U ^ n * V ^ (eigenvector_equation.natDegree - n)) := by
  simp [homogeneous_eval_valuation_height_main, ev, map_sum, map_mul, map_pow]

theorem valuation_bound_log_height_valuation_transfer {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (hy : ∀ i, w.valuation F (y i) ≤ 1) (hq : ∀ i, w.valuation F (q i) ≤ 1) :
    ∀ i, w.valuation F (append_five y q i) ≤ 1 := by
  have key : ∀ i : Fin (5 + 5), w.valuation F (Fin.append y q i) ≤ 1 := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hy j
    · rw [Fin.append_right]; exact hq j
  exact key

theorem coordinate_recovery {F : Type} [Field F] {δ : ℕ} {lam mu : Fin 10 → ten_var_poly} (hLP : inverse_polynomial_pair δ lam mu)
    (ξ x : Fin 10 → F) (is_homogeneous_5 : ∀ i, aeval ξ (lam i) = x i) : ∀ i, ξ i = aeval x (mu i) := by
  intro i
  have h := congrArg (aeval ξ) (hLP.2.2.1 i)
  rw [aeval_X, aeval_bind₁] at h
  rw [show (fun j => aeval ξ (lam j)) = x from funext is_homogeneous_5] at h
  exact h.symm

theorem lam_dominates_poly_in_t {F : Type} [Field F] (ξ x : Fin 10 → F) (lam : Fin 10 → ten_var_poly)
    (is_homogeneous_5 : ∀ i, aeval ξ (lam i) = x i) (P : ten_var_poly) : aeval ξ (bind₁ lam P) = aeval x P := by
  rw [aeval_bind₁, show (fun j => aeval ξ (lam j)) = x from funext is_homogeneous_5]

theorem aeval_equals_difference {F : Type} [Field F] (y q : Fin 5 → F) : aeval (append_five y q) discriminant_poly_second_half_variable = q 0 - y 0 := by
  simp only [discriminant_poly_second_half_variable, second_half_variable, first_half_variable, map_sub, aeval_X, append_five, Fin.append_left, Fin.append_right]

theorem as_bind1_aeval {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor] (lam : Fin 10 → ten_var_poly) (η : Fin 10 → slash_automatic_continuation_factor) :
    difference_of_lam_evaluations lam η = aeval η (bind₁ lam discriminant_poly_second_half_variable) := by
  simp [difference_of_lam_evaluations, evaluate_lam_second_half, evaluate_lam_first_half, discriminant_poly_second_half_variable, second_half_variable, first_half_variable]

theorem core_predicate_monotone {F : Type} [Field F] [NumberField F] (y : Fin 5 → F) (M M' : ℕ) (h : M ≤ M')
    (hL : Core.skew_product_data y M) : Core.skew_product_data y M' := by
  intro i hi
  obtain ⟨G, hG, total_coeff_degree, hD⟩ := hL i hi
  exact ⟨G, hG, total_coeff_degree.trans h, hD⟩

theorem vars_subset (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (shear_map j c i).vars ⊆ {i, j} := by
  unfold shear_map
  split_ifs
  · refine (vars_add_subset _ _).trans ?_
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · rw [vars_X] at h
      simp [Finset.mem_singleton.mp h]
    · have h2 := vars_mul (C (c i : ℤ)) (X j : ten_var_poly) h
      rw [vars_C, vars_X, Finset.empty_union] at h2
      simp [Finset.mem_singleton.mp h2]
  · intro a ha
    rw [vars_X] at ha
    simp [Finset.mem_singleton.mp ha]

theorem substitution_vars_subset_log_height_valuation_transfer (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (minus_endomorphism j c i).vars ⊆ {i, j} := by
  unfold minus_endomorphism
  split_ifs
  · intro a ha
    have hs : (X i - C (c i : ℤ) * X j : ten_var_poly).vars ⊆ (X i : ten_var_poly).vars ∪ (C (c i : ℤ) * X j : ten_var_poly).vars :=
      vars_sub_subset ..
    rcases Finset.mem_union.mp (hs ha) with h | h
    · rw [vars_X] at h
      simp [Finset.mem_singleton.mp h]
    · have h2 := vars_mul (C (c i : ℤ)) (X j : ten_var_poly) h
      rw [vars_C, vars_X, Finset.empty_union] at h2
      simp [Finset.mem_singleton.mp h2]
  · intro a ha
    rw [vars_X] at ha
    simp [Finset.mem_singleton.mp ha]

theorem bind1_vars_subset (f : Fin 10 → ten_var_poly) (z : ℕ) (j : Fin 10) (hj : j.val < z)
    (hf : ∀ i, (f i).vars ⊆ {i, j}) (P : ten_var_poly) (hP : P.vars ⊆ fin_lt_prefix_10 z) :
    (bind₁ f P).vars ⊆ fin_lt_prefix_10 z := by
  classical
  refine (vars_bind₁ f P).trans ?_
  intro a ha
  rw [Finset.mem_biUnion] at ha
  obtain ⟨i, hi, hai⟩ := ha
  have h1 := hf i hai
  rcases Finset.mem_insert.mp h1 with h | h
  · rw [h]; exact hP hi
  · rw [Finset.mem_singleton.mp h]
    simp [fin_lt_prefix_10, hj]

theorem coeff_zero_of_log_height_valuation_transfer (lam : Fin 10 → ten_var_poly) (μ T' c : ℕ) (N eigenvector_equation : Polynomial ten_var_poly) (α β' : ten_var_poly) :
    (auxiliary_polynomial_construction_valuation_height_main lam μ T' c N eigenvector_equation α β').coeff 0 =
      C (((T' + μ).factorial ^ eigenvector_equation.natDegree : ℕ) : ℤ) * (α * N.coeff 0 + β' * eigenvector_equation.leadingCoeff) := by
  unfold auxiliary_polynomial_construction_valuation_height_main
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff, Finset.sum_range_succ']
  have h0 : ∀ i ∈ Finset.range eigenvector_equation.natDegree,
      (Polynomial.C (eigenvector_equation.coeff (eigenvector_equation.natDegree - (i + 1)) *
          C (((T' + μ).factorial ^ (eigenvector_equation.natDegree - (i + 1)) : ℕ) : ℤ)) *
        (Polynomial.X * (interpolation_polynomial_valuation_height_main μ (T' + μ) c).map (bind₁ lam)) ^ (i + 1)).coeff 0 = 0 := by
    intro i _
    rw [Polynomial.coeff_C_mul, mul_pow, Polynomial.coeff_X_pow_mul', if_neg (by omega), mul_zero]
  rw [Finset.sum_eq_zero h0, zero_add, pow_zero, Polynomial.coeff_C_mul, Polynomial.coeff_one_zero,
    mul_one, Nat.sub_zero, Polynomial.leadingCoeff]
  ring

theorem delta_pow_e_bound (K δ e : ℕ) (hK : 1 ≤ K) (hδ : δ ≤ K ^ (50000 ^ 10)) (he : e ≤ 50000) :
    δ ^ e ≤ Core.height_bound_exponent_core_height_inequality K := by
  unfold Core.height_bound_exponent_core_height_inequality
  calc δ ^ e ≤ (K ^ (50000 ^ 10)) ^ e := Nat.pow_le_pow_left hδ e
    _ = K ^ (50000 ^ 10 * e) := (pow_mul K _ e).symm
    _ ≤ K ^ (50000 ^ 10 * 50000) := Nat.pow_le_pow_right hK (Nat.mul_le_mul_left _ he)
    _ = K ^ (50000 ^ 11) := by rw [← pow_succ]

theorem bound_2_pow_m_le_pow_M (δ a : ℕ) (hδ : 2 ≤ δ) : 2 * δ ^ a ≤ δ ^ (a + 1) := by
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ hδ

theorem log_bound_by_H_d (I H d bounded_kernel_set : ℝ) (n0 : ℤ) (E M : ℕ) (hI : I ≤ Real.log |(n0 : ℝ)|)
    (hn : n0.natAbs ≤ 2 ^ E) (hE : E ≤ M) (quadratic_form_real_part_nonnegativity : n0 ≠ 0) (hH : 0 ≤ H) (hd : 0 < d)
    (hK : 0 < bounded_kernel_set) : I ≤ H / d / bounded_kernel_set + M := by
  have h1 : (1 : ℝ) ≤ (n0.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr quadratic_form_real_part_nonnegativity
  have h2 : Real.log |(n0 : ℝ)| = Real.log (n0.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h3 : Real.log (n0.natAbs : ℝ) ≤ Real.log ((2 ^ E : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hn)
  have h4 := log_two_pow_n_le_n E
  have h5 : (E : ℝ) ≤ M := by exact_mod_cast hE
  have reduction_coordinate_height_dichotomy : 0 ≤ H / d / bounded_kernel_set := div_nonneg (div_nonneg hH hd.le) hK.le
  linarith

end

end elliptic_torsion_conjecture.X.log_height_valuation_transfer

namespace elliptic_torsion_conjecture.X

open MvPolynomial NumberField IsDedekindDomain elliptic_torsion_conjecture.G elliptic_torsion_conjecture.E Height

attribute [local irreducible] elliptic_torsion_conjecture.Core.height_bound_exponent_core_height_inequality

theorem main_existence_under_algebraic_construction_hypotheses (h_field_extension_2 : existence_of_field_extension_field_extension_existence_3) (stability_under_substitution : stability_under_substitution_field_extension_existence_3_2) (h_unique_derivation : unique_derivation_existence_field_extension_existence_3_2) (h_nonvanishing_con : nonvanishing_construction) (height_bound_hypothesis : height_bound_main_field_extension_existence_3) (h_step_cond : almost_complex_lattice_automorphic)
    (main_existence : main_existence_statement_valuation_height_main) (deriv_nonvanishing : derivation_nonvanishing_valuation_height_main_2) (unique_solution_existence_2 : elliptic_torsion_conjecture.M.unique_solution_existence_for_derivation_system) (h_matroid_closure_2 : elliptic_torsion_conjecture.M.valuation_integral_closure_convergence) (h_total_coeff_degree : elliptic_torsion_conjecture.M.transfer_structure_and_integral_closure)
    (hX1 : torsion_bound_explicit) (hX2 : valuation_shifted_count) (h_x_cubed_le : place_wise_height_bound) (valuation_approx_bound : valuation_approximation_inequality_valuation_height_main) (h_val_transfer : valuation_transfer_via_polynomial) (valuation_bound_concl : main_valuation_bound_conclusion_valuation_height_main) : final_height_dichotomy := by
  intro F _ _ y q hy hq ht K hK z δ ξ lam mu m h_symplectic_hypothesis h_delta_lower_bound hS symplectic_faithful hlm hm
  classical
  have h_substitution_degree := elliptic_torsion_conjecture.E.substitution_degree_bounds_public
  have h_valuation_sum := elliptic_torsion_conjecture.X.main_valuation_sum_bound
  have hδ : 1024 ≤ δ := hK.trans h_symplectic_hypothesis
  have hK1 : 1 ≤ K := by omega
  have combined_geometry_hyp : ∀ e, e ≤ 50000 → δ ^ e ≤ Core.height_bound_exponent_core_height_inequality K := fun e he =>
    log_height_valuation_transfer.delta_pow_e_bound K δ e hK1 h_delta_lower_bound he
  have house_pow_le_pow_house : ∀ a b : ℕ, a ≤ b → δ ^ a ≤ δ ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  have two_pow_bound : ∀ a : ℕ, 2 * δ ^ a ≤ δ ^ (a + 1) := fun a => log_height_valuation_transfer.bound_2_pow_m_le_pow_M δ a (by omega)
  have finrank_pos_5 : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have abs_norm_pos_4 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have h_alg_indep_apply : 0 ≤ Height.logHeight (Core.concat_five_vectors y q) := logHeight_nonneg _
  have h_equiv_condition : ∀ i, ξ i = aeval (append_five y q) (mu i) := log_height_valuation_transfer.coordinate_recovery hS.2.1 ξ (append_five y q) hS.2.2.1
  have h_val_bound : ∀ w : HeightOneSpectrum (𝓞 F), (∀ i, w.valuation F (y i) ≤ 1) →
      (∀ i, w.valuation F (q i) ≤ 1) → ∀ i, w.valuation F (ξ i) ≤ 1 := by
    intro w hy' hq' i
    rw [h_equiv_condition i]
    exact log_height_valuation_transfer.valuation_aeval_bound_log_height_valuation_transfer w _ (log_height_valuation_transfer.valuation_bound_log_height_valuation_transfer w y q hy' hq') _
  have h_aeval_discriminant : aeval ξ (bind₁ lam discriminant_poly_second_half_variable) = q 0 - y 0 := by
    rw [log_height_valuation_transfer.lam_dominates_poly_in_t ξ (append_five y q) lam hS.2.2.1, log_height_valuation_transfer.aeval_equals_difference]
  obtain ⟨slash_automatic_continuation_factor, _, _, η, hη⟩ := h_field_extension_2 F (append_five y q) z δ ξ lam mu m hδ hS
  obtain ⟨cyclotomic_data, cyclotomic_field_transfer, h_witness_3_2, h_obtained_19, h_bound_128, -⟩ := h_nonvanishing_con F y q hy hq ht z δ ξ lam mu m hδ hS symplectic_faithful slash_automatic_continuation_factor η hη
  have h_matrix_identity_2 : ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor, integer_symplectic_pairing z η d i :=
    h_unique_derivation F slash_automatic_continuation_factor z δ ξ m η hη
  let d : Fin 10 → Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor := fun i =>
    if h : i.val < z then (h_matrix_identity_2 i h).exists.choose else 0
  have hd : ∀ i : Fin 10, i.val < z → integer_symplectic_pairing z η (d i) i := by
    intro i h
    simp only [d, dif_pos h]
    exact (h_matrix_identity_2 i h).exists.choose_spec
  by_cases p_j_eq_two_false : ∀ i : Fin 10, i.val < z → d i (evaluate_lam_first_half lam η 0) = 0
  · left
    have h := height_bound_hypothesis F y q z δ ξ lam mu m slash_automatic_continuation_factor η d hδ hS hη hd p_j_eq_two_false
    have hΘ : V_sum δ ≤ Core.height_bound_exponent_core_height_inequality K := by
      unfold V_sum
      exact combined_geometry_hyp 20000 (by norm_num)
    exact h.trans (by exact_mod_cast hΘ)
  push Not at p_j_eq_two_false
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, eigenform_existence⟩ := p_j_eq_two_false
  have h_z_le_10 : z ≤ 10 := hS.1
  have coordinate_satisfies_H : 1 ≤ z := by omega
  let w : Fin 10 := ⟨z - 1, by omega⟩
  have hw : w.val + 1 = z := by simp [w]; omega
  have hwz : w.val < z := by omega
  obtain ⟨N, valuation_bound_submodule, h_exists_n, h_n_ne_zero, h_last_component_29⟩ := main_existence F y q ht z δ ξ lam mu m hδ hS slash_automatic_continuation_factor η hη
  have h_eval_zero_20 : (N.map (ev ξ)).eval (q 0 - y 0) = 0 := by
    rw [← h_aeval_discriminant, log_height_valuation_transfer.map_eval_aeval_commute_log_height_valuation_transfer]
    apply log_height_valuation_transfer.transfer hη
    rw [← log_height_valuation_transfer.map_eval_aeval_commute_log_height_valuation_transfer, ← log_height_valuation_transfer.as_bind1_aeval]
    exact h_last_component_29

  by_cases hc0 : (N.coeff 0).totalDegree = 0
  · right; right
    intro S hSt
    have hC := totalDegree_eq_zero_iff_eq_C.mp hc0
    set n0 : ℤ := (N.coeff 0).coeff 0 with hn0_def
    have quadratic_form_real_part_nonnegativity : n0 ≠ 0 := by
      intro h
      apply valuation_bound_submodule
      rw [hC, h, map_zero]
    have hI := h_valuation_sum F S ξ (q 0 - y 0) N n0 quadratic_form_real_part_nonnegativity hC (fun w' hw' => by
      obtain ⟨hy', hq', ht', -⟩ := hSt w' hw' 0 (Nat.zero_le _)
      refine ⟨h_val_bound w' hy' hq', ht', ?_⟩
      rw [h_eval_zero_20]
      simp only [Core.adic_abv_on_spectrum, map_zero]
      exact AbsoluteValue.nonneg _ _)
    have hn : n0.natAbs ≤ 2 ^ (δ ^ 312) := by
      have h := (h_n_ne_zero 0).2.2
      rw [hC, elliptic_curve_lattice_period.nat_abs_sum_C_polynomial_coefficient_nat_abs_sum] at h
      exact h
    rw [← Finset.sum_div] at hI ⊢
    exact log_height_valuation_transfer.log_bound_by_H_d _ _ _ _ n0 (δ ^ 312) (Core.height_bound_exponent_core_height_inequality K) hI hn (combined_geometry_hyp 312 (by norm_num)) quadratic_form_real_part_nonnegativity
      h_alg_indep_apply finrank_pos_5 abs_norm_pos_4

  have h_c0_ne_zero : 0 < (N.coeff 0).totalDegree := Nat.pos_of_ne_zero hc0
  obtain ⟨c1, h_coeff_4, -, h_c1_bound, h_cyclotomic⟩ := deriv_nonvanishing F z δ ξ m slash_automatic_continuation_factor η hη w hw (evaluate_lam_first_half lam η 0) d hd
    ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, eigenform_existence⟩ (N.coeff 0) (h_n_ne_zero 0).1 h_c0_ne_zero
  have hc1 : ∀ i, c1 i ≤ δ ^ 14 + 1 := fun i => (h_coeff_4 i).trans (by have := (h_n_ne_zero 0).2.1; omega)
  let sub_poly_eval := evaluate_substitution_poly w c1 ξ
  let lam_fst_eq_sum_smul := bind_family_polynomials w c1 lam
  let mu_bounded_by_one := bind_moment_polynomials w c1 mu
  let m1 := bind_family_polynomials w c1 m
  let h_eta_ne_one : Fin 10 → slash_automatic_continuation_factor := fun i => aeval η (minus_endomorphism w c1 i)
  have hS1 : full_solution_conditions (append_five y q) z δ sub_poly_eval lam_fst_eq_sum_smul mu_bounded_by_one m1 :=
    (h_step_cond F (append_five y q) z δ ξ lam mu m hδ hS hlm hm w w c1 0 hwz hwz hc1 (fun _ => Nat.zero_le _)).1
  have l_ne_one : ∀ i, aeval sub_poly_eval (lam_fst_eq_sum_smul i) = append_five y q i := hS1.2.2.1
  have eta_le_one_2 : global_witt_condition z δ sub_poly_eval m1 h_eta_ne_one := stability_under_substitution F slash_automatic_continuation_factor z δ ξ m η w c1 hwz hη
  have h_eventually_in_poly : ∀ P : ten_var_poly, aeval h_eta_ne_one (bind₁ (shear_map w c1) P) = aeval η P := fun P =>
    log_height_valuation_transfer.aeval_bind1_substitution_log_height_valuation_transfer h_substitution_degree η w c1 P
  have h_aeval_eq_2 : ∀ P : ten_var_poly, aeval sub_poly_eval (bind₁ (shear_map w c1) P) = aeval ξ P := fun P =>
    log_height_valuation_transfer.aeval_bind1_substitution_log_height_valuation_transfer h_substitution_degree ξ w c1 P
  have hy1 : evaluate_lam_first_half lam_fst_eq_sum_smul h_eta_ne_one = evaluate_lam_first_half lam η := funext fun i => h_eventually_in_poly _
  have integral_valued_implies_bounded_denominator : evaluate_lam_second_half lam_fst_eq_sum_smul h_eta_ne_one = evaluate_lam_second_half lam η := funext fun i => h_eventually_in_poly _
  have flat_subproperty_from_valuation_separation : difference_of_lam_evaluations lam_fst_eq_sum_smul h_eta_ne_one = difference_of_lam_evaluations lam η := by simp only [difference_of_lam_evaluations, hy1, integral_valued_implies_bounded_denominator]
  have unique_dual_deriv : ∀ i : Fin 10, i.val < z → ∃! d : Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor, integer_symplectic_pairing z h_eta_ne_one d i :=
    h_unique_derivation F slash_automatic_continuation_factor z δ sub_poly_eval m1 h_eta_ne_one eta_le_one_2
  let d1 : Fin 10 → Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor := fun i =>
    if h : i.val < z then (unique_dual_deriv i h).exists.choose else 0
  have moller_column_decomposition : ∀ i : Fin 10, i.val < z → integer_symplectic_pairing z h_eta_ne_one (d1 i) i := by
    intro i h
    simp only [d1, dif_pos h]
    exact (unique_dual_deriv i h).exists.choose_spec
  have d1_nonzero : d1 w (evaluate_lam_first_half lam_fst_eq_sum_smul h_eta_ne_one 0) ≠ 0 := by
    rw [hy1]
    exact h_cyclotomic (d1 w) (moller_column_decomposition w hwz)
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ i : Fin 10, i.val < z → elliptic_torsion_conjecture.M.derivation_evaluation_identity_matrix_derivation_solution (d1 i) (evaluate_lam_first_half lam_fst_eq_sum_smul h_eta_ne_one) 0
  · right; left
    exact log_height_valuation_transfer.core_predicate_monotone y _ _ (combined_geometry_hyp 14 (by norm_num))
      (h_matroid_closure_2 F y q hy hq ht z δ sub_poly_eval lam_fst_eq_sum_smul mu_bounded_by_one m1 hδ coordinate_satisfies_H hS1 slash_automatic_continuation_factor h_eta_ne_one d1 eta_le_one_2 (by rw [hy1]; exact cyclotomic_data)
        moller_column_decomposition w hw d1_nonzero cubic_diophantine_bound_for_helper_fn)
  push Not at cubic_diophantine_bound_for_helper_fn
  obtain ⟨choice_I2_lower_bound, hi1, h_upper_bound_12⟩ := cubic_diophantine_bound_for_helper_fn
  obtain ⟨n, hn, -⟩ := unique_solution_existence_2 slash_automatic_continuation_factor (d1 choice_I2_lower_bound) (evaluate_lam_first_half lam_fst_eq_sum_smul h_eta_ne_one) (by rw [hy1]; exact h_obtained_19)
  obtain ⟨n', hn', -⟩ := unique_solution_existence_2 slash_automatic_continuation_factor (d1 choice_I2_lower_bound) (evaluate_lam_second_half lam_fst_eq_sum_smul h_eta_ne_one) (by rw [integral_valued_implies_bounded_denominator]; exact h_bound_128)
  have hnn : n ≠ 0 := by
    rintro rfl
    exact h_upper_bound_12 hn
  have cyclotomic_result := h_total_coeff_degree F y q hy hq ht z δ sub_poly_eval lam_fst_eq_sum_smul mu_bounded_by_one m1 hδ coordinate_satisfies_H hS1 slash_automatic_continuation_factor h_eta_ne_one d1 eta_le_one_2
    ⟨by rw [hy1]; exact cyclotomic_data, by rw [integral_valued_implies_bounded_denominator]; exact cyclotomic_field_transfer⟩ moller_column_decomposition w hw d1_nonzero choice_I2_lower_bound hi1 n n' hn hn' hnn
  let fiber_chain_relation_proof : ten_var_poly →+* ten_var_poly := (bind₁ (shear_map w c1)).toRingHom
  let N' := N.map fiber_chain_relation_proof
  have h_coeff_bind : ∀ i, N'.coeff i = bind₁ (shear_map w c1) (N.coeff i) := fun i => Polynomial.coeff_map _ _
  have fourier_parity := fun H => h_substitution_degree 10 w c1 (δ ^ 14 + 1) hc1 H
  have coeff_total_degree : ∀ i, (N'.coeff i).totalDegree ≤ δ ^ 14 := fun i => by
    rw [h_coeff_bind, (fourier_parity _).1]
    exact (h_n_ne_zero i).2.1
  have h_coeff_bound_8 : ∀ i, mv_coeff_sum (N'.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) := fun i => by
    rw [h_coeff_bind]
    calc _ ≤ mv_coeff_sum (N.coeff i) * (δ ^ 14 + 1 + 1) ^ (N.coeff i).totalDegree := (fourier_parity _).2.2.1
      _ ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) := by
          apply Nat.mul_le_mul (h_n_ne_zero i).2.2
          calc (δ ^ 14 + 1 + 1) ^ (N.coeff i).totalDegree
              ≤ (δ ^ 14 + 2) ^ (N.coeff i).totalDegree := Nat.pow_le_pow_left (by omega) _
            _ ≤ (δ ^ 14 + 2) ^ (δ ^ 14) := Nat.pow_le_pow_right (by omega) (h_n_ne_zero i).2.1
  have coeff_vars_subset : ∀ i, (N'.coeff i).vars ⊆ fin_lt_prefix_10 z := fun i => by
    rw [h_coeff_bind]
    exact log_height_valuation_transfer.bind1_vars_subset _ z w hwz (log_height_valuation_transfer.vars_subset w c1) _ (h_n_ne_zero i).1
  have lead_condition : is_leading_term_filtered_submodule_leading_term_transcendence w (N'.coeff 0) := by
    rw [h_coeff_bind]
    exact h_c1_bound
  have h_nat_degree_le_3 : N'.natDegree ≤ height_bound_definition δ := Polynomial.natDegree_map_le.trans h_exists_n
  have h_eval_zero_5 : (N'.map (ev sub_poly_eval)).eval (q 0 - y 0) = 0 := by
    rw [Polynomial.map_map]
    have : (ev sub_poly_eval).comp fiber_chain_relation_proof = ev ξ := RingHom.ext fun P => h_aeval_eq_2 P
    rw [this]
    exact h_eval_zero_20
  have h_nonzero_4 : difference_of_lam_evaluations lam_fst_eq_sum_smul h_eta_ne_one ≠ 0 := by
    rw [flat_subproperty_from_valuation_separation]
    exact h_witness_3_2
  obtain ⟨c, hc, cons_le_sum_pairs, h_cons_le_sum⟩ := hX1 F z δ sub_poly_eval lam_fst_eq_sum_smul m1 hδ slash_automatic_continuation_factor h_eta_ne_one eta_le_one_2 w hw (N'.coeff 0) lead_condition
    (coeff_total_degree 0) h_nonzero_4 cyclotomic_result
  obtain ⟨eigenvector_equation, h_matrix_identity, hPdeg, term_jnyhod, hp_bound, hcop⟩ := hX2 F y q z δ sub_poly_eval lam_fst_eq_sum_smul mu_bounded_by_one m1 hδ hS1 slash_automatic_continuation_factor h_eta_ne_one eta_le_one_2
    w hw (N'.coeff 0) lead_condition (coeff_total_degree 0) c hc h_nonzero_4 cons_le_sum_pairs (fun nu π hp h0 => (h_cons_le_sum nu π hp h0).2)
  have h_deg_le_delta : eigenvector_equation.leadingCoeff.totalDegree ≤ δ ^ 43 := by
    have := hPdeg eigenvector_equation.natDegree le_rfl
    unfold Polynomial.leadingCoeff
    omega
  have h_l1_norm_bound : mv_coeff_sum eigenvector_equation.leadingCoeff ≤ 2 ^ (δ ^ 892) :=
    (Finset.single_le_sum (f := fun n => mv_coeff_sum (eigenvector_equation.coeff n)) (fun n _ => Nat.zero_le _)
      (Finset.self_mem_range_succ eigenvector_equation.natDegree)).trans term_jnyhod
  obtain ⟨α, β', h_alpha_2, h_unit_def, h_basis_prop_2, h_zero_eq, h_seventh_component, h_jacobian_cond, obtained_component, alpha_n_bound, beta_prime_bound, tuple_component⟩ :=
    h_x_cubed_le z δ w hw hδ (N'.coeff 0) eigenvector_equation.leadingCoeff lead_condition (coeff_total_degree 0) (h_coeff_bound_8 0) (h_matrix_identity _) h_deg_le_delta
      h_l1_norm_bound hcop
  have h_eval_vanishes_2 : homogeneous_eval_valuation_height_main eigenvector_equation sub_poly_eval ((q 0 - y 0) ^ delta_pow_28 δ) (aeval (append_five y q) (auxiliary_poly_mu_c (delta_pow_28 δ) c)) = 0 := by
    have e1 : (q 0 - y 0) ^ delta_pow_28 δ = aeval sub_poly_eval ((bind₁ lam_fst_eq_sum_smul discriminant_poly_second_half_variable) ^ delta_pow_28 δ) := by
      rw [map_pow, log_height_valuation_transfer.lam_dominates_poly_in_t sub_poly_eval _ lam_fst_eq_sum_smul l_ne_one, log_height_valuation_transfer.aeval_equals_difference]
    have e2 : aeval (append_five y q) (auxiliary_poly_mu_c (delta_pow_28 δ) c) = aeval sub_poly_eval (bind₁ lam_fst_eq_sum_smul (auxiliary_poly_mu_c (delta_pow_28 δ) c)) :=
      (log_height_valuation_transfer.lam_dominates_poly_in_t sub_poly_eval _ lam_fst_eq_sum_smul l_ne_one _).symm
    rw [e1, e2, log_height_valuation_transfer.homogeneous_form_expansion]
    apply log_height_valuation_transfer.transfer eta_le_one_2
    rw [← log_height_valuation_transfer.homogeneous_form_expansion, map_pow, ← log_height_valuation_transfer.as_bind1_aeval]
    exact hp_bound

  have term_agntsz : ∀ w' : HeightOneSpectrum (𝓞 F), (∀ i, w'.valuation F (y i) ≤ 1) →
      (∀ i, w'.valuation F (q i) ≤ 1) → ∀ i, w'.valuation F (sub_poly_eval i) ≤ 1 := by
    intro w' hy' hq' i
    exact log_height_valuation_transfer.valuation_aeval_bound_log_height_valuation_transfer w' ξ (h_val_bound w' hy' hq') _
  have hR : ∀ S : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ w' ∈ S, ∀ T ≤ Core.height_bound_exponent_core_height_inequality K, Core.graded_valuation_witt_vectors w' y q T) → ∀ T', 1 ≤ T' →
      T' + delta_pow_28 δ ≤ Core.height_bound_exponent_core_height_inequality K → ∀ w' ∈ S,
      Core.adic_abv_on_spectrum w' (((auxiliary_polynomial_construction_valuation_height_main lam_fst_eq_sum_smul (delta_pow_28 δ) T' c N' eigenvector_equation α β').map (ev sub_poly_eval)).eval (q 0 - y 0)) ≤
        Core.adic_abv_on_spectrum w' (q 0 - y 0) ^ T' := by
    intro S hSt T' hT' alt_path_symplectic w' hw'
    obtain ⟨hy', hq', -, -⟩ := hSt w' hw' 0 (Nat.zero_le _)
    exact h_val_transfer F w' y q sub_poly_eval lam_fst_eq_sum_smul l_ne_one (term_agntsz w' hy' hq') (delta_pow_28 δ) T' c N' eigenvector_equation α β' ht h_eval_zero_5 h_eval_vanishes_2
      (valuation_approx_bound F w' y q (delta_pow_28 δ) T' c hT' ht (hSt w' hw' _ alt_path_symplectic))
  have h_delta_pow_ineq : 1 + delta_pow_28 δ ≤ δ ^ 29 := by
    unfold delta_pow_28
    have h1 : 1 ≤ δ ^ 28 := Nat.one_le_pow _ _ (by omega)
    have : 2 * δ ^ 28 ≤ δ ^ 29 := two_pow_bound 28
    omega
  have h_nat_degree_bound_2 : eigenvector_equation.natDegree ≤ δ ^ 43 := by
    have := hPdeg eigenvector_equation.natDegree le_rfl
    omega
  by_cases h_deg_zero : (α * N'.coeff 0 + β' * eigenvector_equation.leadingCoeff).totalDegree = 0
  ·
    right; right
    intro S hSt
    have hC := totalDegree_eq_zero_iff_eq_C.mp h_deg_zero
    set nb : ℤ := (α * N'.coeff 0 + β' * eigenvector_equation.leadingCoeff).coeff 0 with nb_def
    have hnb : nb ≠ 0 := by
      intro h
      apply h_basis_prop_2
      rw [hC, h, map_zero]
    set n0 : ℤ := (((1 + delta_pow_28 δ).factorial ^ eigenvector_equation.natDegree : ℕ) : ℤ) * nb with hn0_def
    have quadratic_form_real_part_nonnegativity : n0 ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (pow_pos (Nat.factorial_pos _) _).ne') hnb
    have h_deg : (auxiliary_polynomial_construction_valuation_height_main lam_fst_eq_sum_smul (delta_pow_28 δ) 1 c N' eigenvector_equation α β').coeff 0 = C n0 := by
      rw [log_height_valuation_transfer.coeff_zero_of_log_height_valuation_transfer, hC, hn0_def, map_mul]
    have analytic_approx_2 : 1 + delta_pow_28 δ ≤ Core.height_bound_exponent_core_height_inequality K := h_delta_pow_ineq.trans (combined_geometry_hyp 29 (by norm_num))
    have hI := h_valuation_sum F S sub_poly_eval (q 0 - y 0) (auxiliary_polynomial_construction_valuation_height_main lam_fst_eq_sum_smul (delta_pow_28 δ) 1 c N' eigenvector_equation α β') n0 quadratic_form_real_part_nonnegativity h_deg
      (fun w' hw' => by
        obtain ⟨hy', hq', ht', -⟩ := hSt w' hw' 0 (Nat.zero_le _)
        refine ⟨term_agntsz w' hy' hq', ht', ?_⟩
        have h := hR S hSt 1 le_rfl analytic_approx_2 w' hw'
        rwa [pow_one] at h)
    have h_counting_bound : nb.natAbs ≤ 2 ^ (δ ^ 1530) := by
      have h := tuple_component
      rw [hC, elliptic_curve_lattice_period.nat_abs_sum_C_polynomial_coefficient_nat_abs_sum] at h
      exact h
    have h_log_factorial_bound : (1 + delta_pow_28 δ).factorial ≤ 2 ^ ((1 + delta_pow_28 δ) * (1 + delta_pow_28 δ)) := by
      calc (1 + delta_pow_28 δ).factorial ≤ (1 + delta_pow_28 δ) ^ (1 + delta_pow_28 δ) := Nat.factorial_le_pow _
        _ ≤ (2 ^ (1 + delta_pow_28 δ)) ^ (1 + delta_pow_28 δ) :=
            Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
        _ = 2 ^ ((1 + delta_pow_28 δ) * (1 + delta_pow_28 δ)) := (pow_mul 2 _ _).symm
    have hE : (1 + delta_pow_28 δ) * (1 + delta_pow_28 δ) * eigenvector_equation.natDegree + δ ^ 1530 ≤ Core.height_bound_exponent_core_height_inequality K := by
      have h1 : (1 + delta_pow_28 δ) * (1 + delta_pow_28 δ) * eigenvector_equation.natDegree ≤ δ ^ 29 * δ ^ 29 * δ ^ 43 :=
        Nat.mul_le_mul (Nat.mul_le_mul h_delta_pow_ineq h_delta_pow_ineq) h_nat_degree_bound_2
      have h2 : δ ^ 29 * δ ^ 29 * δ ^ 43 ≤ δ ^ 1530 := by
        rw [← pow_add, ← pow_add]
        exact house_pow_le_pow_house _ _ (by norm_num)
      have h3 : 2 * δ ^ 1530 ≤ δ ^ 1531 := two_pow_bound 1530
      exact le_trans (by omega) (combined_geometry_hyp 1531 (by norm_num))
    have hn : n0.natAbs ≤ 2 ^ ((1 + delta_pow_28 δ) * (1 + delta_pow_28 δ) * eigenvector_equation.natDegree + δ ^ 1530) := by
      rw [hn0_def, Int.natAbs_mul, Int.natAbs_natCast, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left h_log_factorial_bound _) h_counting_bound
    rw [← Finset.sum_div] at hI ⊢
    exact log_height_valuation_transfer.log_bound_by_H_d _ _ _ _ n0 _ (Core.height_bound_exponent_core_height_inequality K) hI hn hE quadratic_form_real_part_nonnegativity h_alg_indep_apply finrank_pos_5 abs_norm_pos_4
  have h_total_degree_pos : 0 < (α * N'.coeff 0 + β' * eigenvector_equation.leadingCoeff).totalDegree := Nat.pos_of_ne_zero h_deg_zero
  obtain ⟨T', norm_quotient_bound, hD0, hT', h_bound_47, lie_algebra_slice_axioms_bundle, h_symplectic, h_last_bound, h_anon_2, hc_quotient, h_final_cond⟩ :=
    valuation_bound_concl F y q z δ K sub_poly_eval lam_fst_eq_sum_smul mu_bounded_by_one m1 hK h_symplectic_hypothesis hS1 w hw c1 hc1 c N' eigenvector_equation α β' hc lead_condition h_nat_degree_le_3
      (fun i => ⟨coeff_vars_subset i, coeff_total_degree i, h_coeff_bound_8 i⟩) h_matrix_identity hPdeg term_jnyhod h_alpha_2 h_unit_def h_seventh_component h_jacobian_cond alpha_n_bound beta_prime_bound
      h_zero_eq h_total_degree_pos obtained_component h_eval_zero_5
  right; right
  intro S hSt
  have total_degree_bound_14 : (bind₁ (minus_endomorphism w c1) lie_algebra_slice_axioms_bundle).totalDegree ≤ norm_quotient_bound := by
    rw [(fourier_parity lie_algebra_slice_axioms_bundle).2.1]
    exact h_anon_2
  have h_bind_nonzero : bind₁ (minus_endomorphism w c1) lie_algebra_slice_axioms_bundle ≠ 0 := by
    intro h
    apply h_symplectic
    rw [← log_height_valuation_transfer.bind1_inverse_right_log_height_valuation_transfer h_substitution_degree w c1 lie_algebra_slice_axioms_bundle, h, map_zero]
  have h_vars_subset_2 : (bind₁ (minus_endomorphism w c1) lie_algebra_slice_axioms_bundle).vars ⊆ fin_lt_prefix_10 z :=
    log_height_valuation_transfer.bind1_vars_subset _ z w hwz (log_height_valuation_transfer.substitution_vars_subset_log_height_valuation_transfer w c1) _ h_last_bound
  have complex_sign_to_zmod2 : aeval ξ (bind₁ (minus_endomorphism w c1) lie_algebra_slice_axioms_bundle) = aeval sub_poly_eval lie_algebra_slice_axioms_bundle := log_height_valuation_transfer.aeval_bind1_composition ξ w c1 lie_algebra_slice_axioms_bundle
  have kernel_nonzero : aeval ξ (bind₁ (minus_endomorphism w c1) lie_algebra_slice_axioms_bundle) ≠ 0 := symplectic_faithful _ h_bind_nonzero h_vars_subset_2 hc_quotient
  have not_in_t1 : 1 ≤ T' := by
    rw [hT']
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have alt_path_symplectic : T' + delta_pow_28 δ ≤ Core.height_bound_exponent_core_height_inequality K := by
    have h1 : delta_pow_28 δ ≤ δ ^ 673 := by
      unfold delta_pow_28
      exact house_pow_le_pow_house _ _ (by norm_num)
    have h2 : 2 * δ ^ 673 ≤ δ ^ 674 := two_pow_bound 673
    exact le_trans (by omega) (combined_geometry_hyp 674 (by norm_num))
  have h_finite_dim_field : ∀ w' ∈ S, Core.adic_abv_on_spectrum w' (aeval ξ (bind₁ (minus_endomorphism w c1) lie_algebra_slice_axioms_bundle)) ≤
      Core.adic_abv_on_spectrum w' (q 0 - y 0) ^ T' := by
    intro w' hw'
    obtain ⟨hy', hq', -, -⟩ := hSt w' hw' 0 (Nat.zero_le _)
    rw [complex_sign_to_zmod2]
    exact h_final_cond w' (term_agntsz w' hy' hq') (hR S hSt T' not_in_t1 alt_path_symplectic w' hw')
  have h5 := height_sum_bound_established F y q ξ δ lam mu hS.2.1 hS.2.2.1 K norm_quotient_bound T' _ S hK1 h_symplectic_hypothesis hD0 hT' total_degree_bound_14 hc_quotient
    kernel_nonzero h_finite_dim_field
  have mf_height_exponent_bound : 2 * V_sum δ ≤ Core.height_bound_exponent_core_height_inequality K := by
    unfold V_sum
    have h : 2 * δ ^ 20000 ≤ δ ^ 20001 := two_pow_bound 20000
    exact h.trans (combined_geometry_hyp 20001 (by norm_num))
  have h_height_ineq : 2 * (V_sum δ : ℝ) ≤ (Core.height_bound_exponent_core_height_inequality K : ℝ) := by exact_mod_cast mf_height_exponent_bound
  linarith


theorem main_theorem_reduced_valuation_height_main (h_total_coeff_degree : elliptic_torsion_conjecture.M.transfer_structure_and_integral_closure) (hX2 : valuation_shifted_count) (valuation_bound_concl : main_valuation_bound_conclusion_valuation_height_main) : final_height_dichotomy :=
  main_existence_under_algebraic_construction_hypotheses elliptic_torsion_conjecture.E.existence_of_field_extension_direct elliptic_torsion_conjecture.E.stability_under_substitution_field_extension_existence_3_3 elliptic_torsion_conjecture.E.unique_derivation_existence_field_extension_existence_3_3 elliptic_torsion_conjecture.E.nonvanishing_construction_instance elliptic_torsion_conjecture.E.height_bound_main_instance
    elliptic_torsion_conjecture.X.triple_type_holds_unconditionally elliptic_torsion_conjecture.X.X_is_valuation_height_main elliptic_torsion_conjecture.X.derivation_nonvanishing_valuation_height_main_3 elliptic_torsion_conjecture.M.unique_solution_existence elliptic_torsion_conjecture.M.matrix_prop_instance h_total_coeff_degree
    elliptic_torsion_conjecture.X.matrix_subunitary_factorization_valuation_height_main hX2 elliptic_torsion_conjecture.X.place_wise_matrix_height_bound_valuation_height_main elliptic_torsion_conjecture.X.x_valuation_height_main_2 elliptic_torsion_conjecture.X.x_valuation_height_main_3 valuation_bound_concl

end elliptic_torsion_conjecture.X
