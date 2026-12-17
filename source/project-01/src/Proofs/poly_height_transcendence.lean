import Proofs.polynomial_growth_height
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2
open MvPolynomial

theorem shear_map (h1 : poly_q) (hS : univariate_substitution_height_bound) {τ : Type} [Fintype τ] {f : MvPolynomial τ ℤ} {Y : ℕ} (pair_zero_eq_eq : f ≠ 0) (hf : monomial_product_eval_multilinear_expansion_and_weighted_bounds f Y) :
    ∃ (c : τ → ℕ) (N : ℤ) (Q : Polynomial (MvPolynomial τ ℤ)), N ≠ 0 ∧ (∀ i, 0 < c i ∧ c i ≤ 2 ^ Y) ∧
      Q.natDegree = f.totalDegree ∧ f.totalDegree ≤ Y ∧ Q.coeff f.totalDegree = C N ∧
      (∀ k, monomial_product_eval_multilinear_expansion_and_weighted_bounds (Q.coeff k) ((Y + 2) * Y + Y)) ∧ ∀ (L : Type) [Field L] (w : τ → L) (t : L),
        (Q.map (eval_ring_hom_transcendence_valuation_bounds_3 w)).eval t = aeval (fun i => w i + c i * t) f := by
  obtain ⟨c, N, theta_nonvanishing_bound, hc, a, b, d⟩ := hS τ f pair_zero_eq_eq
  have hd := (h1 τ f _ _ hf).1
  refine ⟨c, N, _, theta_nonvanishing_bound, fun i => ⟨(hc i).1, ((hc i).2.trans (Nat.succ_le_succ hd)).trans Nat.lt_two_pow_self⟩, a, hd, b,
    fun k => (d _ _ hf k).mono (Nat.le_add_left _ _) ?_, fun L _ w t => aeval_map_eval_commute w c t f⟩
  have : (Y : ℝ) + 2 ≤ 2 ^ (Y + 2) := by exact_mod_cast (Nat.lt_two_pow_self (n := Y + 2)).le
  rw [pow_add _ _ Y, pow_mul]
  gcongr

theorem monic_polynomial_from_leading_coeff {L τ : Type} [Field L] [CharZero L] {q : Polynomial (MvPolynomial τ ℤ)} {N : ℤ} {d : ℕ} (w : τ → L)
    {s : L} (hd : q.natDegree = d) (lc : q.coeff d = C N) (theta_nonvanishing_bound : N ≠ 0) (s0 : (Polynomial.C s).coeff d = 0) :
    ∃ p : Polynomial L, p.Monic ∧ p.natDegree = d ∧
      (∀ k, p.coeff k = (aeval w (q.coeff k) - (Polynomial.C s).coeff k) * (((N : ℚ)⁻¹ : ℚ) : L)) ∧
      ∀ t, p.eval t = 0 ↔ (q.map (eval_ring_hom_transcendence_valuation_bounds_3 w)).eval t = s := by
  have n0 : (N : L) ≠ 0 := Int.cast_ne_zero.2 theta_nonvanishing_bound
  have co : ∀ k, ((q.map (eval_ring_hom_transcendence_valuation_bounds_3 w) - Polynomial.C s) * Polynomial.C (N : L)⁻¹).coeff k =
      (aeval w (q.coeff k) - (Polynomial.C s).coeff k) * (((N : ℚ)⁻¹ : ℚ) : L) := fun k => by
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_sub, Polynomial.coeff_map, adjoin_aeval_eq, Rat.cast_inv, Rat.cast_intCast]
  have le : ((q.map (eval_ring_hom_transcendence_valuation_bounds_3 w) - Polynomial.C s) * Polynomial.C (N : L)⁻¹).natDegree ≤ d := by
    refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
    rw [Polynomial.natDegree_sub_C]
    exact hd ▸ Polynomial.natDegree_map_le
  have c1 := co d
  rw [s0, lc] at c1
  replace c1 := c1.trans (show _ = (1 : L) by simp [n0])
  refine ⟨_, Polynomial.monic_of_natDegree_le_of_coeff_eq_one d le c1,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero le (c1 ▸ one_ne_zero), co, fun t => ?_⟩
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_C, mul_eq_zero, sub_eq_zero]
  exact or_iff_left (inv_ne_zero n0)

theorem val_rational_eq_id {σ L F : Type} [Field L] [CharZero L] [Field F] [CharZero F] {T : σ → L} (φ : integral_closure_with_rationals T →+* F) (q : ℚ) :
    val φ (q : L) = q := by
  have d0 : (q.den : F) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have e : (q : L) * q.den = q.num := by rw [Rat.cast_def]; field_simp
  have := valuation_val_mul φ (mem_adjoin_of_ratCast T q) (natCast_mem _ q.den)
  rw [e, val_int, val_nat] at this
  rw [Rat.cast_def (K := F), this]; field_simp

theorem exists_alg_closed_extension_with_transcendence_basis (R : Type) [Field R] (m : ℕ) : ∃ (L : Type) (_ : Field L) (_ : Algebra R L) (_ : IsAlgClosed L)
    (T : Fin m → L), IsTranscendenceBasis R T := by
  have := IsLocalization.isAlgebraic (FractionRing (MvPolynomial (Fin m) R)) (nonZeroDivisors (MvPolynomial (Fin m) R))
  exact ⟨_, _, _, inferInstance, _, ((IsTranscendenceBasis.mvPolynomial (Fin m) R).algebraMap_comp
    (A := FractionRing (MvPolynomial (Fin m) R))).algebraMap_comp
    (A := AlgebraicClosure (FractionRing (MvPolynomial (Fin m) R)))⟩

theorem build_monic_poly (h0 : bottom_hereditary_and) {m : ℕ} {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) {X Z : ℕ}
    (hX : 2 ≤ X) (h : Indep S Z) : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin m → L)
      (ev : integral_closure_with_rationals T →+* F), cone_data_transcendence_cone_existence S X Z T T ev 1 := by
  obtain ⟨L, _, _, _, T, hT⟩ : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin m → L),
      IsTranscendenceBasis ℚ T := by
    obtain ⟨L, _, _, i, T, h⟩ := exists_alg_closed_extension_with_transcendence_basis ℚ m
    exact ⟨L, _, algebraRat.charZero L, i, T, by convert h; exact Subsingleton.elim _ _⟩
  obtain ⟨ev, aeval_homogeneous_scaling_independence_valuation⟩ := (h0 _ L T hT F).1 S
  refine ⟨L, _, _, inferInstance, T, ev, hT, one_pos, Nat.one_le_two_pow, fun i => ?_, aeval_homogeneous_scaling_independence_valuation,
    fun j => ⟨MvPolynomial.X j, mv_poly_height_bound_mono (mv_poly_var_height_bound j) (by omega), by simp⟩, (alg_indep_rank_monotone _ ?_).2, by simpa only [aeval_homogeneous_scaling_independence_valuation] using h⟩
  · simpa using (lattice_reindexing_linear_maps.G_base_variable (T := T) i).mono (by omega : 1 ≤ X) (one_le_pow_two X)
  · refine ⟨Unit, inferInstance, fun _ => 1, by simp; omega, fun x hx => ⟨fun _ => x, fun _ => ?_, by simp⟩⟩
    rw [range_subset_of_mem_range]
    exact adjoin_subset_of_subfield (E := (kernel_sub T).toSubfield) (fun a => a.2) (Set.range_subset_iff.2 (mem_adjoin_range_T T)) hx

theorem property_preserved_under_composition_polynomial_height_bounds_8 {f : ℕ → ℕ} (h : polynomially_bounded_transcendence_valuation_bounds f) : polynomially_bounded_transcendence_valuation_bounds fun X => root_of_mapped_polynomial (f X) :=
  ((((((polynomially_bounded_transcendence_valuation_bounds.const 2).mul h).mul h).add h).add (polynomially_bounded_transcendence_valuation_bounds.const 1)).add (h.mul ((h.mul h).add h))).add h

theorem power_bound_2pow {ν n Y : ℕ} (h : ν ≤ 2 ^ Y) (h' : n ≤ 2 ^ Y) : ν ^ Y * n ≤ 2 ^ (Y * Y + Y) := by
  rw [pow_add, pow_mul]; exact Nat.mul_le_mul (Nat.pow_le_pow_left h Y) h'
theorem product_of_powers_of_two_bound {a b Y Y' : ℕ} (h : a ≤ 2 ^ Y) (h' : b ≤ 2 ^ Y') : a * b ≤ 2 ^ (Y + Y') := by
  rw [pow_add]; exact Nat.mul_le_mul h h'
theorem up_degree_bound_symmetric_polynomials {a Y Y' : ℕ} (h : a ≤ 2 ^ Y) (h' : Y ≤ Y') : a ≤ 2 ^ Y' := h.trans (Nat.pow_le_pow_right two_pos h')

theorem hensel_derivative_val_one_factorization (h1 : poly_q) (hS : univariate_substitution_height_bound) (h0 : bottom_hereditary_and) (h4 : bounded_degree_and_evaluation_matrix) : ∃ e : ℕ, ∀ (m : ℕ) (F : Type) [Field F] [CharZero F]
    [IsAlgClosed F] (S : Fin (m + 1) → F) (f : MvPolynomial (Fin (m + 1)) ℤ) (Y : ℕ), f ≠ 0 → monomial_product_eval_multilinear_expansion_and_weighted_bounds f Y → aeval S f = 0 →
    ∃ S' : Fin m → F, ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (index_map_x : Fin m → L)
      (ev : integral_closure_with_rationals T →+* F) (N X Z : ℕ), 2 ≤ X → (Y + 2) * Y + Y ≤ X → cone_data_transcendence_cone_existence S' X Z T index_map_x ev N →
      X ≤ X ^ e ∧ ∃ (ξ : Fin (m + 1) → L) (N' : ℕ), cone_data_transcendence_cone_existence S (X ^ e) Z T ξ ev N' := by
  have p2 := polynomially_bounded_transcendence_valuation_bounds.identity_is_polynomial_growth.add polynomially_bounded_transcendence_valuation_bounds.identity_is_polynomial_growth
  obtain ⟨e, he⟩ := ((property_preserved_under_composition_polynomial_height_bounds_8 p2).add (p2.mul p2)).add ((polynomially_bounded_transcendence_valuation_bounds.const 8).mul polynomially_bounded_transcendence_valuation_bounds.identity_is_polynomial_growth)
  refine ⟨e, fun m F _ _ _ S f Y pair_zero_eq_eq hf hS0 => ?_⟩
  obtain ⟨c, N₁, Q, theta_nonvanishing_bound, hc, nd, imaginary_part_det, lc, hQ, h_unipotent_bound⟩ := shear_map h1 hS pair_zero_eq_eq hf
  refine ⟨fun j => c 0 * S j.succ - c j.succ * S 0, fun σ L _ _ _ _ T index_map_x ev N X Z valuation_shifted_count h_proper_analytic_action_2 M => ?_⟩
  have he : root_of_mapped_polynomial (X + X) + (X + X) * (X + X) + 8 * X ≤ X ^ e := he X valuation_shifted_count
  refine ⟨by omega, ?_⟩
  have variable_in_iterated_poly_has_degree_one : ∀ i, c i ≤ 2 ^ X := fun i => up_degree_bound_symmetric_polynomials (hc i).2 (by omega)
  have c0 : (c 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  have h_obtained_3 : (c 0 : F) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  obtain ⟨w, kronecker_delta_index, period_matrix_col0⟩ : ∃ w : Fin (m + 1) → L, w 0 = 0 ∧ ∀ j : Fin m, c 0 * w j.succ = index_map_x j :=
    ⟨Fin.cons 0 fun j => index_map_x j / c 0, rfl, fun j => mul_div_cancel₀ _ c0⟩
  have weight_bound_mul : 0 < N * c 0 := Nat.mul_pos M.pos (hc 0).1
  have hν := product_of_powers_of_two_bound M.le (variable_in_iterated_poly_has_degree_one 0)
  have hw : ∀ i, field_elem_height_bound_at_power_of_two T ((N * c 0 : ℕ) * w i) (X + X) := Fin.cases (by rw [kronecker_delta_index, mul_zero]; exact height_zero_polynomial_height_bounds_8) fun j => by
    rw [Nat.cast_mul, mul_assoc, period_matrix_col0]; exact height_monotone_in_index (M.hs j) (Nat.le_add_right _ _)
  have theta_power_homogeneous_poly : ∀ i, w i ∈ integral_closure_with_rationals T := fun i => torsion_free_integral_domain weight_bound_mul (hw i).val_in_ring_of_int
  have derivation_jacobian_matrix : ∀ i, val ev (w i) + c i * (S 0 / c 0) = S i := Fin.cases (by rw [kronecker_delta_index, val_zero_eq_zero_cost_monotonicity_and_valuation_properties]; field_simp; simp) fun j => by
    have := M.ev_eq_z j
    rw [← period_matrix_col0, valuation_val_mul ev (natCast_mem _ _) (theta_power_homogeneous_poly _), val_nat] at this
    field_simp
    linear_combination this
  obtain ⟨p, pm, pd, pc, perm_cond_apply⟩ := monic_polynomial_from_leading_coeff w (s := 0) nd lc theta_nonvanishing_bound (by simp)
  simp only [map_zero, Polynomial.coeff_zero, sub_zero] at pc
  obtain ⟨t, theta_function_term_theta_series_analytic_framework, ht, witt_vector_iterated_verschiebung⟩ := (h0 σ L T M.basis F).2 ev p (S 0 / c 0) pm
    (fun k => pc k ▸ mul_mem (aeval_in_over_ring _ theta_power_homogeneous_poly _) (mem_adjoin_of_ratCast T _)) (by
      have a := h_unipotent_bound F (fun i => val ev (w i)) (S 0 / c 0)
      simp only [derivation_jacobian_matrix] at a
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans (nd.trans pd.symm).le))] at a
      have b := congrArg (· * (((N₁ : ℚ)⁻¹ : ℚ) : F)) (a.trans hS0)
      simp only [Finset.sum_mul, zero_mul] at b
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) b
      rw [pc, valuation_val_mul ev (aeval_in_over_ring _ theta_power_homogeneous_poly _) (mem_adjoin_of_ratCast T _), val_phi_aeval ev theta_power_homogeneous_poly, val_rational_eq_id, Polynomial.coeff_map, adjoin_aeval_eq]
      ring)
  have hQ' : ∀ k, monomial_product_eval_multilinear_expansion_and_weighted_bounds (Q.coeff k) (X + X) := fun k => mv_poly_height_bound_mono (hQ k) (by omega)
  have hr := height_root_of_poly_eval h1 h4 M.basis nd (by omega) lc theta_nonvanishing_bound hQ' weight_bound_mul hν hw height_zero_polynomial_height_bounds_8 (by simp) ((perm_cond_apply t).1 ht)
  have hA := power_bound_2pow hν (mv_poly_const_height_bound_iff (lc ▸ hQ' _))
  have e_two_arg_function : 0 < (N * c 0) ^ (X + X) * N₁.natAbs := Nat.mul_pos (pow_pos weight_bound_mul _) (Int.natAbs_pos.2 theta_nonvanishing_bound)
  generalize (N * c 0) ^ (X + X) * N₁.natAbs = A at hr hA e_two_arg_function
  have sq : (X + X) * (X + X) = 4 * (X * X) := by ring
  refine ⟨fun i => w i + c i * t, N * c 0 * A, M.basis, Nat.mul_pos weight_bound_mul e_two_arg_function, up_degree_bound_symmetric_polynomials (product_of_powers_of_two_bound hν hA) (by omega), fun i => ?_,
    fun i => ?_, fun j => ?_, (alg_indep_rank_monotone _ ?_).2, M.indep⟩
  · have e1 : ((N * c 0 * A : ℕ) : L) * (w i + c i * t) =
        A * ((N * c 0 : ℕ) * w i) + (N * c 0 * c i : ℕ) * (A * t) := by push_cast; ring
    rw [e1]
    exact height_monotone_in_index (height_add_le_max_plus_one_polynomial_height_bounds_8 (Y := root_of_mapped_polynomial (X + X) + (X + X) * (X + X) + 4 * X) (height_monotone_in_index (height_mul_le_sum (nat_height_bound_polynomial_height_bounds_8 hA) (hw i)) (by omega))
      (height_monotone_in_index (height_mul_le_sum (nat_height_bound_polynomial_height_bounds_8 (product_of_powers_of_two_bound hν (variable_in_iterated_poly_has_degree_one i))) hr) (by omega))) (by omega)
  · rw [valuation_additive_height_bound_algebraic_independence ev (theta_power_homogeneous_poly i) (mul_mem (natCast_mem _ _) theta_function_term_theta_series_analytic_framework), valuation_val_mul ev (natCast_mem _ _) theta_function_term_theta_series_analytic_framework, val_nat, witt_vector_iterated_verschiebung, derivation_jacobian_matrix]
  · obtain ⟨G, hG, gb_result⟩ := M.poly j
    have C0prime_lower_bound : (X + 1 + 1) * X = X * X + 2 * X := by ring
    refine ⟨_, mv_poly_height_bound_mono (mv_poly_height_bound_aeval hG fun i => mv_poly_binomial_height_bound (variable_in_iterated_poly_has_degree_one 0) (variable_in_iterated_poly_has_degree_one i.succ) i.succ 0) (by omega), ?_⟩
    rw [comp_aeval_apply, ← gb_result]
    congr 2
    funext i
    simp [kronecker_delta_index, ← period_matrix_col0]
    ring
  · have al : Algebra.IsAlgebraic (kernel_sub T) L := M.basis.isAlgebraic_field
    have := adjoin_finite_algebraic_is_finite_dim (K := kernel_sub T) index_map_x
    have epsilon_fn : ∀ i, w i ∈ IntermediateField.adjoin (kernel_sub T) (Set.range index_map_x) :=
      Fin.cases (kronecker_delta_index ▸ zero_mem _) fun j => by
        rw [eq_div_of_mul_eq c0 ((mul_comm _ _).trans (period_matrix_col0 j))]
        exact div_mem (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩) (natCast_mem _ _)
    have r1 := adjoin_single_finite_dim_le_degree (K := IntermediateField.adjoin (kernel_sub T) (Set.range index_map_x)) pm.ne_zero (fun k => by
      rw [range_subset_of_mem_range, pc]; exact mul_mem (aeval_in_over_ring _ epsilon_fn _) (SubfieldClass.ratCast_mem _ _)) ht
    rw [range_subset_of_mem_range] at r1
    refine ((adjoin_single_is_finite_dimensional _).trans r1).mono subset_rfl (adjoin_subset_of_subfield (E := (IntermediateField.adjoin _ {t}).toSubfield)
      (fun a => IntermediateField.algebraMap_mem _ (⟨a, IntermediateField.algebraMap_mem _ a⟩ :
        IntermediateField.adjoin (kernel_sub T) (Set.range index_map_x))) (Set.range_subset_iff.2 fun i => add_mem
        (IntermediateField.algebraMap_mem _ (⟨w i, epsilon_fn i⟩ : IntermediateField.adjoin (kernel_sub T) (Set.range index_map_x)))
        (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ t))))
      ((Nat.mul_le_mul (show p.natDegree ≤ X by omega) M.rank).trans (by omega))

theorem bound_integral_scaling (h1 : poly_q) (hS : univariate_substitution_height_bound) (h0 : bottom_hereditary_and) (h4 : bounded_degree_and_evaluation_matrix) : specialization_to_transcendence_basis := by
  obtain ⟨e, st⟩ := hensel_derivative_val_one_factorization h1 hS h0 h4
  intro m
  induction m with
  | zero =>
    refine fun C => ⟨1, fun F _ _ _ S P lie_adjoint_and_bilinear_forms => ?_⟩
    obtain ⟨L, _, _, _, T, ev, M⟩ := build_monic_poly h0 S (Z := P ^ C) lie_adjoint_and_bilinear_forms fun f _ hf => by
      rw [eq_C_of_isEmpty f] at hf ⊢
      rw [show f.coeff 0 = 0 by simpa using hf, map_zero]
    exact ⟨0, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, by simp, M⟩
  | succ m ih =>
    intro C
    obtain ⟨C', ih⟩ := ih (e * C)
    have weierstrass_rhs_toK : polynomially_bounded_transcendence_valuation_bounds fun P => P ^ C := ⟨C, fun _ _ => le_rfl⟩
    obtain ⟨a, ha⟩ := (((weierstrass_rhs_toK.add (polynomially_bounded_transcendence_valuation_bounds.const 2)).mul weierstrass_rhs_toK).add weierstrass_rhs_toK).add polynomially_bounded_transcendence_valuation_bounds.identity_is_polynomial_growth
    refine ⟨a * C' * e + 1, fun F _ _ _ S P lie_adjoint_and_bilinear_forms => ?_⟩
    by_cases h : Indep S (P ^ C)
    · obtain ⟨L, _, _, _, T, ev, M⟩ := build_monic_poly h0 S lie_adjoint_and_bilinear_forms h
      exact ⟨m + 1, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, Nat.le_self_pow (by omega) P, M⟩
    unfold Indep at h
    push Not at h
    obtain ⟨f, hf, e0, pair_zero_eq_eq⟩ := h
    obtain ⟨S', st⟩ := st m F S f _ pair_zero_eq_eq hf e0
    have ha : (P ^ C + 2) * P ^ C + P ^ C + P ≤ P ^ a := ha P lie_adjoint_and_bilinear_forms
    obtain ⟨r, X, L, _, _, _, T, index_map_x, ev, N, multiplication_is_invariant, compose_polynomial_with_arg, adjoint_kernel_and_exponential_coordinate_bounds, M⟩ := ih F S' (P ^ a) (by omega)
    obtain ⟨st_decompose, ξ, N', M'⟩ := st _ L T index_map_x ev N X _ (by omega) (by omega) M
    rw [pow_mul] at M'
    refine ⟨r, X ^ e, L, _, _, inferInstance, T, ξ, ev, N', by omega, by omega, ?_, M'⟩
    refine (Nat.pow_le_pow_left adjoint_kernel_and_exponential_coordinate_bounds e).trans ?_
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
end matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2
