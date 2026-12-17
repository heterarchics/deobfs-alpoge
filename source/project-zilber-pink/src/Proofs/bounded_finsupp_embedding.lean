import Proofs.taylor_analytic_operator

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.weight_diagonal_matrix
open Matrix MvPolynomial Filter Topology Metric
variable {s N i : ℕ} {A : algebraic_element s → Fin s → algebraic_element s} {p : algebraic_element s} {f g : algebraic_element s → ℂ}

def log_ratio_expr (ν : Fin s →₀ ℕ) : List (Fin s) := (List.finRange s).flatMap fun a => List.replicate (ν a) a
@[to_additive] theorem prod_wd {M : Type} [CommMonoid M] (g : Fin s → M) (ν : Fin s →₀ ℕ) :
    ((log_ratio_expr ν).map g).prod = ∏ a, g a ^ ν a := by
  rw [Fin.prod_univ_def, log_ratio_expr]
  induction List.finRange s with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_replicate, List.prod_replicate,
      List.map_cons, List.prod_cons]
theorem expand_finsupp_length (ν : Fin s →₀ ℕ) : (log_ratio_expr ν).length = ν.degree := by
  rw [log_ratio_expr, List.length_flatMap, ← Fin.sum_univ_def, Finsupp.degree_eq_sum]; simp
theorem expand_finsupp_count (ν : Fin s →₀ ℕ) (b : Fin s) : (log_ratio_expr ν).count b = ν b := by
  rw [log_ratio_expr, List.count_flatMap, ← Fin.sum_univ_def]; simp [List.count_replicate]
def F_S_inverse (ν : matrix_entries_in_subring_factorization_bound_matrix_iterates s i) : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a => ν.1 a
theorem bounded_finsupp_embedding_injective : Function.Injective (F_S_inverse : matrix_entries_in_subring_factorization_bound_matrix_iterates s i → _) := fun _ _ e => Subtype.ext (funext fun a => Fin.ext (DFunLike.congr_fun e a))
theorem bounded_finsupp_degree_le (ν : matrix_entries_in_subring_factorization_bound_matrix_iterates s i) : (F_S_inverse ν).degree ≤ i := (Finsupp.degree_eq_sum _).trans_le ν.2
theorem bounded_finsupp_surjective {α : Fin s →₀ ℕ} (h : α.degree ≤ i) : ∃ ν : matrix_entries_in_subring_factorization_bound_matrix_iterates s i, F_S_inverse ν = α := ⟨⟨fun a => ⟨α a, Nat.lt_succ_of_le
  ((Finsupp.le_degree a α).trans h)⟩, (Finsupp.degree_eq_sum α).ge.trans h⟩, Finsupp.ext fun _ => rfl⟩
abbrev is_mvpolynomial_family (s : ℕ) := MvPolynomial (Fin s) ℂ
def S (f : algebraic_element s → ℂ) (p : algebraic_element s) : is_mvpolynomial_family s →ₗ[ℂ] ℂ := (basisMonomials _ _).constr ℂ fun ν => downward_map (constant_direction_field s) (log_ratio_expr ν) f p
theorem linear_map_on_monomial_multivariate_polynomial_analytic_bounds (ν : Fin s →₀ ℕ) : S f p (monomial ν 1) = downward_map (constant_direction_field s) (log_ratio_expr ν) f p := (basisMonomials _ _).constr_basis ℂ _ ν
theorem S_commutes_with_X (hf : AnalyticAt ℂ f p) (b : Fin s) (P : is_mvpolynomial_family s) : S (downward_map (constant_direction_field s) [b] f) p P = S f p (P * X b) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q h k => rw [add_mul, map_add, map_add, h, k]
  | monomial ν c =>
    rw [← mul_one c, ← smul_eq_mul c, ← smul_monomial, smul_mul_assoc, map_smul, map_smul, ← pow_one (X b),
      ← monomial_add_single, linear_map_on_monomial_multivariate_polynomial_analytic_bounds, linear_map_on_monomial_multivariate_polynomial_analytic_bounds, ← primrec_fst_of_tuple]
    exact congrArg _ (perm_2 hf (List.perm_iff_count.2 fun a => by
      simp [expand_finsupp_count, List.count_singleton, Finsupp.single_apply])).self_of_nhds
def main_arithmetic_geometry_results (k : ℕ) (R : is_mvpolynomial_family s) : Prop := ∀ α : Fin s →₀ ℕ, k ≤ α.degree → R.coeff α = 0
theorem three_term_max_bound {P : is_mvpolynomial_family s} (h : main_arithmetic_geometry_results (i + 1) P) (T : is_mvpolynomial_family s →ₗ[ℂ] ℂ) :
    T P = ∑ μ : matrix_entries_in_subring_factorization_bound_matrix_iterates s i, P.coeff (F_S_inverse μ) * T (monomial (F_S_inverse μ) 1) := by
  simp only [← smul_eq_mul, ← map_smul T, ← map_sum T]
  refine congrArg T (MvPolynomial.ext _ _ fun α => ?_)
  simp only [coeff_sum, coeff_smul, coeff_monomial]
  rcases le_or_gt α.degree i with l | l
  · obtain ⟨ν, rfl⟩ := bounded_finsupp_surjective l
    simp [bounded_finsupp_embedding_injective.eq_iff]
  · exact (h α l).trans (Finset.sum_eq_zero fun μ _ => by rw [if_neg fun e : F_S_inverse μ = α => (bounded_finsupp_degree_le μ).not_gt (e ▸ l), smul_zero]).symm
theorem matrix_row_mv_poly_product_homogeneous (M : Matrix (Fin s) (Fin s) ℂ) (l : List (Fin s)) : (l.map M.toMvPolynomial).prod.IsHomogeneous l.length := by
  induction l with
  | nil => exact isHomogeneous_one _ _
  | cons a l ih => rw [List.length_cons, add_comm]; exact (M.toMvPolynomial_isHomogeneous a).mul ih
theorem sym (hA : AnalyticAt ℂ A p) (l : List (Fin s)) : ∀ h, AnalyticAt ℂ h p → ∃ R, main_arithmetic_geometry_results l.length R ∧ ∀ f, AnalyticAt ℂ f p →
    downward_map A l (fun w => h w * f w) p = S f p (C (h p) * (l.map (of (A p)).toMvPolynomial).prod + R) := by
  induction l using List.reverseRecOn with
  | nil => exact fun h _ => ⟨0, fun _ _ => rfl, fun f _ => by
      rw [add_zero, C_mul', map_smul, List.map_nil, List.prod_nil, ← C_1, C_apply, linear_map_on_monomial_multivariate_polynomial_analytic_bounds,
        List.eq_nil_of_length_eq_zero (expand_finsupp_length 0)]; rfl⟩
  | append_singleton l a ih =>
    intro h hh
    have index_three := fun b => hh.fun_mul (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hA a) b)
    have f_i_nonzero := fun f (hf : AnalyticAt ℂ f p) b => analytic (A := constant_direction_field s) analyticAt_const hf [b]
    obtain ⟨R, r1, r2⟩ := ih _ (analytic hA hh [a])
    choose Q q_bracket_bound pm_identity using fun b => ih _ (index_three b)
    refine ⟨C (downward_map A [a] h p) * (l.map (of (A p)).toMvPolynomial).prod + R + ∑ b, Q b * X b, fun α e => ?_, fun f hf => ?_⟩
    · rw [List.length_append, List.length_singleton] at e
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, ((matrix_row_mv_poly_product_homogeneous _ l).C_mul _).coeff_eq_zero (by omega), r1 α (by omega), coeff_sum, zero_add, zero_add]
      refine Finset.sum_eq_zero fun b _ => notMem_support_iff.1 fun m => ?_
      rw [support_mul_X, Finset.mem_map] at m
      obtain ⟨β, m, rfl⟩ := m
      exact mem_support_iff.1 m (q_bracket_bound b β (by simpa using e))
    · rw [primrec_fst_of_tuple, (gamma_component_divisibility (hasDeriv_mul_eventuallyEq hh hf a) l).self_of_nhds, add hA ((analytic hA hh _).fun_mul hf) (hh.fun_mul (analytic hA hf _)), r2 f hf,
        show (fun w => h w * downward_map A [a] f w) = fun w => ∑ b, 1 * (h w * A w a b * downward_map (constant_direction_field s) [b] f w) from funext fun w =>
          (congrArg _ (continuousLinearMap_expand _ _)).trans ((Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun b _ => by
            rw [one_mul, mul_right_comm, ← mul_assoc]; rfl)),
        (linear_combination_of_evaluations _ _ hA (fun b _ => (index_three b).fun_mul (f_i_nonzero f hf b)) l).self_of_nhds]
      simp only [one_mul, pm_identity _ _ (f_i_nonzero f hf _), S_commutes_with_X hf, ← map_sum, ← map_add]
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, toMvPolynomial, add_left_comm,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact congrArg (fun x => S f p (_ + x)) (Finset.sum_congr rfl fun b _ => by
        rw [← C_mul_X_eq_monomial, map_mul, of_apply]; ring)
def c_i_nonzero (i : ℕ) (M : Matrix (Fin s) (Fin s) ℂ) : Matrix (matrix_entries_in_subring_factorization_bound_matrix_iterates s i) (matrix_entries_in_subring_factorization_bound_matrix_iterates s i) ℂ :=
  of fun μ ν => (bind₁ M.toMvPolynomial (monomial (F_S_inverse ν) 1)).coeff (F_S_inverse μ)
theorem bind_one_monomial_product (g : Fin s → is_mvpolynomial_family s) (ν : Fin s →₀ ℕ) : bind₁ g (monomial ν 1) = ((log_ratio_expr ν).map g).prod := by
  rw [prod_wd]
  exact (aeval_monomial g ν 1).trans (by rw [map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _])
theorem det_of_minors_multiplicative (M M' : Matrix (Fin s) (Fin s) ℂ) : (c_i_nonzero i (M * M')).det = (c_i_nonzero i M).det * (c_i_nonzero i M').det := by
  rw [mul_comm, ← det_mul]
  refine congrArg det (Matrix.ext fun μ ν => ?_)
  rw [c_i_nonzero, of_apply, funext (toMvPolynomial_mul M M'), ← bind₁_bind₁]
  exact (three_term_max_bound (i := i) (fun α e => by
    rw [bind_one_monomial_product]; exact (matrix_row_mv_poly_product_homogeneous M _).coeff_eq_zero (((expand_finsupp_length _).trans_le (bounded_finsupp_degree_le ν)).trans_lt e).ne')
    (lcoeff ℂ (F_S_inverse μ) ∘ₗ (bind₁ M'.toMvPolynomial).toLinearMap)).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
theorem Z_F_family (s i : ℕ) : ∃ m, ∀ M : Matrix (Fin s) (Fin s) ℂ, (c_i_nonzero i M).det = M.det ^ m := by
  obtain ⟨m, hm⟩ : ∃ m, ∀ a, ∑ ν : matrix_entries_in_subring_factorization_bound_matrix_iterates s i, F_S_inverse ν a = m := by
    rcases isEmpty_or_nonempty (Fin s) with _ | ⟨⟨b⟩⟩
    · exact ⟨0, isEmptyElim⟩
    refine ⟨∑ ν : matrix_entries_in_subring_factorization_bound_matrix_iterates s i, F_S_inverse ν b, fun a => Fintype.sum_bijective (fun ν : matrix_entries_in_subring_factorization_bound_matrix_iterates s i => (⟨fun c => ν.1 (Equiv.swap a b c),
      (Equiv.sum_comp (Equiv.swap a b) fun c => (ν.1 c : ℕ)).trans_le ν.2⟩ : matrix_entries_in_subring_factorization_bound_matrix_iterates s i)) (Function.Involutive.bijective fun ν =>
        Subtype.ext (funext fun c => congrArg ν.1 (Equiv.swap_apply_self a b c))) _ _ fun ν => ?_⟩
    simp [F_S_inverse]
  have d : ∀ D : Fin s → ℂ, (c_i_nonzero i (diagonal D)).det = (diagonal D).det ^ m := fun D => by
    have : c_i_nonzero i (diagonal D) = diagonal fun ν => ∏ a, D a ^ F_S_inverse ν a := Matrix.ext fun μ ν => by
      have e : ∀ a, (diagonal D).toMvPolynomial a = C (D a) * X a := fun a => (Finset.sum_eq_single a
        (fun b _ n => by rw [diagonal_apply_ne' _ n, map_zero]) (by simp)).trans (by rw [diagonal_apply_eq, C_mul_X_eq_monomial])
      rw [c_i_nonzero, of_apply, bind_one_monomial_product, prod_wd]
      simp only [e, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
      rw [← prod_wd X, ← bind_one_monomial_product, bind₁_X_left, AlgHom.id_apply, coeff_C_mul, coeff_monomial]
      rcases eq_or_ne ν μ with rfl | n
      exacts [by simp, by rw [if_neg (bounded_finsupp_embedding_injective.ne n), mul_zero, diagonal_apply_ne' _ n]]
    rw [this, det_diagonal, det_diagonal, Finset.prod_comm, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun a _ => by rw [Finset.prod_pow_eq_pow_sum, hm]
  refine ⟨m, fun M => diagonal_transvection_induction (fun M => (c_i_nonzero i M).det = M.det ^ m) M (fun D _ => d D)
    (fun ⟨a, b, n, c⟩ => ?_) fun M M' h h' => by rw [det_of_minors_multiplicative, h, h', det_mul, mul_pow]⟩
  have e1 := det_of_minors_multiplicative (i := i) (transvection a b c) (transvection a b (-c))
  have e2 := det_of_minors_multiplicative (i := i) (transvection a b c * transvection a b c) (diagonal (Pi.mulSingle a 2))
  rw [transvection_mul_transvection_same _ _ n, add_neg_cancel, transvection_zero, ← diagonal_one, d, diagonal_one, det_one,
    one_pow] at e1
  rw [show transvection a b c * transvection a b c * diagonal (Pi.mulSingle a 2) = diagonal (Pi.mulSingle a 2) * transvection a b c by
    rw [transvection_mul_transvection_same _ _ n]
    ext x y
    rw [mul_diagonal, diagonal_mul]
    by_cases h : a = x ∧ b = y
    · obtain ⟨rfl, rfl⟩ := h
      simp [transvection, n, n.symm, two_mul]
    rw [transvection, transvection, Matrix.add_apply, Matrix.add_apply, single_apply_of_ne _ _ _ _ _ h, single_apply_of_ne _ _ _ _ _ h]
    rcases eq_or_ne x y with rfl | h <;> simp [h], det_of_minors_multiplicative, det_of_minors_multiplicative, mul_comm, d,
    mul_left_inj' (pow_ne_zero _ (by rw [det_diagonal, Finset.prod_pi_mulSingle']; simp)), left_eq_mul₀ (left_ne_zero_of_mul_eq_one e1.symm)] at e2
  rw [TransvectionStruct.det, one_pow]
  exact e2

theorem determinant_power_analytic_identity_instance : determinant_power_analytic_identity := fun s i => (Z_F_family s i).imp fun m hm A h f p hA hh hf => by
  choose R r1 r2 using fun ν : matrix_entries_in_subring_factorization_bound_matrix_iterates s i => sym hA (log_ratio_expr (F_S_inverse ν)) h hh
  simp only [expand_finsupp_length, ← bind_one_monomial_product] at r1 r2
  have z : ∀ (ν : matrix_entries_in_subring_factorization_bound_matrix_iterates s i) α, (F_S_inverse ν).degree < α.degree → (bind₁ (of (A p)).toMvPolynomial (monomial (F_S_inverse ν) 1)).coeff α = 0 :=
    fun ν α e => by rw [bind_one_monomial_product]; exact (matrix_row_mv_poly_product_homogeneous _ _).coeff_eq_zero ((expand_finsupp_length _).trans_lt e).ne'
  have t : (h p • c_i_nonzero i (of (A p))).BlockTriangular fun ν => (F_S_inverse ν).degree := fun μ ν e => mul_eq_zero_of_right _ (z ν _ e)
  have t' := t.add (N := of fun μ ν => (R ν).coeff (F_S_inverse μ)) fun μ ν e => r1 ν _ e.le
  have e := t.det.trans (.trans (Finset.prod_congr rfl fun k _ => congrArg det (Matrix.ext fun μ ν =>
    (add_eq_left.2 (r1 ν _ (ν.2.trans μ.2.symm).le)).symm)) t'.det.symm)
  rw [← hm, mul_comm _ (_ ^ _), ← det_smul, e, ← det_transpose, taylor_determinant, taylor_determinant, ← det_mul]
  refine congrArg det (Matrix.ext fun ν μ => (r2 ν _ (hf μ)).trans ((three_term_max_bound (i := i) (fun α e => ?_) _).trans
    (Finset.sum_congr rfl fun l _ => by rw [linear_map_on_monomial_multivariate_polynomial_analytic_bounds, MvPolynomial.coeff_add, coeff_C_mul]; rfl)))
  rw [MvPolynomial.coeff_add, coeff_C_mul, z ν α ((bounded_finsupp_degree_le ν).trans_lt e), r1 ν α ((bounded_finsupp_degree_le ν).trans (Nat.le_of_succ_le e)), mul_zero, add_zero]

end almost_complex_lattice_automorphic.Z.weight_diagonal_matrix
