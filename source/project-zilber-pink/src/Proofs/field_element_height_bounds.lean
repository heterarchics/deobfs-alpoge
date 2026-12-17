import Proofs.quadratic_form_lattice_transform
import Proofs.diophantine_approximation_bounds_5

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R.H
export almost_complex_lattice_automorphic.conjecture_hypothesis_coercions (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar bounded_skew_adjoint_approximation nonvanishing_scalar_existence submodule_membership_bound_matrix_determinant_diophantine_approximation def_conjecture_hypothesis_coercions_4 galois_conjugate_height_transfer height_bound_sum_elim cyclic_vector_property_cartan_subalgebra_spectral)
open Matrix Complex IntermediateField
open conjecture_hypothesis_coercions.P hiding det star
section
variable {T : ℝ} {k k' : ℕ} {x y : ℂ} {a b c : Type}
theorem bound_star_invariant {B : ℝ} (h : bounded_integral_element_conjecture_hypothesis_coercions B x) : bounded_integral_element_conjecture_hypothesis_coercions B (star x) := conjecture_hypothesis_coercions.P.star h
theorem sum_bounded_by_exp [Fintype a] {B B' : ℝ} (f : a → ℂ) (h : ∀ i, bounded_integral_element_conjecture_hypothesis_coercions B (f i)) (hc : (Fintype.card a : ℝ) ≤ Real.exp B') :
    bounded_integral_element_conjecture_hypothesis_coercions (B' + B) (∑ i, f i) := by simpa using linear_combination_of_evaluations .univ 1 f (fun i _ => h i) (by simpa using hc)
def matrix_entry_bound_diophantine_approximation_bounds_7 (T : ℝ) (k : ℕ) (M : Matrix a b ℂ) : Prop := ∀ i j, bounded_integral_element_conjecture_hypothesis_coercions (T ^ k) (M i j)
theorem matrix_entry_bound_diophantine_approximation_bounds_7.matrix_entry_bound_conjTranspose {M : Matrix a b ℂ} (h : matrix_entry_bound_diophantine_approximation_bounds_7 T k M) : matrix_entry_bound_diophantine_approximation_bounds_7 T k Mᴴ := fun _ _ => bound_star_invariant (h _ _)
theorem hint (n : ℤ) (h : |(n : ℝ)| ≤ T ^ k) : bounded_integral_element_conjecture_hypothesis_coercions (T ^ k) n := int n (by linarith [Real.add_one_le_exp (T ^ k)])
variable (t : 2 ≤ T)
include t
theorem bound_monotone_exponent (h : bounded_integral_element_conjecture_hypothesis_coercions (T ^ k) x) (l : k ≤ k' := by omega) : bounded_integral_element_conjecture_hypothesis_coercions (T ^ k') x := mono h (computable_pred_nat_le_computable_function_closure_5 t l)
theorem matrix_entry_bound_diophantine_approximation_bounds_7.up {M : Matrix a b ℂ} (h : matrix_entry_bound_diophantine_approximation_bounds_7 T k M) (l : k ≤ k' := by omega) : matrix_entry_bound_diophantine_approximation_bounds_7 T k' M := fun _ _ => bound_monotone_exponent t (h _ _) l
theorem bound_mul_diophantine_approximation_bounds_7 (h : bounded_integral_element_conjecture_hypothesis_coercions (T ^ k) x) (h' : bounded_integral_element_conjecture_hypothesis_coercions (T ^ k) y) : bounded_integral_element_conjecture_hypothesis_coercions (T ^ (k + 1)) (x * y) := mono (mul h h') (p_ne_two_jet_integral_uniqueness t k)
theorem house_pow_le_pow_house {p : ℕ} (l : p ≤ T) (h : bounded_integral_element_conjecture_hypothesis_coercions (T ^ k) x) : bounded_integral_element_conjecture_hypothesis_coercions (T ^ (k + 1)) (x ^ p) :=
  mono (pow h p) (by rw [pow_succ']; exact mul_le_mul_of_nonneg_right l (by positivity))
theorem bound_sum_fintype [Fintype a] (l : Fintype.card a ≤ T) {f : a → ℂ} (h : ∀ i, bounded_integral_element_conjecture_hypothesis_coercions (T ^ (k + 1)) (f i)) : bounded_integral_element_conjecture_hypothesis_coercions (T ^ (k + 2)) (∑ i, f i) :=
  mono (sum_bounded_by_exp (B' := T ^ (k + 1)) f h (by
    linarith [Real.add_one_le_exp (T ^ (k + 1)), le_self_pow₀ (one_le_two.trans t) (k.add_one_ne_zero)])) (p_ne_two_jet_integral_uniqueness t _)
theorem bound_add_diophantine_approximation_bounds_7 (h : bounded_integral_element_conjecture_hypothesis_coercions (T ^ (k + 1)) x) (h' : bounded_integral_element_conjecture_hypothesis_coercions (T ^ (k + 1)) y) : bounded_integral_element_conjecture_hypothesis_coercions (T ^ (k + 2)) (x + y) := by
  simpa using bound_sum_fintype t (f := ![x, y]) (by simpa using t) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem matrix_entry_bound_diophantine_approximation_bounds_7.mul [Fintype b] (l : Fintype.card b ≤ T) {M : Matrix a b ℂ} {N : Matrix b c ℂ} (h : matrix_entry_bound_diophantine_approximation_bounds_7 T k M) (h' : matrix_entry_bound_diophantine_approximation_bounds_7 T k N) :
    matrix_entry_bound_diophantine_approximation_bounds_7 T (k + 2) (M * N) := fun _ _ => bound_sum_fintype t l fun _ => bound_mul_diophantine_approximation_bounds_7 t (h _ _) (h' _ _)
theorem matrix_entry_bound_diophantine_approximation_bounds_7.det {r : ℕ} (l : r ≤ T) {M : Matrix (Fin r) (Fin r) ℂ} (h : matrix_entry_bound_diophantine_approximation_bounds_7 T (k + 1) M) : bounded_integral_element_conjecture_hypothesis_coercions (T ^ (k + 3)) M.det :=
  mono (conjecture_hypothesis_coercions.P.det M h) (by
    rw [pow_succ' T (k + 2)]
    exact mul_le_mul l ((add_le_add le_rfl (l.trans (le_self_pow₀ (one_le_two.trans t) (k.add_one_ne_zero)))).trans (p_ne_two_jet_integral_uniqueness t _))
      (by positivity) (by linarith))
open scoped ComplexOrder in
theorem denominator_clearing_span_integral [Fintype b] (l : Fintype.card b ≤ T) {v : a → b → ℂ} (h : ∀ i j, bounded_integral_element_conjecture_hypothesis_coercions (T ^ k) (v i j)) {x : b → ℂ}
    (hx : x ∈ Submodule.span ℂ (Set.range v)) (hi : ∀ j, IsIntegral ℤ (x j)) : ∃ d ≠ 0, bounded_integral_element_conjecture_hypothesis_coercions (T ^ (k + 4)) d ∧
      ∀ (w : b → ℂ), (∀ i, IsIntegral ℤ (w ⬝ᵥ v i)) → IsIntegral ℤ (d * w ⬝ᵥ x) := by
  obtain ⟨f, f1, f2, l_fixes_vector_c⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range v)
  choose I hI using f1
  have m : matrix_entry_bound_diophantine_approximation_bounds_7 T k (of f) := fun i j => show bounded_integral_element_conjecture_hypothesis_coercions _ (f i j) from hI i ▸ h _ j
  have l' := (Submodule.span ℂ (Set.range v)).finrank_le
  rw [Module.finrank_fintype_fun_eq_card] at l'
  obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (f2.ge hx)
  refine ⟨_, (PosDef.mul_conjTranspose_self (of f) (vecMul_injective_iff.2 l_fixes_vector_c)).det_pos.ne',
    (m.mul t l m.matrix_entry_bound_conjTranspose).det t ((Nat.cast_le.2 l').trans l), fun w hw => ?_⟩
  have e : (of f * (of f)ᴴ).det • u = ((∑ i, u i • f i) ᵥ* (of f)ᴴ) ᵥ* (of f * (of f)ᴴ).adjugate := by
    rw [show ∑ i, u i • f i = u ᵥ* of f from (vecMul_eq_sum u (of f)).symm, vecMul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc,
      mul_adjugate, vecMul_smul, vecMul_one]
  rw [dotProduct_sum, Finset.mul_sum]
  refine IsIntegral.sum _ fun i _ => ?_
  rw [dotProduct_smul, smul_eq_mul, ← mul_assoc, show _ * u i = _ from congrFun e i]
  refine IsIntegral.mul ?_ (hI i ▸ hw _)
  simp only [vecMul, dotProduct]
  refine IsIntegral.sum _ fun j _ => IsIntegral.mul (IsIntegral.sum _ fun s _ => (hi s).mul (m.matrix_entry_bound_conjTranspose _ _).1) ?_
  rw [adjugate_apply]
  refine holomorphic_function.det (S := (integralClosure ℤ ℂ).toSubring) fun p q => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [one_mem _, zero_mem _, (m.mul t l m.matrix_entry_bound_conjTranspose _ _).1]
theorem growth_factor_growth_sequence_moments {p q : ℕ} (lp : p ≤ T) (lq : q ≤ T) {c c' C α β α' β' d : ℂ} {f f' : a → ℂ} (i₀ : a) (c0 : c ≠ 0) (h_obtained_2 : c' ≠ 0)
    (h1 : bounded_integral_element_conjecture_hypothesis_coercions (T ^ k) α ∧ α ≠ 0 ∧ α ∈ monotone_sub) (h2 : bounded_integral_element_conjecture_hypothesis_coercions (T ^ k) β ∧ β ∈ monotone_sub) (h3 : bounded_integral_element_conjecture_hypothesis_coercions (T ^ k) α') (h4 : bounded_integral_element_conjecture_hypothesis_coercions (T ^ k) β' ∧ β' ≠ 0)
    (h5 : bounded_integral_element_conjecture_hypothesis_coercions (T ^ k) d ∧ d ≠ 0) (e1 : c * star c * α ^ p = C * β ^ q) (e2 : c' * star c' * α' ^ p = C * β' ^ q)
    (g_inverse_lipschitz : ∀ i, c' * star c * f i ^ p = C * f' i ^ q ∧ IsIntegral ℤ (f i)) (eventually_property_c_at_top : f i₀ ∈ monotone_sub ∧ f' i₀ ∈ monotone_sub ∧ f' i₀ ≠ 0 ∧
      cyclic_vector_property_cartan_subalgebra_spectral (Real.exp (T ^ k) - 1) (f i₀) ∧ cyclic_vector_property_cartan_subalgebra_spectral (Real.exp (T ^ k) - 1) (f' i₀))
    (bounded_height_and_index_main_implication : ∀ s : ℂ, (∀ i, IsIntegral ℤ (s * f' i)) → IsIntegral ℤ (s * (d * β))) :
    ∃ e ≠ 0, bounded_integral_element_conjecture_hypothesis_coercions (T ^ (k + 3)) e ∧ bounded_integral_element_conjecture_hypothesis_coercions (T ^ (k + 3)) (e * (c / c')) := by
  have s0 := star_ne_zero.2 c0
  have h_coefficient_update := star_ne_zero.2 h_obtained_2
  have w_of_EE_identity : ∀ i, C / (c' * star c) * f' i ^ q = f i ^ p := fun i => by rw [div_mul_eq_mul_div, ← (g_inverse_lipschitz i).1]; field_simp
  have w_of_WEx_identity : C / (c' * star c) * β ^ q = c / c' * α ^ p := by rw [div_mul_eq_mul_div, ← e1]; field_simp
  have W_cubed_zero : c / c' ∈ monotone_sub := by
    rw [← div_eq_iff (pow_ne_zero p h1.2.1), (eq_div_iff (pow_ne_zero q eventually_property_c_at_top.2.2.1)).2 (w_of_EE_identity i₀)] at w_of_WEx_identity
    exact w_of_WEx_identity ▸ div_mem (mul_mem (div_mem (pow_mem eventually_property_c_at_top.1 p) (pow_mem eventually_property_c_at_top.2.1 q)) (pow_mem h2.2 q)) (pow_mem h1.2.2 p)
  have W_Ex_zero_if_EE_eigen : IsIntegral ℤ (C / (c' * star c) * (d * β) ^ q) := by
    obtain rfl | q0 := q.eq_zero_or_pos
    · have := (g_inverse_lipschitz i₀).2.pow p
      rwa [← w_of_EE_identity, pow_zero, ← pow_zero (d * β)] at this
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (C / (c' * star c)) q0
    rw [← hs, ← mul_pow]
    exact (bounded_height_and_index_main_implication s fun i => IsIntegral.of_pow q0 (by rw [mul_pow, hs, w_of_EE_identity]; exact (g_inverse_lipschitz i).2.pow p)).pow q
  have z : ∀ {x y : ℂ}, bounded_integral_element_conjecture_hypothesis_coercions (T ^ k) x → bounded_integral_element_conjecture_hypothesis_coercions (T ^ k) y → bounded_integral_element_conjecture_hypothesis_coercions (T ^ (k + 3)) (d ^ q * x ^ p * y ^ q) := fun a b =>
    bound_mul_diophantine_approximation_bounds_7 t (bound_mul_diophantine_approximation_bounds_7 t (house_pow_le_pow_house t lq h5.1) (house_pow_le_pow_house t lp a)) (bound_monotone_exponent t (house_pow_le_pow_house t lq b))
  refine ⟨_, by simp [h1.2.1, h4.2, h5.2], z h1.1 h4.1, ?_, fun σ => ?_, .inr ?_⟩
  · convert W_Ex_zero_if_EE_eigen.mul (h4.1.1.pow q) using 1
    linear_combination -d ^ q * β' ^ q * w_of_WEx_identity
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 ?_
    rw [map_mul, norm_mul, mul_pow, star_commute_norm_identity W_cubed_zero, sq, mul_assoc ‖_‖, ← norm_mul, ← map_mul, sq,
      show d ^ q * α ^ p * β' ^ q * (c / c' * star (c / c')) = d ^ q * α' ^ p * β ^ q by
        rw [star_div₀]
        field_simp
        linear_combination d ^ q * β' ^ q * e1 - d ^ q * β ^ q * e2]
    exact mul_le_mul ((z h1.1 h4.1).2 σ) ((z h3 h2.1).2 σ) (norm_nonneg _) (Real.exp_pos _).le
  have bound_iterated := one_le_pow₀ (n := k) (one_le_two.trans t)
  have index_three := zero_le_one.trans bound_iterated
  obtain ⟨L, l1, choice_q_H_pi_bound⟩ := conjecture_hypothesis_coercions.finite_sum_bounded_measure (x := Real.exp (T ^ k) - 1) .univ (f := ![d, β', β, f i₀, f' i₀]) fun i _ => by
    fin_cases i
    exacts [h5.1.digit_weighted_with_piecewise_gamma index_three, h4.1.digit_weighted_with_piecewise_gamma index_three, h2.1.digit_weighted_with_piecewise_gamma index_three, eventually_property_c_at_top.2.2.2.1, eventually_property_c_at_top.2.2.2.2]
  replace choice_q_H_pi_bound := fun i => choice_q_H_pi_bound i (Finset.mem_univ i)
  refine ⟨L, l1.mono ((conjecture_hypothesis_coercions.nat_mul_exp_sub_one_le index_three zero_le_four (by rw [Finset.card_fin]; push_cast; linarith [Real.add_one_le_exp 4])).trans
    (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)), ?_⟩
  · rw [pow_add]; nlinarith [pow_le_pow_left₀ zero_le_two t 3]
  rw [(eq_div_iff (pow_ne_zero q eventually_property_c_at_top.2.2.1)).2 (w_of_EE_identity i₀)] at w_of_WEx_identity
  rw [show d ^ q * α ^ p * β' ^ q * (c / c') = d ^ q * β' ^ q * (c / c' * α ^ p) by ring, ← w_of_WEx_identity]
  exact mul_mem (mul_mem (pow_mem (choice_q_H_pi_bound 0) q) (pow_mem (choice_q_H_pi_bound 1) q)) (mul_mem (div_mem (pow_mem (choice_q_H_pi_bound 3) p) (pow_mem (choice_q_H_pi_bound 4) q)) (pow_mem (choice_q_H_pi_bound 2) q))
end
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R.H
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R.H
open Matrix Complex almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex tau_matrix extract_row_from_torus toR omega_is_good int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J conjugate_tau period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma)
open matrix_quadratic_form_bounds.torus_fourier_theta_series (real_cast_bound_at_level)
open W (symplectic_structure over_morphism_component_properties integrality_conditions_main section_data irreducibility_and_nonzero denominators_bounded_by)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain.T (determinant_mul_lie_lattice_entry_bounds inverse_representative_determinant_product toR_jacobian_eq up)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V det_conjugation_identity_galois_analytic_approximation digit_weighted_with_piecewise_gamma E prod_X_sub_C)
open good_tuple_structure_polynomial_representation_and_determinant_solvers (special_theta_set)
open W (multiplicative_submultiplicative)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T (poly_eval_comp)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g B : ℕ} {q : ℚ} {l : sq_matrix D.n ℚ} {r : Fin D.n → matrix_over g ℚ} {τ : vec_2 D.n ℝ → triplet_structure g} {x y v : vec_2 D.n ℝ} {ξ : vec_2 D.n ℂ}
  {σ : triplet_structure g} {T : ℝ} {B₀ : period_domain_seminorm_axiom_bundle D.L D.y₀}
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def theta_function_properties_trace_identities_and_valuation_bounds (T : ℝ) (P P' : Matrix ι ι ℤ) (H : Matrix ι ι ℂ) : Prop := holomorphic_function monotone_sub.toSubring H ∧
  ∃ d : ℕ, 0 < d ∧ d ≤ T ∧ matrix_entry_bound_diophantine_approximation_bounds_7 T 1 ((d : ℂ) • (complex_exponential_at_rational P' * H * complex_exponential_at_rational P))
end
theorem main_existence_bounded_integral (sp : bounded_skew_adjoint_approximation) (n : ℕ) : ∃ c : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q A : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℤ))
    (P P' : Matrix ι ι ℤ) (T : ℝ), Fintype.card ι ≤ n → 2 ≤ T → P * P' = 1 → Q.PosDef → A ^ 3 = -A → A ∈ Submodule.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' U) →
    (∀ u ∈ U, (∀ i j, |((P' * u * P) i j : ℝ)| ≤ T) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧ (int_matrix_to_real_matrix_quadratic_form_bounds u)ᵀ * Q = -(Q * int_matrix_to_real_matrix_quadratic_form_bounds u)) →
    theta_function_properties_trace_identities_and_valuation_bounds (T ^ c) P P' (I • real_cast_bound_at_level A) := by
  obtain ⟨c₀, sp⟩ := equiv_extension_preserves_injectivity sp n
  refine ⟨3 * c₀ + 3, fun ι _ _ Q A U P P' T n1 t e hQ hA hs hU => ?_⟩
  obtain ⟨c, c1, sp⟩ := sp _ n1
  let ε := (Fintype.equivFin ι).symm
  have e' : int_matrix_to_real_matrix_quadratic_form_bounds P * int_matrix_to_real_matrix_quadratic_form_bounds P' = 1 := by rw [← determinant_mul_lie_lattice_entry_bounds, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have k : ∀ u : Matrix ι ι ℤ, int_matrix_to_real_matrix_quadratic_form_bounds ((P' * u * P).submatrix ε ε) = (int_matrix_to_real_matrix_quadratic_form_bounds P' * int_matrix_to_real_matrix_quadratic_form_bounds u * int_matrix_to_real_matrix_quadratic_form_bounds P).submatrix ε ε := fun u => by
    rw [← determinant_mul_lie_lattice_entry_bounds, ← determinant_mul_lie_lattice_entry_bounds]; rfl
  have star_pair_index : ∀ {X Y : Matrix ι ι ℝ}, X = -Y → X.submatrix ε ε = -Y.submatrix ε ε := fun h => h ▸ rfl
  have T1 := (Nat.floor_le (zero_le_two.trans t)).trans_eq (pow_one T).symm
  obtain ⟨d, d0, d1, d2⟩ := sp (((int_matrix_to_real_matrix_quadratic_form_bounds P)ᴴ * Q * int_matrix_to_real_matrix_quadratic_form_bounds P).submatrix ε ε) ((int_matrix_to_real_matrix_quadratic_form_bounds P' * A * int_matrix_to_real_matrix_quadratic_form_bounds P).submatrix ε ε)
    ((fun u => (P' * u * P).submatrix ε ε) '' U) ⌊T⌋₊ ((hQ.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      (IsUnit.of_mul_eq_one _ e'))).submatrix ε.injective) (by
      rw [pow_three, submatrix_mul_equiv, submatrix_mul_equiv]
      refine star_pair_index ?_
      linear_combination (norm := noncomm_ring) int_matrix_to_real_matrix_quadratic_form_bounds P' * (hA + A * e' * A * int_matrix_to_real_matrix_quadratic_form_bounds P * int_matrix_to_real_matrix_quadratic_form_bounds P' * A + A * A * e' * A) * int_matrix_to_real_matrix_quadratic_form_bounds P)
    (Submodule.mem_comap (f := (reindexLinearEquiv ℝ ℝ ε.symm ε.symm).toLinearMap ∘ₗ LinearMap.mulRight ℝ (int_matrix_to_real_matrix_quadratic_form_bounds P) ∘ₗ
      LinearMap.mulLeft ℝ (int_matrix_to_real_matrix_quadratic_form_bounds P')).1 (Submodule.span_le.2 (by
        rintro _ ⟨u, m, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨u, m, rfl⟩, k u⟩) hs)) (by
      rintro _ ⟨u, m, rfl⟩
      refine ⟨fun i j => ?_, ?_, ?_⟩
      · rw [Int.natCast_floor_eq_floor (zero_le_two.trans t), Int.le_floor, Int.cast_abs]
        exact (hU u m).1 _ _
      · rintro _ ⟨u', m', rfl⟩
        rw [submatrix_mul_equiv, submatrix_mul_equiv]
        congr 1
        linear_combination (norm := noncomm_ring) P' * ((hU u m).2.1 u' m' + u * e * u' - u' * e * u) * P
      · have e2 := congrArg transpose e'
        rw [transpose_mul, transpose_one] at e2
        rw [k, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_eq_transpose_of_trivial, transpose_mul,
          transpose_mul]
        refine star_pair_index ?_
        linear_combination (norm := noncomm_ring) (int_matrix_to_real_matrix_quadratic_form_bounds P)ᵀ * ((hU u m).2.2 + (int_matrix_to_real_matrix_quadratic_form_bounds u)ᵀ * e2 * Q + Q * e' * int_matrix_to_real_matrix_quadratic_form_bounds u) * int_matrix_to_real_matrix_quadratic_form_bounds P)
  have matrix_left_inverse : ∀ i j, (complex_exponential_at_rational P' * I • real_cast_bound_at_level A * complex_exponential_at_rational P) i j = I * (int_matrix_to_real_matrix_quadratic_form_bounds P' * A * int_matrix_to_real_matrix_quadratic_form_bounds P).submatrix ε ε (ε.symm i) (ε.symm j) := fun i j => by
    rw [submatrix_apply, ε.apply_symm_apply, ε.apply_symm_apply, mul_smul_comm, smul_mul_assoc, ← matrix_quadratic_form_bounds.torus_fourier_theta_series.ofReal_conj_compatibility, ← matrix_quadratic_form_bounds.torus_fourier_theta_series.ofReal_conj_compatibility,
      ← map_mul, ← map_mul]
    rfl
  refine ⟨?_, d, d0, le_trans (by exact_mod_cast d1) ((up t (Nat.cast_nonneg _) T1 c).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega))), fun i j => ?_⟩
  · convert ((integer_matrix_subring_membership _ P).mul (show holomorphic_function monotone_sub.toSubring _ from fun i j => (matrix_left_inverse i j).symm ▸ imaginary_parts_zero_implies_star_commute (d2 _ _).2)).mul (integer_matrix_subring_membership _ P') using 1
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (complex_exponential_at_rational P), ← map_mul, e, map_one, one_mul, mul_one]
  · rw [Matrix.smul_apply, matrix_left_inverse, pow_one]
    exact conjecture_hypothesis_coercions.P.mono (d2 _ _).1 ((mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans ((pow_one _).ge.trans
      (up t (Nat.cast_nonneg _) T1 1))) c.cast_nonneg).trans ((poly_eval_comp _ _ t).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega))))
theorem main_existence_with_rank (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) (nu : ackermann_growth_bounds_3) (combine_tori : spectral_and_orbit_bound) (scalar_mul_preserves_valuation : bounded_rational_solution_existence_bounded_complex_field_properties) (sp : bounded_skew_adjoint_approximation) : universal_analytic_vector_field_property fun c q D _ l r τ B => ∃ m V R, bounded_representation_data l r m V R ∧
    ∀ (Z : ℕ) (T : ℝ), (B + Z + 2) ^ c ≤ T → (2 ≤ T ∧ m ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), multiplicative_submultiplicative D Z y → ∃ P δ, bounded_commutator_data D τ y T P δ ∧
      theta_function_properties_trace_identities_and_valuation_bounds T P.1 P⁻¹.1 (adjoin_matrix D.L (unit_conjugate y)) ∧ theta_function_properties_trace_identities_and_valuation_bounds T δ⁻¹.1 δ.1 (I • real_cast_bound_at_level (cast_to_complex (τ y))) := fun n g q => by
  obtain ⟨c, real_commutation_property⟩ := real_commutation_property gamma_existence_2 combine_tori n g q
  obtain ⟨c', tr⟩ := tor nu scalar_mul_preserves_valuation n
  obtain ⟨c₁, sp⟩ := main_existence_bounded_integral sp (n + (g + g))
  obtain ⟨_, -, nu⟩ := nu n
  refine ⟨c * ((n + (c' + 1) * n + (c' + 2)) * c₁ + 1), fun D l r τ B n1 s1 matrix_right_inverse h => ?_⟩
  obtain ⟨m, V, R, z, real_commutation_property⟩ := real_commutation_property D l r τ B n1 s1 matrix_right_inverse h
  refine ⟨m, V, R, z, fun Z T' l' => ?_⟩
  obtain ⟨⟨t, t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩, real_commutation_property⟩ := real_commutation_property Z
  rw [pow_mul] at l'
  generalize ((B : ℝ) + Z + 2) ^ c = T at *
  have l1 := (le_self_pow₀ (one_le_two.trans t) (Nat.add_one_ne_zero _)).trans l'
  have choice_q_H_pi_bound := (pow_mul _ _ _).ge.trans ((computable_pred_nat_le_computable_function_closure_5 t (Nat.le_succ _)).trans l')
  have t' := t.trans (le_self_pow₀ (one_le_two.trans t) (n := n + (c' + 1) * n + (c' + 2)) (by omega))
  have monomial_to_poly : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P P' : Matrix ι ι ℤ} {H}, theta_function_properties_trace_identities_and_valuation_bounds ((T ^ (n + (c' + 1) * n + (c' + 2))) ^ c₁) P P' H →
      theta_function_properties_trace_identities_and_valuation_bounds T' P P' H := fun ⟨a, d, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ => ⟨a, d, bound_iterated, k_leq_R_bound.trans choice_q_H_pi_bound, fun i j => conjecture_hypothesis_coercions.P.mono (card_le_two_pow_T i j) (by rwa [pow_one, pow_one])⟩
  refine ⟨⟨t.trans l1, t2.trans l1, opaque_implication_3.trans l1⟩, fun y hy s => ?_⟩
  obtain ⟨P, δ, real_commutation_property⟩ := real_commutation_property y hy s.1
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 sum_bounded_by_next_growth real_commutation_property.hP
  obtain ⟨U', u1, double_submodule_via_product⟩ := commutative_matrix_set_from_good_vectors h z hy u t t2 opaque_implication_3
  obtain ⟨delta_x_expansion_sum, -, delta_eq_difference, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 _ (reindexed_product_function h hy)
  have cs := (nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2
  refine ⟨P, δ, real_commutation_property.mono (by linarith) l1, ?_, monomial_to_poly (sp _ _ _ U' _ _ _ (by simp) t' (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv δ) delta_eq_difference
    (by rw [pow_three, delta_x_expansion_sum, mul_neg_one]) u1 fun A a => ⟨fun i j => ?_, (double_submodule_via_product A a).2.2.2, ?_⟩)⟩
  · rw [adjoin_matrix, ad_complex_lifts_real]
    refine monomial_to_poly (sp _ _ _ (ad D.L ℤ '' U) _ _ _ (by simp; omega) t' P.mul_inv (posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L hy.1)) (X_mem_domain_of_L hy.1).1
      (Submodule.mem_comap (f := ad_linear_map_simultaneous_diagonalization_lie D.L ℝ).1 (Submodule.span_le.2 ?_ u.1)) ?_)
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (ad_cast_compat a).symm⟩
    rintro _ ⟨a, m, rfl⟩
    obtain ⟨-, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := u.2 a m
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · rw [mul_assoc]
      refine (restrict_upper hy.1 (fun v w => (cs v w).2) t t1 (k := c' + 1) (fun i => (real_commutation_property.hP i).trans (le_self_pow₀ (one_le_two.trans t)
        (by omega))) (w := ad D.L ℤ a *ᵥ P.1ᵀ j) ?_ i).trans (computable_pred_nat_le_computable_function_closure_5 t (by nlinarith))
      rw [matrix_mul_cast_commutes, show (ad D.L ℤ a).map _ = _ from (ad_cast_compat a).symm]
      exact (cs _ _).1.trans (product_bound_by_power_diophantine_bounded_representation t a3 ((real_commutation_property.hP j).trans_eq (pow_one T).symm) (bounded_pairwise_distance hy.1 _))
    · rintro _ ⟨a', m', rfl⟩
      exact matrix_injective_from_charpoly (by rw [determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds, ← ad_cast_compat, ← ad_cast_compat, ← sub_eq_zero, ← ad_antisymmetry_lie_algebra_adjoint_properties, a_le_t_minus_invR_times_J_with_Q a' m', ad_zero_simultaneous_diagonalization_lie])
    · have := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) y (int_to_real_matrix_map a)
      rw [a2, ad_zero_simultaneous_diagonalization_lie] at this
      rw [← ad_cast_compat, almost_complex_lattice_automorphic.L.neg_j_times_tau, left_mult_conjugation]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (transpose_relation D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        ad_transpose_anti_commute (L := D.L) (int_to_real_matrix_map a) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have := real_commutation_property.hA _ (double_submodule_via_product A a).1 i j
    rw [← determinant_mul_lie_lattice_entry_bounds, ← determinant_mul_lie_lattice_entry_bounds, trace_JAJA_eq_integer (reindexed_product_function h hy) (double_submodule_via_product A a).1 (double_submodule_via_product A a).2.1] at this
    exact abs_bound_from_square t (this.trans ((mul_le_mul_of_nonneg_left (double_submodule_via_product A a).2.2.1 (by linarith)).trans ((pow_succ' _ _).ge.trans (computable_pred_nat_le_computable_function_closure_5 t (by omega)))))
  · have : _ = _ := (double_submodule_via_product A a).1
    rw [matrix_quadratic_form_bounds.neg_j_times_tau]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * cast_to_complex (τ y) - J (Fin g) ℝ * (double_submodule_via_product A a).2.1
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R.H
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R.H
open Matrix Complex almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex tau_matrix extract_row_from_torus toR omega_is_good int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J conjugate_tau period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma)
open matrix_quadratic_form_bounds.torus_fourier_theta_series (real_cast_bound_at_level)
open W (symplectic_structure over_morphism_component_properties integrality_conditions_main section_data irreducibility_and_nonzero denominators_bounded_by)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level)
open good_tuple_structure_polynomial_representation_and_determinant_solvers (special_theta_set)
open W (multiplicative_submultiplicative)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain.T (determinant_mul_lie_lattice_entry_bounds inverse_representative_determinant_product)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g B : ℕ} {q : ℚ} {l : sq_matrix D.n ℚ} {r : Fin D.n → matrix_over g ℚ} {τ : vec_2 D.n ℝ → triplet_structure g} {x y : vec_2 D.n ℝ} {B₀ : period_domain_seminorm_axiom_bundle D.L D.y₀}
  {T : ℝ} {σ : triplet_structure g}
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {P P' : Matrix ι ι ℤ} {H : Matrix ι ι ℂ}
theorem existence_of_commuting_projection (s : theta_function_properties_trace_identities_and_valuation_bounds T P P' H) (e : P * P' = 1) : ∃ d : ℕ, 0 < d ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
    matrix_entry_bound_diophantine_approximation_bounds_7 T' 4 ((2 * d ^ 2 : ℂ) • (complex_exponential_at_rational P' * p_minus H * complex_exponential_at_rational P)) ∧ matrix_entry_bound_diophantine_approximation_bounds_7 T' 4 ((2 * d ^ 2 : ℂ) • (complex_exponential_at_rational P' * p_plus H * complex_exponential_at_rational P)) := by
  obtain ⟨-, d, d0, d1, d2⟩ := s
  refine ⟨d, d0, fun T' k t c => ?_⟩
  replace d2 : matrix_entry_bound_diophantine_approximation_bounds_7 T' 1 _ := fun i j => conjecture_hypothesis_coercions.P.mono (d2 i j) (by rwa [pow_one, pow_one])
  have e' : complex_exponential_at_rational P * complex_exponential_at_rational P' = 1 := by rw [← map_mul, e, map_one]
  have a : ∀ n : ℤ, |(n : ℝ)| ≤ T' ^ 1 → matrix_entry_bound_diophantine_approximation_bounds_7 T' 4 (_ * _ + (n : ℂ) • _) := fun n h i j =>
    bound_add_diophantine_approximation_bounds_7 t (d2.mul t c d2 i j) (bound_monotone_exponent t (bound_mul_diophantine_approximation_bounds_7 t (hint n h) (d2 i j)))
  rw [← conjugation_equivariance_simultaneous_diagonalization_lie_3 e', ← conjugation_equivariance_simultaneous_diagonalization_lie_2 e']
  generalize complex_exponential_at_rational P' * H * complex_exponential_at_rational P = X at a
  constructor
  · convert a (-d) (by simpa using d1.trans k) using 1
    rw [p_minus]; push_cast; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)
  · convert a d (by simpa using d1.trans k) using 1
    rw [p_plus]; push_cast; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)
theorem lifted_char_poly_eval {F : Matrix ι d ℂ} {L : Matrix d ι ℂ} (h : (L * F).det ≠ 0) (p : p_minus H = F * ((L * F)⁻¹ * L)) (s : theta_function_properties_trace_identities_and_valuation_bounds T P P' H) (e : P * P' = 1) :
    ∃ U : Matrix d d ℂ, U.det ≠ 0 ∧ holomorphic_function monotone_sub.toSubring (F * U) ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
      matrix_entry_bound_diophantine_approximation_bounds_7 T' 4 (complex_exponential_at_rational P' * (F * U)) := by
  obtain ⟨d, d0, k⟩ := existence_of_commuting_projection s e
  obtain ⟨I, hI⟩ := growth_from_cols (L := L * complex_exponential_at_rational P) (F := complex_exponential_at_rational P' * F) (by rwa [Matrix.mul_assoc, inverse_left_action e])
  have a : F * ((2 * d ^ 2 : ℂ) • ((L * F)⁻¹ * (L * complex_exponential_at_rational P).submatrix id I)) = (2 * d ^ 2 : ℂ) • (p_minus H * complex_exponential_at_rational P).submatrix id I := by
    rw [Matrix.mul_smul, p, Matrix.mul_assoc, Matrix.mul_assoc]; rfl
  refine ⟨(2 * d ^ 2 : ℂ) • ((L * F)⁻¹ * (L * complex_exponential_at_rational P).submatrix id I), by simp [hI, h, d0.ne'], ?_, fun T' matrix_right_inverse matrix_left_inverse unit_shift_lemma i j => ?_⟩ <;> rw [a]
  · exact fun i j => mul_mem (mul_mem (ofNat_mem _ 2) (pow_mem (natCast_mem _ d) 2)) ((conjugate_preserves_subring_membership s.1).mul (integer_matrix_subring_membership _ P) _ _)
  rw [Matrix.mul_smul]
  exact (Matrix.mul_assoc (complex_exponential_at_rational P') (p_minus H) (complex_exponential_at_rational P) ▸ (k T' matrix_right_inverse matrix_left_inverse unit_shift_lemma).1 :) i (I j)
theorem matrix_entry_bound_diophantine_approximation_bounds_7.bounded_integrality_implies_subring {k : ℕ} {G : Matrix ι d ℂ} (h : matrix_entry_bound_diophantine_approximation_bounds_7 T k (complex_exponential_at_rational P' * G)) (e : P * P' = 1) : holomorphic_function bounded_integrality_implies_subring G :=
  inverse_left_action (M := G) e ▸ (integer_matrix_subring_membership _ P).mul fun i j => (h i j).1
theorem pair_height_add {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : matrix_entry_bound_diophantine_approximation_bounds_7 T 4 (complex_exponential_at_rational P' * G)) {M : Matrix (Fin e) ι ℂ} (m : matrix_entry_bound_diophantine_approximation_bounds_7 T 6 (M * complex_exponential_at_rational P)) : bounded_integral_element_conjecture_hypothesis_coercions (T ^ 10) (M * G).det := by
  rw [← inverse_left_action (M := G) p, ← Matrix.mul_assoc]
  exact (m.mul t c (h.up t)).det t c'
theorem hermitian_form_det_approximation {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {Q Q' : Matrix ι ι ℤ} (p' : Q * Q' = 1)
    {G G' : Matrix ι (Fin e) ℂ} (h : matrix_entry_bound_diophantine_approximation_bounds_7 T 4 (complex_exponential_at_rational P' * G)) (h' : matrix_entry_bound_diophantine_approximation_bounds_7 T 4 (complex_exponential_at_rational Q' * G')) (K : Matrix ι ι ℤ) :
    cyclic_vector_property_cartan_subalgebra_spectral (Real.exp (T ^ 19) - 1) (Gᴴ * complex_exponential_at_rational K * G').det := by
  have t0 := zero_le_two.trans t
  obtain ⟨L, l1, choice_q_H_pi_bound⟩ := conjecture_hypothesis_coercions.finite_set_bounded_integral_element_module (B' := T ^ 4) .univ (f := Sum.elim (fun x : ι × Fin e => star ((complex_exponential_at_rational P' * G) x.1 x.2))
    fun x : ι × Fin e => (complex_exponential_at_rational Q' * G') x.1 x.2) (fun x _ => x.rec (fun _ => bound_star_invariant (h _ _)) fun _ => h' _ _) (by positivity) (by positivity) (by
      simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul]
      linarith [mul_le_mul c c' e.cast_nonneg t0, p_ne_two_jet_integral_uniqueness t 2, computable_pred_nat_le_computable_function_closure_5 t (show 2 + 1 ≤ 4 by omega), conjecture_hypothesis_coercions.le_exp_sub_one (T ^ 4), sq T])
  refine ⟨L, l1.mono (sub_le_sub_right (Real.exp_le_exp.2 ((p_ne_two_jet_integral_uniqueness t 4).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega)))) 1), ?_⟩
  rw [← inverse_left_action (M := G) p, ← inverse_left_action (M := G') p', conjTranspose_mul]
  exact holomorphic_function.det (S := L.toSubring) (((holomorphic_function.mul (fun i j => choice_q_H_pi_bound (.inl (j, i)) (Finset.mem_univ _)) fun i j =>
    Set.mem_of_eq_of_mem (star_intCast (R := ℂ) (P j i)) (intCast_mem L.toSubring (P j i))).mul (integer_matrix_subring_membership _ K)).mul
      ((integer_matrix_subring_membership _ Q).mul fun i j => choice_q_H_pi_bound (.inr (i, j)) (Finset.mem_univ _)))
theorem hermitian_det_algebraic_integer {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : matrix_entry_bound_diophantine_approximation_bounds_7 T 4 (complex_exponential_at_rational P' * G)) {K : Matrix ι ι ℤ} (k : ∀ i j, |((Pᵀ * (K * P)) i j : ℝ)| ≤ T ^ 1) : bounded_integral_element_conjecture_hypothesis_coercions (T ^ 19) (Gᴴ * complex_exponential_at_rational K * G).det :=
  bound_monotone_exponent t (pair_height_add t c c' p h (by
    convert h.matrix_entry_bound_conjTranspose.mul t c (matrix_entry_bound_diophantine_approximation_bounds_7.up t (M := complex_exponential_at_rational (Pᵀ * (K * P))) fun i j => hint _ (k i j)) using 1
    rw [map_mul, map_mul, ← Matrix.mul_assoc, matrix_quadratic_form_bounds.torus_fourier_theta_series.int_to_complex_matrix_transpose, ← embedding_preserves_conjugate_transpose, ← conjTranspose_mul, inverse_left_action p, Matrix.mul_assoc]))
end
theorem lattice_eigenvalue_bound (h : transfer_structure_embedding_tower_proportionality D l r τ B q) {m V R} (z : bounded_representation_data l r m V R) (hx : x ∈ symplectic_structure D (over_morphism_component_properties l)) {P δ} (k : bounded_commutator_data D τ x T P δ)
    (s : theta_function_properties_trace_identities_and_valuation_bounds T P.1 P⁻¹.1 (adjoin_matrix D.L (unit_conjugate x))) (t : 2 ≤ T) (t1 : D.n ≤ T) (t2 : m ≤ T) (sum_bounded_by_next_growth : B + q ≤ T) : ∃ Ξ : sq_matrix D.n ℂ,
      (∀ ξ, (cluster_set_def l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ) ↔ ∃ a, Ξ *ᵥ a = ξ) ∧ (∀ a : vec_2 D.n ℕ, holomorphic_function bounded_integrality_implies_subring (D.e2 (Ξ *ᵥ fun i => a i))) ∧
      ∀ i, matrix_entry_bound_diophantine_approximation_bounds_7 T 8 (complex_exponential_at_rational δ.1 * int_to_real_add_hom r (Ξᵀ i) * complex_exponential_at_rational δ⁻¹.1) := by
  obtain ⟨d, d0, a⟩ := existence_of_commuting_projection s P.mul_inv
  replace a := (a T le_rfl t (by simpa using t1)).2
  have e : complex_exponential_at_rational V * (complex_exponential_at_rational P.1 * ((2 * d ^ 2 : ℂ) • (complex_exponential_at_rational P⁻¹.1 * p_plus (adjoin_matrix D.L (unit_conjugate x)) * complex_exponential_at_rational P.1))) =
      (2 * d ^ 2 * m : ℂ) • ((1 + cluster_set_def l) * D.pm x * complex_exponential_at_rational P.1) := by
    rw [mul_smul_comm, mul_assoc, inverse_left_action P.mul_inv, ← pm_via_exponential, ← matrix_quadratic_form_bounds.torus_fourier_theta_series.ofReal_conj_compatibility V, show matrix_quadratic_form_bounds.torus_fourier_theta_series.over_morphism_component_properties V = _ from z.hV, Nat.cast_smul_eq_nsmul,
      map_nsmul, map_add, map_one, ← Nat.cast_smul_eq_nsmul ℂ, smul_mul_smul_comm, mul_comm (m : ℂ), mul_assoc (1 + cluster_set_def l)]
    rfl
  generalize (2 * d ^ 2 : ℂ) • (complex_exponential_at_rational P⁻¹.1 * p_plus (adjoin_matrix D.L (unit_conjugate x)) * complex_exponential_at_rational P.1) = Y at a e
  have c := (is_fixed_by_l h).pm (m := D.mem) (m' := D.mem) x
  have choice_q_H_pi_bound := (is_fixed_by_l h).e_map_i_idempotent
  have inv_gamma_mul_eq_one := pm_idempotent (X_mem_domain_of_L hx.1)
  rw [hx.2, A.Is.conjugation_map_apply] at c
  refine ⟨(2 * m : ℂ) • (complex_exponential_at_rational V * (complex_exponential_at_rational P.1 * Y)), fun ξ => ⟨fun ⟨f1, f2⟩ => ⟨(2 * m * (2 * d ^ 2 * m) * 2 : ℂ)⁻¹ • complex_exponential_at_rational P⁻¹.1 *ᵥ ξ, ?_⟩, ?_⟩,
    fun a' => ?_, fun i => ?_⟩
  · rw [e, smul_smul, smul_mulVec, mulVec_smul, mulVec_mulVec, mul_assoc _ (complex_exponential_at_rational P.1), ← map_mul, P.mul_inv, map_one, mul_one,
      ← mulVec_mulVec, f2, add_mulVec, one_mulVec, f1, ← two_smul ℂ, smul_comm, smul_smul _ (2 : ℂ), inv_smul_smul₀]
    simp [d0.ne', z.m0.ne']
  · rintro ⟨a, rfl⟩
    rw [e, smul_smul, mulVec_mulVec, mulVec_mulVec, mul_smul_comm, mul_smul_comm]
    constructor <;> congr 2
    · linear_combination (norm := noncomm_ring) choice_q_H_pi_bound * D.pm x * complex_exponential_at_rational P.1
    · linear_combination (norm := noncomm_ring) (inv_gamma_mul_eq_one + c * cluster_set_def l * D.pm x + cluster_set_def l * D.pm x * choice_q_H_pi_bound * D.pm x + cluster_set_def l * inv_gamma_mul_eq_one) * complex_exponential_at_rational P.1
  · have one_le_y_x : holomorphic_function bounded_integrality_implies_subring (ad D.L ℂ (((m : ℂ) • (complex_exponential_at_rational V * (complex_exponential_at_rational P.1 * Y))) *ᵥ fun i => a' i)) := fun i j => by
      rw [ad, Matrix.sum_apply]
      refine sum_mem fun k _ => mul_mem ?_ (intCast_mem _ _)
      rw [mulVec, dotProduct]
      exact sum_mem fun s _ => mul_mem (mul_mem (natCast_mem _ m) ((integer_matrix_subring_membership bounded_integrality_implies_subring V).mul ((integer_matrix_subring_membership _ P.1).mul
        fun i j => (a i j).1) k s)) (natCast_mem _ _)
    rw [mul_smul, smul_mulVec, data_bundle_almost_complex_lattice_automorphic.e2, ad_smul_linear_bilinear_symplectic_bounds]
    generalize ad D.L ℂ _ = X at one_le_y_x
    rw [show 1 + (2 : ℂ) • X + (2 : ℂ)⁻¹ • ((2 : ℂ) • X) ^ 2 = complex_exponential_at_rational 1 + (X + X) + (X * X + X * X) by rw [map_one]; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)]
    exact fun i j => add_mem (add_mem (integer_matrix_subring_membership _ 1 i j) (add_mem (one_le_y_x i j) (one_le_y_x i j))) (add_mem (one_le_y_x.mul one_le_y_x i j) (one_le_y_x.mul one_le_y_x i j))
  · have y2 : complex_exponential_at_rational δ.1 * int_to_real_add_hom r (((2 * m : ℂ) • (complex_exponential_at_rational V * (complex_exponential_at_rational P.1 * Y)))ᵀ i) * complex_exponential_at_rational δ⁻¹.1 =
        ∑ j, (2 * Y j i) • complex_exponential_at_rational (δ.1 * matrix_int_to_zmod R (V *ᵥ P.1ᵀ j) * δ⁻¹.1) := by
      rw [show ((2 * m : ℂ) • (complex_exponential_at_rational V * (complex_exponential_at_rational P.1 * Y)))ᵀ i = ∑ j, (2 * Y j i) • unit_conjugate ((m : ℝ) • int_to_real_matrix_map (V *ᵥ P.1ᵀ j)) from funext fun s => by
        rw [← mul_assoc, ← map_mul, transpose_apply, Matrix.smul_apply, mul_apply, Finset.smul_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by
          rw [matrix_quadratic_form_bounds.torus_fourier_theta_series.int_matrix_to_complex_entry, show (V * P.1) s j = (V *ᵥ P.1ᵀ j) s from rfl]
          simp only [unit_conjugate, int_to_real_matrix_map, int_to_rat_coe, cast_vec_int_to_rat, Pi.smul_apply, smul_eq_mul]
          push_cast
          ring,
        map_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, ← real_to_complex_commutes_with_combination, map_smul, ← z.hR, map_mul, map_mul, mul_smul_comm, smul_mul_assoc, ← matrix_quadratic_form_bounds.torus_fourier_theta_series.ofReal_conj_compatibility (matrix_int_to_zmod _ _)]; rfl
    intro u v
    rw [y2, Matrix.sum_apply]
    refine bound_monotone_exponent t (bound_sum_fintype t (by simpa using t1) fun j =>
      bound_mul_diophantine_approximation_bounds_7 t (bound_mul_diophantine_approximation_bounds_7 t (bound_monotone_exponent t (hint (k := 1) 2 (by simpa using t))) (a j i)) (hint _ (abs_bound_from_square t ?_)))
    obtain ⟨f1, f2⟩ := z.span_implies h hx (P.1ᵀ j)
    obtain ⟨l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := z.trace_JAJA h hx f1
    have := k.hA _ l_fixes_vector_c u v
    have n0 := bounded_pairwise_distance hx.1 (int_to_real_matrix_map (P.1ᵀ j))
    have n1 := bounded_pairwise_distance hx.1 (int_to_real_matrix_map (V *ᵥ P.1ᵀ j))
    rw [← determinant_mul_lie_lattice_entry_bounds, ← determinant_mul_lie_lattice_entry_bounds] at this
    refine this.trans (le_trans ?_ (computable_pred_nat_le_computable_function_closure_5 t (k := 9) (by omega)))
    calc _ ≤ T * (T * (T ^ 2 * (T ^ 2 * (T ^ 2 * T)))) := by
          gcongr
          refine bracket_mul_vec_commute_phi.trans ?_
          gcongr
          refine f2.trans ?_
          gcongr
          exacts [by nlinarith, k.hP j]
      _ = _ := by ring
theorem domain_regular_implies_nonvanishing_scalar (k : domain_regular_axiom) (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) : ackermann_growth_bounds_3 → spectral_and_orbit_bound → bounded_rational_solution_existence_bounded_complex_field_properties → h_evaluation_property → fixed_point_approximation_matrix_determinant_diophantine_approximation → bounded_skew_adjoint_approximation → bounded_theta_coordinate_condition → nonvanishing_scalar_existence := fun nu combine_tori scalar_mul_preserves_valuation coefficient_true_branch trace_norm_lt_one_implies_x_small sp _ p b n g q => by
  obtain ⟨c₁, sc⟩ := main_existence_with_rank gamma_existence_2 nu combine_tori scalar_mul_preserves_valuation sp n g q
  obtain ⟨c₂, st⟩ := bounded_search_existence coefficient_true_branch trace_norm_lt_one_implies_x_small n g q
  obtain ⟨_, -, nu⟩ := nu n
  obtain ⟨c, e1, e2, g_inverse_lipschitz⟩ : ∃ c, (c₂ + 1 + 1) * c₁ ≤ c ∧ c₁ ≤ c ∧ n + (g + g) + p + b + (g + g) ^ g + 23 ≤ c :=
    ⟨_, Nat.le_add_right _ (c₁ + (n + (g + g) + p + b + (g + g) ^ g + 23)), by omega, by omega⟩
  refine ⟨c, fun D l r τ B n1 s1 matrix_right_inverse h 𝒥 B₀ hB ⟨⟨a, _⟩, ⟨C, C0, e⟩, _⟩ => ?_⟩
  obtain e | ⟨x, hx⟩ := (symplectic_structure D (over_morphism_component_properties l)).eq_empty_or_nonempty
  · exact ⟨1, one_ne_zero, fun T y f s => (e.le ⟨s.1.1, f⟩).elim⟩
  obtain ⟨C, P⟩ := bounded_ratio_witness h hB k a C0 e
  obtain ⟨x, hx, Z, bounded_height_and_index, sum_x_coords⟩ := st D l r τ B n1 s1 matrix_right_inverse h x hx
  obtain ⟨m, V, R, z, sc⟩ := sc D l r τ B n1 s1 matrix_right_inverse h
  have g2 := fun y hy => dual_map_difference (conjugate_tau (τ y)) (τ y) ▸ det_tau_minus_conjugate_nonzero (reindexed_product_function h hy)
  obtain ⟨P', δ', k', s1', s2'⟩ := (sc Z _ le_rfl).2 x hx sum_x_coords
  obtain ⟨U', h_in_span_2, cone_u_mem, h_snd_unpair⟩ := lifted_char_poly_eval (pseudo_inverse_decomposition hB hx.1).1 ((via_exponential D x).symm.trans (pseudo_inverse_decomposition hB hx.1).2) s1' P'.mul_inv
  obtain ⟨W', period_matrix_prop, h_col0_eq_one, w_le_basic_open⟩ := lifted_char_poly_eval (g2 x hx) (scaled_vector_norm_identity (reindexed_product_function h hx)) s2' (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv δ')
  have c0 : ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), ∀ {u w : ℂ}, u ≠ 0 → w ≠ 0 → 𝒥 y * w ^ b / u ^ p ≠ 0 := fun y hy u w u0 w_is_grade_zero => by
    simp [(P.2 y hy).1, u0, w_is_grade_zero]
  refine ⟨(𝒥 x * W'.det ^ b / U'.det ^ p)⁻¹, inv_ne_zero (c0 x hx h_in_span_2 period_matrix_prop), fun T₀ y f s T₁ l1 => ?_⟩
  have hy : y ∈ symplectic_structure D (over_morphism_component_properties l) := ⟨s.1.1, f⟩
  have choice_q_H_pi_bound : ((B : ℝ) + Z + 2) ^ c₁ ≤ T₁ := by
    have := Nat.le_self_pow (Nat.add_one_ne_zero c₂) (B + 2)
    have := Nat.pow_le_pow_left (show B + Z + 2 ≤ (B + 2) ^ (c₂ + 1 + 1) by
      have := bounded_height_and_index.trans (Nat.pow_le_pow_right (by omega) (c₂.le_add_right 1)); rw [pow_succ, mul_add]; omega) c₁
    exact_mod_cast this.trans ((pow_mul _ _ _).ge.trans ((Nat.pow_le_pow_left (by omega) _).trans
      ((Nat.pow_le_pow_right (by omega) e1).trans l1)))
  have m_divisible_by_three : ∀ k : ℕ, k ≤ c → (k : ℝ) ≤ T₁ := fun k l => Nat.cast_le.2 (l.trans (Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left (by omega) c).trans l1)))
  obtain ⟨⟨t, t2, sum_bounded_by_next_growth⟩, sc⟩ := sc T₀ T₁ (by exact_mod_cast (Nat.pow_le_pow_right (by omega) e2).trans l1)
  obtain ⟨P₁, δ, k₁, s1, s2⟩ := sc y hy s
  obtain ⟨U, u0, u1, double_submodule_via_product⟩ := lifted_char_poly_eval (pseudo_inverse_decomposition hB hy.1).1 ((via_exponential D y).symm.trans (pseudo_inverse_decomposition hB hy.1).2) s1 P₁.mul_inv
  obtain ⟨W, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity⟩ := lifted_char_poly_eval (g2 y hy) (scaled_vector_norm_identity (reindexed_product_function h hy)) s2 (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv δ)
  have d1 := m_divisible_by_three (Fintype.card (Fin D.n)) (by simp; omega)
  have d2 := m_divisible_by_three (Fintype.card (fin_g_coproduct g)) (by simp; omega)
  have d3 := m_divisible_by_three (good_dim D.L D.y₀) ((Nat.div_le_self _ _).trans ((rank_le_width _).trans (by omega)))
  have D4_vec_mul_injective := m_divisible_by_three g (by omega)
  replace double_submodule_via_product := double_submodule_via_product _ le_rfl t d1
  replace h_snd_unpair := h_snd_unpair _ choice_q_H_pi_bound t d1
  replace w_of_WEx_identity := w_of_WEx_identity _ le_rfl t d2
  replace w_le_basic_open := w_le_basic_open _ choice_q_H_pi_bound t d2
  replace k' := k'.mono (by positivity) choice_q_H_pi_bound
  obtain ⟨Ξ, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := lattice_eigenvalue_bound h z hx k' ⟨s1'.1, s1'.2.imp fun d ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ => ⟨bound_iterated, k_leq_R_bound.trans choice_q_H_pi_bound, fun i j =>
    conjecture_hypothesis_coercions.P.mono (card_le_two_pow_T i j) (by rwa [pow_one, pow_one])⟩⟩ t (m_divisible_by_three _ (by omega)) t2 sum_bounded_by_next_growth
  have growth_subalgebra : ∀ x ∈ symplectic_structure D (over_morphism_component_properties l), ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), ∀ ξ, cluster_set_def l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ → ∀ (U : sq_matrix (good_dim D.L D.y₀) ℂ) (W : triplet_structure g)
      (U' : sq_matrix (good_dim D.L D.y₀) ℂ) (W' : triplet_structure g), U.det ≠ 0 → U'.det ≠ 0 → 𝒥 x * W'.det ^ b / U'.det ^ p * star (𝒥 y * W.det ^ b / U.det ^ p) *
        ((special_theta_set D B₀ y * U)ᴴ * complex_exponential_at_rational (transpose_relation D.L ℤ) * (D.e2 ξ * (special_theta_set D B₀ x * U'))).det ^ p =
      C * ((extract_row_from_torus (τ y) * W)ᴴ * complex_exponential_at_rational (J (Fin g) ℤ) * ((1 + int_to_real_add_hom r ξ) * (extract_row_from_torus (τ x) * W'))).det ^ b := fun x hx y hy ξ f U W U' W' u u' => by
    have := star_ne_zero.2 u
    rw [det_conjugation_identity_diophantine_bounded_representation, det_conjugation_identity_diophantine_bounded_representation, j_invariant_under_embedding, lattice_extension_to_complex, (symm_tau_J_relations (reindexed_product_function h hy).1).1, star_div₀, star_mul', star_pow, star_pow, mul_pow, mul_pow]
    field_simp
    linear_combination W'.det ^ b * star W.det ^ b * P.ext h hB hx hy f.1 f.2
  have e0 : D.e2 0 = 1 := by simp [data_bundle_almost_complex_lattice_automorphic.e2, ad_zero_simultaneous_diagonalization_lie]
  have p0 := fun y hy => growth_subalgebra y hy y hy 0 ⟨mulVec_zero _, mulVec_zero _⟩
  simp only [e0, map_zero, add_zero, Matrix.one_mul] at p0
  have degree_bound_preservation_vanishing_ideal_approximation_3 : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {G G' : Matrix ι d ℂ} (K : Matrix ι ι ℤ), holomorphic_function monotone_sub.toSubring G →
    holomorphic_function monotone_sub.toSubring G' → (Gᴴ * complex_exponential_at_rational K * G').det ∈ monotone_sub := fun K a b => holomorphic_function.det ((holomorphic_function.mul (fun i j => star_commute_subfield_closed_under_star (a j i)) (integer_matrix_subring_membership _ K)).mul b)
  have fin_castAdd_ne_natAdd : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {F F' : Matrix ι d ℂ} {K : Matrix ι ι ℂ} {U U' : Matrix d d ℂ},
      (Fᴴ * K * F').det ≠ 0 → U.det ≠ 0 → U'.det ≠ 0 → ((F * U)ᴴ * K * (F' * U')).det ≠ 0 := fun {_ _ _ _ _ _ F F' K U U'} a b c => by
    have := det_conjugation_identity_diophantine_bounded_representation F F' K 1 U U'
    rw [Matrix.one_mul, Matrix.one_mul] at this
    exact this ▸ mul_ne_zero (mul_ne_zero (star_ne_zero.2 b) a) c
  have trace_norm_lt_one_implies_x_small : ∀ x ∈ symplectic_structure D (over_morphism_component_properties l), ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), ((extract_row_from_torus (τ y))ᴴ * complex_exponential_at_rational (J (Fin g) ℤ) * extract_row_from_torus (τ x)).det ≠ 0 := fun x hx y hy => by
    rw [j_invariant_under_embedding, (symm_tau_J_relations (reindexed_product_function h hy).1).1, dual_map_difference]; exact tau_difference_nonsingular h hx hy
  have bound_composed : ∀ y ∈ D.X, ∀ u v, evaluation_norm_bound D y (int_to_real_matrix_map u) ≤ T₁ → evaluation_norm_bound D y (int_to_real_matrix_map v) ≤ T₁ → |((u ⬝ᵥ transpose_relation D.L ℤ *ᵥ v : ℤ) : ℝ)| ≤ T₁ ^ 1 := fun y hy u v a b =>
    abs_bound_from_square t ((dot_product_cast_compat u v ▸ ((nu D n1 y hy y hy).2.2.2.2.2.2.2 _ _).2 :).trans (product_bound_by_power_diophantine_bounded_representation t (a.trans_eq (pow_one _).symm)
      (b.trans_eq (pow_one _).symm) (bounded_pairwise_distance hy _)))
  have symplectic_block_from_XZ : ∀ δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g, ∀ i j, |((δ.1ᵀ * (J (Fin g) ℤ * δ.1)) i j : ℝ)| ≤ T₁ ^ 1 := fun δ i j => by
    rw [← mul_assoc, SymplecticGroup.mem_iff'.1 δ.2, pow_one]
    refine le_trans ?_ (one_le_two.trans t)
    rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply] <;> split_ifs <;> simp
  have idempotent_commutes_with_a : ∀ a, complex_exponential_at_rational δ'.1 * (extract_row_from_torus (τ x) * W') + ∑ k, a k • (complex_exponential_at_rational δ'.1 * int_to_real_add_hom r (Ξᵀ k) * complex_exponential_at_rational δ'⁻¹.1 * (complex_exponential_at_rational δ'.1 * (extract_row_from_torus (τ x) * W'))) =
      complex_exponential_at_rational δ'.1 * ((1 + int_to_real_add_hom r (Ξ *ᵥ a)) * (extract_row_from_torus (τ x) * W')) := fun a => by
    rw [show Ξ *ᵥ a = ∑ k, a k • Ξᵀ k from funext fun i => by simp [mulVec, dotProduct, mul_comm], map_sum, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_add, Matrix.sum_mul, Matrix.mul_sum]
    simp only [Matrix.mul_assoc, inverse_left_action (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv δ'), map_smul, Matrix.smul_mul, Matrix.mul_smul]
  obtain ⟨d, d0, complex_sum_bounded_by, derivation_six_is_zero⟩ := denominator_clearing_span_integral t (m_divisible_by_three _ (by simp; omega)) (k := 15) (x := maximal_minor_det (complex_exponential_at_rational δ'.1 * (extract_row_from_torus (τ y) * W)))
    (v := fun a : Fin D.n → Fin (Fintype.card (Fin g) + 1) => maximal_minor_det (complex_exponential_at_rational δ'.1 * ((1 + int_to_real_add_hom r (Ξ *ᵥ fun i => (a i : ℕ))) * (extract_row_from_torus (τ x) * W'))))
    (fun a I => matrix_entry_bound_diophantine_approximation_bounds_7.det t D4_vec_mul_injective fun i j => by
      rw [← idempotent_commutes_with_a, submatrix_apply, Matrix.add_apply, Matrix.sum_apply]
      exact bound_add_diophantine_approximation_bounds_7 t (bound_monotone_exponent t (w_le_basic_open _ _)) (bound_sum_fintype t d1 fun k => bound_mul_diophantine_approximation_bounds_7 t (bound_monotone_exponent t (hint (k := 1) (a k : ℕ) (by
        simpa using m_divisible_by_three (a k) (by have := (a k).2; simp at this; omega)))) ((n0_times_c0_cubed_bound k).mul t d2 (w_le_basic_open.up t) _ _))) (by
      obtain ⟨a, ha⟩ := (x1 _).1 (co_y_x_fixed_by_l_and_pm h hy hx)
      obtain ⟨Y, one_le_y_x, y2⟩ := co_exp_ad_eq_xi h hy hx
      have y0_in_domain_X : (Y * W').det ≠ 0 := det_mul Y W' ▸ mul_ne_zero (right_ne_zero_of_mul (by rw [← det_mul, y2]; exact det_tau_minus_conjugate_nonzero (reindexed_product_function h hx))) period_matrix_prop
      rw [← mul_nonsing_inv_cancel_left _ W y0_in_domain_X.isUnit, ← Matrix.mul_assoc (extract_row_from_torus _), ← Matrix.mul_assoc (extract_row_from_torus _), ← one_le_y_x, ← ha,
        Matrix.mul_assoc (1 + _), ← Matrix.mul_assoc (complex_exponential_at_rational _), maximal_minor_right_multiply]
      simp only [← idempotent_commutes_with_a]
      exact Submodule.smul_mem _ _ (scaled_product_sum _ _ _))
    fun I => holomorphic_function.det (S := bounded_integrality_implies_subring) fun i j => (integer_matrix_subring_membership _ _).mul (w_of_WEx_identity.bounded_integrality_implies_subring (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv δ)) _ _
  obtain ⟨E, mu_prime_at_base, A_succ2_E1, E2⟩ := growth_factor_growth_sequence_moments t (m_divisible_by_three p (by omega)) (m_divisible_by_three b (by omega)) (0 : Fin D.n → Fin (Fintype.card (Fin g) + 1))
    (c0 y hy u0 w_is_grade_zero) (c0 x hx h_in_span_2 period_matrix_prop)
    ⟨hermitian_det_algebraic_integer t d1 d3 P₁.mul_inv double_submodule_via_product fun i j => bound_composed y hy.1 _ _ (k₁.hP i) (k₁.hP j), fin_castAdd_ne_natAdd (pseudo_inverse_decomposition hB hy.1).1 u0 u0, degree_bound_preservation_vanishing_ideal_approximation_3 _ u1 u1⟩
    ⟨hermitian_det_algebraic_integer t d2 D4_vec_mul_injective (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv δ) w_of_WEx_identity (symplectic_block_from_XZ _), degree_bound_preservation_vanishing_ideal_approximation_3 _ w_of_EE_identity w_of_EE_identity⟩
    (hermitian_det_algebraic_integer t d1 d3 P'.mul_inv h_snd_unpair fun i j => bound_composed x hx.1 _ _ (k'.hP i) (k'.hP j))
    ⟨hermitian_det_algebraic_integer t d2 D4_vec_mul_injective (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv δ') w_le_basic_open (symplectic_block_from_XZ _), fin_castAdd_ne_natAdd (trace_norm_lt_one_implies_x_small x hx x hx) period_matrix_prop period_matrix_prop⟩ ⟨complex_sum_bounded_by, d0⟩ (p0 y hy U W U W u0 u0) (p0 x hx U' W' U' W' h_in_span_2 h_in_span_2)
    (fun a => ⟨growth_subalgebra x hx y hy (Ξ *ᵥ fun i => (a i : ℕ)) ((x1 _).2 ⟨_, rfl⟩) U W U' W' u0 h_in_span_2, holomorphic_function.det (S := bounded_integrality_implies_subring) ((holomorphic_function.mul (fun i j =>
      IsIntegral.map (starRingEnd ℂ).toIntAlgHom (double_submodule_via_product.bounded_integrality_implies_subring P₁.mul_inv j i)) (integer_matrix_subring_membership _ _)).mul ((c0_prime_bound _).mul (h_snd_unpair.bounded_integrality_implies_subring P'.mul_inv)))⟩) (by
      simp only [Pi.zero_apply, Fin.val_zero, Nat.cast_zero, ← Pi.zero_def, mulVec_zero, e0, map_zero, add_zero, Matrix.one_mul]
      exact ⟨degree_bound_preservation_vanishing_ideal_approximation_3 _ u1 cone_u_mem, degree_bound_preservation_vanishing_ideal_approximation_3 _ w_of_EE_identity h_col0_eq_one, fin_castAdd_ne_natAdd (trace_norm_lt_one_implies_x_small x hx y hy) w_is_grade_zero period_matrix_prop, hermitian_form_det_approximation t d1 d3 P₁.mul_inv P'.mul_inv double_submodule_via_product h_snd_unpair _,
        hermitian_form_det_approximation t d2 D4_vec_mul_injective (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv δ) (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv δ') w_of_WEx_identity w_le_basic_open _⟩) fun s hs => by
      have := derivation_six_is_zero (s • fun I => ∏ j, ((extract_row_from_torus (τ y) * W)ᴴ * complex_exponential_at_rational (J (Fin g) ℤ) * complex_exponential_at_rational δ'⁻¹.1) j (I j))
      simp only [smul_dotProduct, ← cauchy_binet_formula_diophantine_bounded_representation, Matrix.mul_assoc _ (complex_exponential_at_rational δ'⁻¹.1), inverse_left_action (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv δ'), smul_eq_mul] at this
      exact mul_left_comm d s _ ▸ this hs
  obtain ⟨I, hI⟩ := nonvanishing_submatrix (τ y) δ
  have fin : (T₁ : ℝ) ^ 23 ≤ (T₁ + 2) ^ c := (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (computable_pred_nat_le_computable_function_closure_5 (by linarith) (by omega))
  refine ⟨Function.ne_iff.2 ⟨.inr ⟨_, fun j => (tor_extended_result (reindexed_product_function h hy) δ k₁.left_kernel_of_one_minus_eps (I j)).1⟩, pow_ne_zero b hI⟩, E * W.det ^ b,
    mul_ne_zero mu_prime_at_base (pow_ne_zero _ w_is_grade_zero), ?_⟩
  rintro (S | S) <;> refine conjecture_hypothesis_coercions.P.mono ?_ fin
  · convert bound_mul_diophantine_approximation_bounds_7 t E2 (bound_monotone_exponent t (house_pow_le_pow_house t (m_divisible_by_three p (by omega)) (pair_height_add t d1 d3 P₁.mul_inv double_submodule_via_product (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * transpose_relation D.L ℂ)
      fun i j => bound_monotone_exponent t (k := 1) ?_))) using 1
    · rw [Sum.elim_inl, conditional_select, ← Matrix.mul_assoc, det_mul _ U, mul_pow]
      field_simp
    · convert hint _ (bound_composed y hy.1 _ _ (S.2 i) (k₁.hP j)) using 1
      rw [Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, transpose_relation, matrix_quadratic_form_bounds.torus_fourier_theta_series.int_matrix_to_complex_entry]
  · convert bound_mul_diophantine_approximation_bounds_7 t A_succ2_E1 (bound_monotone_exponent t (house_pow_le_pow_house t (m_divisible_by_three b (by omega)) (pair_height_add t d2 D4_vec_mul_injective (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.approx_mul_inv δ) w_of_WEx_identity
      (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * (J (Fin g) ℂ)ᵀ) fun i j => bound_monotone_exponent t (k := 1) ?_))) using 1
    · rw [Sum.elim_inr, embed_to_r_vector, ← Matrix.mul_assoc, det_mul _ W, ← (symm_tau_J_relations (reindexed_product_function h hy).1).2, ← det_transpose (_ * _ * _), transpose_mul,
        transpose_mul, transpose_transpose, Matrix.mul_assoc]
      ring
    · convert hint (-(S.1ᵀ i ⬝ᵥ J (Fin g) ℤ *ᵥ δ⁻¹.1ᵀ j)) (by
        convert (tor_extended_result (reindexed_product_function h hy) δ k₁.left_kernel_of_one_minus_eps j).2 _ (S.2 i) using 1
        · generalize S.1 = S
          rw [Int.cast_neg, abs_neg, ← Matrix.map_J _ (Int.castRingHom ℝ)]
          simp [dotProduct, mulVec, int_matrix_to_real_matrix_quadratic_form_bounds, -Fintype.sum_sum_type, -Matrix.map_J]
        · exact pow_one _) using 1
      rw [J_transpose, ← j_invariant_under_embedding, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, matrix_quadratic_form_bounds.torus_fourier_theta_series.int_matrix_to_complex_entry, -Fintype.sum_sum_type]
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R.H
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R.H
open Matrix Complex almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex tau_matrix extract_row_from_torus toR omega_is_good int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J conjugate_tau period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma)
open matrix_quadratic_form_bounds.torus_fourier_theta_series (real_cast_bound_at_level)
open W (symplectic_structure over_morphism_component_properties integrality_conditions_main section_data irreducibility_and_nonzero denominators_bounded_by)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level)
open good_tuple_structure_polynomial_representation_and_determinant_solvers (special_theta_set)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain.T (determinant_mul_lie_lattice_entry_bounds up toR_jacobian_eq)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T (clear numerator_map_smul integral_map_commutes_with_reduction)
variable {g : ℕ} {σ σ' : triplet_structure g}
theorem secondary_implication_chain_diophantine_approximation_bounds_7_2 : spectral_and_orbit_bound → bounded_theta_coordinate_condition → submodule_membership_bound_matrix_determinant_diophantine_approximation → def_conjecture_hypothesis_coercions_4 → galois_conjugate_height_transfer := fun combine_tori matrix_map_subtype complex_analytic_bound is g => by
  obtain ⟨M₀, m0, complex_analytic_bound⟩ := complex_analytic_bound g
  obtain ⟨M₁, m1, is⟩ := is g
  refine ⟨M₀ * M₁, by positivity, fun M hM hd n q p b c₁ => ?_⟩
  obtain ⟨c₂, complex_analytic_bound⟩ := complex_analytic_bound M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₃, is⟩ := is M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨c₄, matrix_map_subtype⟩ := matrix_map_subtype n g q
  obtain ⟨h_witness_32, combine_tori⟩ := combine_tori n
  obtain ⟨K, e1, e2, g_inverse_lipschitz⟩ : ∃ K, c₁ ≤ K ∧ 3 + 2 * c₄ ≤ K ∧ 2 * h_witness_32 ≤ K := ⟨c₁ + (3 + 2 * c₄) + 2 * h_witness_32, by omega, by omega, by omega⟩
  obtain ⟨L, f1, f2, l_fixes_vector_c⟩ : ∃ L, (K + 2) * c₁ ≤ L ∧ ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ ≤ L ∧ g + b + 1 ≤ L :=
    ⟨(K + 2) * c₁ + ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ + (g + b + 1), by omega, by omega, by omega⟩
  refine ⟨L * 5, fun D l l' r r' τ τ' B B₀ 𝒥 h_j_2 γ φ y n1 s1 matrix_right_inverse hB h h' a f f' s i ring_int_embedding wronskian_ne_zero monomial_eval_polynomial_representation_degree => ?_⟩
  have hy : y ∈ symplectic_structure D (over_morphism_component_properties l) := ⟨s.1.1, f⟩
  have hy' : multiplicative_action_instance γ y ∈ symplectic_structure D (over_morphism_component_properties l') := ⟨(action_preserves_height_bound a s.1).1, f'⟩
  obtain ⟨⟨δ, hδ⟩, U⟩ := ((matrix_map_subtype D l r τ B n1 s1 matrix_right_inverse h).2.2 y hy).2 B s.1
  obtain ⟨U, u1, double_submodule_via_product⟩ := U s
  obtain ⟨P, hP⟩ := (combine_tori D B n1 s1 matrix_right_inverse 3 B y s.1).1
  obtain ⟨Λ, F, q₀, i_two_ge_one, q0, q_bracket_bound, h_nonneg_13, inv_gamma_mul_eq_one, iterate_three_eq_compose⟩ := trace_bound_transfer (reindexed_product_function h hy) (reindexed_product_function h' hy') i
  have H := complex_analytic_bound _ (reindexed_product_function h hy) ((B + B + 2) ^ c₄) U (fun A m => ⟨(double_submodule_via_product A m).2.2, (Commute.span_left (by
    rintro _ ⟨A', m', rfl⟩
    exact (determinant_mul_lie_lattice_entry_bounds _ _).symm.trans ((congrArg int_matrix_to_real_matrix_quadratic_form_bounds ((double_submodule_via_product A' m').2.2 A m)).trans (determinant_mul_lie_lattice_entry_bounds _ _))) _ u1).eq,
      by exact_mod_cast (double_submodule_via_product A m).2.1⟩) u1
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 H.1
  obtain ⟨-, s₀, s0, hs⟩ := is _ (reindexed_product_function h hy) _ (reindexed_product_function h' hy') φ B _ Λ (by positivity) i i_two_ge_one H
  obtain ⟨⟨-, t₁, t0, ht⟩, -, t₂, h_t_nonneg, ht'⟩ := monomial_eval_polynomial_representation_degree ((B + 2) ^ K) (Nat.pow_le_pow_right (by omega) e1)
  have e_base_sequence : (0 : ℝ) ≤ B := B.cast_nonneg
  have c0_prime_bound : (2 : ℝ) ≤ B + 2 := by linarith
  have x1 : ∀ k, (B : ℝ) ≤ (B + 2) ^ (k + 1) := fun k => le_trans (by linarith) (le_self_pow₀ (by linarith) k.add_one_ne_zero)
  have n0_times_c0_cubed_bound : ∀ k, ((B : ℝ) + B + 2) ^ k ≤ (B + 2) ^ (2 * k) := fun k =>
    (pow_le_pow_left₀ (by positivity) (by nlinarith) k).trans_eq (pow_mul _ 2 k).symm
  have delta_le_v0_times_two_pow_T : ∀ k ≤ K, ((B : ℝ) + 2) ^ k ≤ ((B + 2) ^ K : ℕ) := fun k l => by push_cast; exact computable_pred_nat_le_computable_function_closure_5 c0_prime_bound l
  obtain ⟨I, hI⟩ := nonvanishing_submatrix (τ y) δ
  obtain ⟨I', hI'⟩ : ∃ I, conditional_select D B₀ y (P.1.submatrix id I) ≠ 0 := by
    have := (pseudo_inverse_decomposition hB hy.1).1
    rw [Matrix.mul_assoc, ← inverse_left_action (P := P⁻¹.1ᵀ) (P' := P.1ᵀ) (M := transpose_relation D.L ℂ * special_theta_set D B₀ y) (by
      rw [← transpose_mul, P.mul_inv, transpose_one]), ← Matrix.mul_assoc, cauchy_binet_formula_diophantine_bounded_representation] at this
    obtain ⟨I, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
    exact ⟨I, by rw [conditional_select, Matrix.mul_assoc]; exact right_ne_zero_of_mul k⟩
  have v := fun j => (tor_extended_result (reindexed_product_function h hy) δ hδ (I j)).1.trans (n0_times_c0_cubed_bound _)
  have w := fun j => (hP (I' j)).trans ((n0_times_c0_cubed_bound _).trans (delta_le_v0_times_two_pow_T _ g_inverse_lipschitz))
  have a1 := ht (.inl ⟨P.1.submatrix id I', w⟩)
  have a2 := ht (.inr ⟨δ⁻¹.1.submatrix id I, fun j => (v j).trans (delta_le_v0_times_two_pow_T _ (by omega))⟩)
  have a3 := ht' (.inl ⟨γ.1 * P.1.submatrix id I', fun j =>
    ((congrArg _ (matrix_mul_cast_commutes γ.1 (P.1ᵀ (I' j)))).trans (distance_invariant_under_action_diophantine_bounded_representation a y _)).trans_le (w j)⟩)
  have a_le_t_minus_invR_times_J_with_Q := ht' (.inr ⟨F * δ⁻¹.1.submatrix id I, fun j => by
    convert (iterate_three_eq_compose _).trans ((product_bound_by_power_diophantine_bounded_representation c0_prime_bound (pow_le_pow_left₀ e_base_sequence (by linarith) 3) (v j) (abs_nonneg _)).trans (delta_le_v0_times_two_pow_T _ e2)) using 3 <;>
      simp only [int_matrix_to_real_matrix_quadratic_form_bounds, mul_apply, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, funext_iff, map_apply, transpose_apply,
        submatrix_apply, id, implies_true]⟩)
  have ackermann_bound_by_A : conditional_select D B₀ (multiplicative_action_instance γ y) (γ.1 * P.1.submatrix id I') * D.twisted_determinant (integer_cast_bound_at_level D γ) y = conditional_select D B₀ y (P.1.submatrix id I') := by
    obtain ⟨u, g1, g2⟩ := existence_of_transition_matrix hB a hy.1
    rw [conditional_select, conditional_select, ← g2, ← det_mul, Matrix.mul_assoc, ← g1, mul_bound_bounded_arithmetic_instances_2,
      transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (transpose_relation D.L ℂ),
      Matrix.mul_assoc _ _ (complex_exponential_at_rational γ.1), show (complex_exponential_at_rational γ.1)ᵀ * transpose_relation D.L ℂ * complex_exponential_at_rational γ.1 = _ from M_invariant_under_int_symplectic (gamma_in_level3_implies_L_property a)]
  have twisted_determinant := weight_function_nonzero_diophantine_bounded_representation hB a hy.1
  simp only [Sum.elim_inl, Sum.elim_inr, inv_gamma_mul_eq_one] at a1 a2 a3 a_le_t_minus_invR_times_J_with_Q
  rw [← ackermann_bound_by_A] at a1 hI'
  have t : (2 : ℝ) ≤ (B + 2) ^ L := c0_prime_bound.trans (le_self_pow₀ (by linarith) (by omega))
  have d : ∀ k ≤ L, (k : ℝ) ≤ (B + 2) ^ L := fun k l => (nat_le_power_of_two c0_prime_bound k).trans (computable_pred_nat_le_computable_function_closure_5 c0_prime_bound l)
  have m₁ : ∀ {z}, bounded_integral_element_conjecture_hypothesis_coercions ((((B + 2) ^ K : ℕ) + 2) ^ c₁) z → bounded_integral_element_conjecture_hypothesis_coercions (((B + 2) ^ L) ^ 1) z := fun z => conjecture_hypothesis_coercions.P.mono z
    ((up c0_prime_bound (by positivity) (by push_cast; rfl) c₁).trans ((computable_pred_nat_le_computable_function_closure_5 c0_prime_bound f1).trans_eq (pow_one _).symm))
  have m₂ := fun i => house_pow_le_pow_house t (d b (by omega)) (conjecture_hypothesis_coercions.P.mono (hs i) ((up c0_prime_bound (by positivity) ((add_le_add ((up c0_prime_bound (by positivity)
    (by push_cast; exact n0_times_c0_cubed_bound _) c₂).trans (computable_pred_nat_le_computable_function_closure_5 c0_prime_bound (Nat.le_succ _))) (x1 _)).trans (p_ne_two_jet_integral_uniqueness c0_prime_bound _)) c₃).trans ((computable_pred_nat_le_computable_function_closure_5 c0_prime_bound f2).trans_eq (pow_one _).symm)))
  refine ⟨Function.ne_iff.2 ⟨.inr i₀, mul_ne_zero (pow_ne_zero _ twisted_determinant) (mul_ne_zero ring_int_embedding (pow_ne_zero _ hi))⟩,
    s₀ ^ b * (t₁ * conditional_select D B₀ (multiplicative_action_instance γ y) (γ.1 * P.1.submatrix id I') ^ p) * (t₂ * (q₀ ^ g * Λ.det * embed_to_r_vector (τ y) (δ⁻¹.1.submatrix id I)) ^ b),
    by simp [s0, t0, h_t_nonneg, left_ne_zero_of_mul hI', hI, h_nonneg_13, q0.ne'], ?_⟩
  rw [pow_mul]
  rintro (i | i)
  · convert bound_monotone_exponent t (bound_mul_diophantine_approximation_bounds_7 t (bound_mul_diophantine_approximation_bounds_7 t (bound_mul_diophantine_approximation_bounds_7 t (m₁ a3) (m₁ a2)) (m₂ (.inr i))) (house_pow_le_pow_house t (d b (by omega)) (house_pow_le_pow_house t (d g (by omega))
      (hint (k := 1) q₀ (by simpa using (Nat.cast_le.2 q_bracket_bound).trans ((x1 0).trans (computable_pred_nat_le_computable_function_closure_5 c0_prime_bound (by omega)))))))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, trace_sequence, Int.cast_natCast]
    ring
  · convert bound_monotone_exponent t (bound_mul_diophantine_approximation_bounds_7 t (bound_mul_diophantine_approximation_bounds_7 t (m₁ a1) (m₁ a_le_t_minus_invR_times_J_with_Q)) (m₂ (.inl i))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, trace_sequence, Pi.smul_apply, smul_eq_mul]
    ring
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R.H
