import Proofs.theta_series_quadratic_forms_2
import Proofs.conj_matrix_decomposition
import Proofs.bilinear_form_scaling

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework.gaussian_theta_transformations

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : symmetry_data_matrix_quadratic_forms_2 ν} {κ : ℂ} {A : Matrix ν ν ℂ}

omit [DecidableEq ν] in
theorem symmetric_term_factorization (h : Ω.IsSymm) (c a : V ν) (l : ν → ℤ) : ex (sym c a) * term Ω (a + c) l =
    ex (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a) * (ex (2 * (prepend_relation c l ⬝ᵥ affine_transform Ω a)) * term Ω c l) := by
  have e₁ : prepend_relation (a + c) l = embed_real_to_complex_complex_exponential_fundamentals a.1 + prepend_relation c l := funext fun i => by simp [prepend_relation, embed_real_to_complex_complex_exponential_fundamentals]; ring
  have e₂ : ∀ b : V ν, (fun i => 2 * (l i : ℂ) + b.1 i) = 2 • prepend_relation b l - embed_real_to_complex_complex_exponential_fundamentals b.1 := fun b =>
    funext fun i => by simp [prepend_relation, embed_real_to_complex_complex_exponential_fundamentals]; ring
  rw [term, term, e₂, e₂, e₁]
  simp only [← complex_exp_add_complex_exponential_fundamentals, sym, affine_transform, ofReal_sub, ← real_to_complex_dot_product, Prod.fst_add, Prod.snd_add, real_to_complex_additive, mulVec_add,
    add_dotProduct, dotProduct_add, two_smul, sub_dotProduct, symmetric_matrix_dot_product_comm_complex_exponential_fundamentals h (embed_real_to_complex_complex_exponential_fundamentals a.1) (prepend_relation c l),
    dotProduct_comm (embed_real_to_complex_complex_exponential_fundamentals c.2)]
  congr 1
  ring

theorem complex_derivative_theta_series (h : (Ω.map im).PosDef) (c : V ν) (z : ν → ℂ) (j : ν) :
    HasDerivAt (fun s : ℂ => ∑' l, ex (s * (2 * (prepend_relation c l ⬝ᵥ z))) * (prepend_relation c l j * term Ω c l))
      (Real.pi * I * ∑' l, 2 * (prepend_relation c l ⬝ᵥ z) * (prepend_relation c l j * term Ω c l)) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := theta_term_decay_bound h c (Real.pi * (2 * ‖z‖) + 1)
  refine has_deriv_at_sum_exp_series one_pos ((summable_gaussian_decay.mul_left K).mul_left
    (Real.exp ((Real.pi * (2 * ‖z‖) + 1) * ∑ i, |c.1 i|))) fun l s hs => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK Ω (fun _ _ => by simpa using hε.le) l) (Real.exp_pos _).le)
  have h1 (i) : ‖prepend_relation c l i‖ ≤ |c.1 i| + |(l i : ℝ)| := (norm_add_le _ _).trans (by simp [add_comm])
  have h2 : ‖prepend_relation c l ⬝ᵥ z‖ ≤ ‖z‖ * ∑ i, (|c.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (norm_le_pi_norm z i) (h1 i) (norm_nonneg _) (norm_nonneg _)
  have h3 := Finset.single_le_sum (f := fun i => |c.1 i| + |(l i : ℝ)|) (fun _ _ => by positivity) (Finset.mem_univ j)
  rw [norm_mul, norm_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, complex_exp_norm_complex_exponential_fundamentals, ← mul_add, ← Finset.sum_add_distrib,
    add_mul, one_mul, Real.exp_add, ← mul_assoc (Real.exp _), mul_assoc Real.pi, ← mul_neg]
  gcongr
  · refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, norm_mul, mul_assoc, Complex.norm_two]
    exact (mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.1 hs).le).trans (by gcongr)
  · linarith [h1 j, Real.add_one_le_exp (∑ i, (|c.1 i| + |(l i : ℝ)|))]

theorem real_derivative_symmetric_exponential (h : symmetric_positive_definite_imaginary Ω) (c a : V ν) (j : ν) :
    HasDerivAt (fun t : ℝ => ex (sym c (t • a)) * truncation_submodule Ω (t • a + c) (some j))
      (a.1 j * gaussian_lattice_product Ω c + Real.pi * I * ∑' l, 2 * (prepend_relation c l ⬝ᵥ affine_transform Ω a) * (prepend_relation c l j * term Ω c l)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => ex (s * s * (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a))) 0 0 := by
    simpa [ex] using ((((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' 0)).mul_const (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a)).const_mul
      (Real.pi * I)).cexp
  have h2 := ((((hasDerivAt_id' (0 : ℝ)).mul_const (a.1 j)).ofReal_comp).mul (has_deriv_at_scaled_vector h c a)).add
    (HasDerivAt.comp_ofReal (z := 0) (h1.mul (complex_derivative_theta_series h.2 c (affine_transform Ω a) j)))
  convert h2 using 1
  · funext t
    have h3 := ((summable_linear_times_theta h.2 (t • a + c) (some j)).of_norm.hasSum.sub
      ((summable_linear_times_theta h.2 (t • a + c) none).of_norm.hasSum.mul_left ((t * a.1 j : ℝ) : ℂ))).mul_left
        (ex (sym c (t • a)))
    rw [← basis_map_eq_lifted, ← basis_map_eq_lifted, theta_at_none_equals_base h.1] at h3
    rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, alg_ev_map, ofReal_one, one_mul, mul_left_comm, ← sub_eq_iff_eq_add',
      ← mul_sub, ← h3.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have h4 := symmetric_term_factorization h.1 c (t • a) l
    simp only [omega_form_smul, Prod.smul_fst, real_to_complex_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      mul_left_comm 2 (t : ℂ), ← mul_assoc (t : ℂ) t] at h4
    simp only [Option.elim, prepend_relation, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add]
    linear_combination ((l j : ℂ) + c.1 j) * h4
  · simp [ex, alg_ev_map, sym]

theorem symmetry_data_matrix_quadratic_forms_2.interchange_condition.linear_map_theta_transformation (h : T.interchange_condition Ω W κ) (sym_implies : symmetric_positive_definite_imaginary Ω) (hW : symmetric_positive_definite_imaginary W)
    (hA : ∀ a, affine_transform W (T.map a) = A *ᵥ affine_transform Ω a) (c : V ν) (j : ν) : truncation_submodule Ω c (some j) =
      κ * ex (sym (scaled_lattice_vector_matrix_quadratic_forms_2 2 T.pair_of_fin2) (T.map c)) * ∑ i, truncation_submodule W (T.map c + scaled_lattice_vector_matrix_quadratic_forms_2 2 T.pair_of_fin2) (some i) * A i j := by
  obtain ⟨P, hP⟩ := sym_implies.lift_equiv_from_images
  obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
  have h1 := has_deriv_at_scaled_vector sym_implies c a
  simp only [h.bilinear_form_scaling_identity_matrix_quadratic_forms c, map_smul] at h1
  have h2 := h1.unique ((has_deriv_at_scaled_vector hW (T.map c + scaled_lattice_vector_matrix_quadratic_forms_2 2 T.pair_of_fin2) (T.map a)).const_mul _)
  rw [hA, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h2
  simp [h2, dotProduct]

theorem symmetry_data_matrix_quadratic_forms_2.interchange_condition.bilinear_theta_transformation (h : T.interchange_condition Ω W κ) (sym_implies : symmetric_positive_definite_imaginary Ω) (hW : symmetric_positive_definite_imaginary W)
    (hA : ∀ a, affine_transform W (T.map a) = A *ᵥ affine_transform Ω a) (j k : ν) : ∃ δ, ∀ c d, d = T.map c + scaled_lattice_vector_matrix_quadratic_forms_2 2 T.pair_of_fin2 →
      ∑' l, prepend_relation c l j * prepend_relation c l k * term Ω c l = κ * ex (sym (scaled_lattice_vector_matrix_quadratic_forms_2 2 T.pair_of_fin2) (T.map c)) *
        (gaussian_lattice_product W d * δ + ∑' l, (prepend_relation d l ᵥ* A) j * (prepend_relation d l ᵥ* A) k * term W d l) := by
  obtain ⟨P, hP⟩ := sym_implies.lift_equiv_from_images
  obtain ⟨a, ha⟩ := P.surjective (Pi.single k 1)
  refine ⟨(∑ i, (T.map a).1 i * A i j - a.1 j) / (2 * Real.pi * I), fun c d hd => ?_⟩
  have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (real_derivative_symmetric_exponential hW d (T.map a) i).mul_const (A i j)).const_mul (κ * ex (sym (scaled_lattice_vector_matrix_quadratic_forms_2 2 T.pair_of_fin2) (T.map c)))
  have h2 := (real_derivative_symmetric_exponential sym_implies c a j).unique (h1.congr_of_eventuallyEq (.of_forall fun t => by
    simp only [h.linear_map_theta_transformation sym_implies hW hA, hd, map_add, map_smul, ← T.sym_map c, approximation_hypotheses_valuation_definitions.sym_add_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_add_right_theta_exponential_symmetry,
      ofReal_add, approximation_hypotheses_valuation_definitions.ex_add_periodic_function_fourier, add_assoc, mul_assoc, ← Finset.mul_sum]
    ring))
  have h3 (i) : Summable fun l => (prepend_relation d l ᵥ* A) k * (prepend_relation d l i * term W d l) * A i j := by
    simp only [vecMul, dotProduct, Finset.sum_mul]
    exact summable_sum fun m _ => (((summable_product_times_theta hW.2 d [m, i]).of_norm.mul_left (A m k)).mul_right
      (A i j)).congr fun l => by simp only [List.map, List.prod_cons, List.prod_nil]; ring
  have h4 : ∑' l, (prepend_relation d l ᵥ* A) j * (prepend_relation d l ᵥ* A) k * term W d l =
      ∑ i, (∑' l, (prepend_relation d l ᵥ* A) k * (prepend_relation d l i * term W d l)) * A i j := by
    simp only [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun i _ => h3 i]
    refine tsum_congr fun l => ?_
    rw [vecMul, dotProduct, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : ∑' l, prepend_relation c l j * prepend_relation c l k * term Ω c l = ∑' l, prepend_relation c l k * (prepend_relation c l j * term Ω c l) :=
    tsum_congr fun l => by ring
  have reduction_coordinate_height_dichotomy : ∑ i, (T.map a).1 i * (gaussian_lattice_product W d * A i j) = gaussian_lattice_product W d * ∑ i, (T.map a).1 i * A i j := by
    simp only [Finset.mul_sum, mul_left_comm]
  simp only [hA, ← hP, ha, dotProduct_mulVec, dotProduct_single_one, mul_assoc, tsum_mul_left, add_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, h.2.2 c, alg_ev_map, ofReal_one, one_mul, ← hd, reduction_coordinate_height_dichotomy] at h2
  have h7 := two_pi_I_ne_zero
  rw [h4, h5, ← mul_right_inj' h7, ← mul_div_assoc, mul_left_comm, mul_add, mul_div_cancel₀ _ h7]
  linear_combination h2

end

variable {g : ℕ} {Ω W : Matrix (Fin g) (Fin g) ℂ} {T : symmetry_data_matrix_quadratic_forms_2 (Fin g)} {κ : ℂ}

theorem symmetry_data_matrix_quadratic_forms_2.interchange_condition.determinant_matrix_theta_relation (h : T.interchange_condition Ω W κ) (sym_implies : symmetric_positive_definite_imaginary Ω) (hW : symmetric_positive_definite_imaginary W) :
    ∃ B : Matrix (Option (upper_triangle_indices g)) (Option (upper_triangle_indices g)) ℂ, B.det ^ 4 = κ ^ (8 * (g + 1)) ∧ ∀ c,
      matrix_entry_with_option Ω c = (κ * ex (sym (scaled_lattice_vector_matrix_quadratic_forms_2 2 T.pair_of_fin2) (T.map c))) • matrix_entry_with_option W (T.map c + scaled_lattice_vector_matrix_quadratic_forms_2 2 T.pair_of_fin2) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨B, hB, hq⟩ := exists_matrix_factorization_matrix_quadratic_forms A
  choose δ hδ using h.bilinear_theta_transformation sym_implies hW hper
  refine ⟨of fun q p => q.elim (p.elim 1 fun p => δ p.1.1 p.1.2) fun q => p.elim 0 (B q), ?_,
    fun c => funext fun p => ?_⟩
  · rw [pow_mul, ← hA, pow_right_comm, ← hB, ← det_reindex_self (Equiv.optionEquivSumPUnit.{0} _)]
    congr 1
    convert det_fromBlocks_zero₁₂ B (of fun (_ : PUnit.{1}) p => δ p.1.1 p.1.2) 1 using 2
    · ext (i | i) (j | j) <;> simp
    · simp
  cases p with
  | none => simp [vecMul, dotProduct, Fintype.sum_option, theta_series_none_equals_base sym_implies.1, theta_series_none_equals_base hW.1, h.2.2 c, alg_ev_map, mul_assoc]
  | some p =>
    rw [theta_series_expansion_matrix_quadratic_forms_2, Pi.smul_apply, vecMul, dotProduct, Fintype.sum_option, theta_series_none_equals_base hW.1]
    refine (hδ _ _ c _ rfl).trans (congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) rfl ?_))
    simp only [theta_series_expansion_matrix_quadratic_forms_2, hq, Option.elim, of_apply, ← tsum_mul_right, Finset.sum_mul]
    rw [← Summable.tsum_finsetSum fun q _ => ?_]
    · exact tsum_congr fun l => Finset.sum_congr rfl fun q _ => mul_right_comm _ _ _
    · simpa using (summable_product_times_theta hW.2 _ [q.1.1, q.1.2]).of_norm.mul_right (B q p)

end matrix_quadratic_forms
