import Proofs.cone_bound_implication_chain
import Proofs.gram_det_continuity
import Proofs.homogeneous_scaling_continuity

noncomputable section

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain

open bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.gram_determinant.gram_det_continuity bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.smooth_approximation_tools_2.gram_determinant.homogeneous_scaling_homogeneity

variable {N n : ℕ}

private def diophantine_approximation_tuple (C : kahler_pair N n) (δ : ℝ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (y : complex_vector_main_multivariable_approximation N) (c : Fin n → complex_vector_main_multivariable_approximation C.R) :
    ℝ × ℝ × ℝ × ℝ :=
  (∑ j, C.eval_2 δ φ y (eval_polynomial_family C.field y (c j)), ∑ j, normalized_schur_complement y (eval_polynomial_family C.field y (c j)),
    quadratic_form_entry (C.eval_variable_type y c) / squared_norm_vector y ^ ((n + 1) * (C.k + 1)), φ y)

private lemma eval_homogeneous_scaling_cone_bound_implication_chain (hG : weight_bound_properties) (hF : hermitian_metric_and_integral_formula) {C : kahler_pair N n} {δ : ℝ}
    {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) (c : Fin n → complex_vector_main_multivariable_approximation C.R)
    {a : ℂ} (ha : a ≠ 0) :
    diophantine_approximation_tuple C δ φ (a • y) (fun j => a ^ ((1 : ℤ) - C.e) • c j) = diophantine_approximation_tuple C δ φ y c := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have group_convolution_form := fun V => ((hb y hy).2 V).2.2 a 0 ha
  have schur_complement_nonneg := fun W : complex_vector_main_multivariable_approximation N => ((hG N 0).2 y hy.1).2 W |>.2.2.2 a 0 ha
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hny := norm_pos_on_sphere hy.1
  simp only [diophantine_approximation_tuple, Prod.mk.injEq]
  refine ⟨Finset.sum_congr rfl fun j _ => ?_, Finset.sum_congr rfl fun j _ => ?_, ?_, hφ.2 a y ha⟩
  · rw [pair_field_scaled_homogeneity C.toPair ha]; simpa using group_convolution_form (eval_polynomial_family C.field y (c j))
  · rw [pair_field_scaled_homogeneity C.toPair ha]; simpa using schur_complement_nonneg (eval_polynomial_family C.field y (c j))
  · rw [mu_map_smul C.toPair ha, gram_det_smul hG, norm_sq_smul_norm_sq_properties_and_scaling, mul_pow, ← pow_mul, norm_pow, ← pow_mul]
    field_simp
    ring_nf

private lemma eval_continuous_within_at (hF : hermitian_metric_and_integral_formula) {C : kahler_pair N n} {δ : ℝ}
    {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) (c : Fin n → complex_vector_main_multivariable_approximation C.R) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) :
    ContinuousWithinAt (fun z => diophantine_approximation_tuple C δ φ z c) C.matrix_factorization_consequence y := by
  obtain ⟨⟨H, h_continuous_on, hH⟩, -, -, -⟩ := hF N n C δ φ hφ
  have hy0 : y ≠ 0 := hy.1
  simp only [diophantine_approximation_tuple]
  refine ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ ?_))
  · have opaque_X_property_from_group_data : ContinuousWithinAt (fun z => (H z, z)) C.matrix_factorization_consequence y := (h_continuous_on y hy).prodMk continuousWithinAt_id
    have hout : Continuous fun m : (Fin N → Fin N → ℂ) × complex_vector_main_multivariable_approximation N =>
        ∑ j, product_upper_set (Matrix.of m.1) (eval_polynomial_family C.field m.2 (c j)) :=
      continuous_finsetSum _ fun j _ =>
        continuous_gram_matrix_eval.comp (continuous_fst.prodMk ((compose_continuous _ _).comp continuous_snd))
    refine (hout.continuousAt.comp_continuousWithinAt opaque_X_property_from_group_data).congr (fun z hz => ?_) ?_
    · exact Finset.sum_congr rfl fun j _ => (hH z hz).2 _
    · exact Finset.sum_congr rfl fun j _ => (hH y hy).2 _
  · refine ContinuousAt.continuousWithinAt ?_
    refine tendsto_finsetSum _ fun j _ => ?_
    have hj : ContinuousAt ((fun q : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation N => normalized_schur_complement q.1 q.2) ∘
        fun z => (z, eval_polynomial_family C.field z (c j))) y :=
      ContinuousAt.comp (continuous_at_inner_product (V := eval_polynomial_family C.field y (c j)) hy0)
        (continuous_id.prodMk (compose_continuous _ _)).continuousAt
    exact hj
  · refine ContinuousAt.continuousWithinAt ?_
    exact ((sum_transpose_symplectic_identity_continuity.comp (pair_continuous C.toPair c)).continuousAt).div
      (continuous_opaque_function.pow _).continuousAt (pow_ne_zero _ (norm_pos_on_sphere hy0).ne')
  · exact (hφ.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hy0)).continuousWithinAt

private lemma eval_local_existence_near_point (hG : weight_bound_properties) (hF : hermitian_metric_and_integral_formula) {C : kahler_pair N n} {δ : ℝ}
    {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {y₀ : complex_vector_main_multivariable_approximation N} {c₀ : Fin n → complex_vector_main_multivariable_approximation C.R} (h₀ : C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 y₀ c₀)
    {O : Set (ℝ × ℝ × ℝ × ℝ)} (hO : O ∈ 𝓝 (diophantine_approximation_tuple C δ φ y₀ c₀)) :
    ∀ᶠ y in 𝓝 y₀, y ∈ C.matrix_factorization_consequence → ∃ c, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 y c ∧ diophantine_approximation_tuple C δ φ y c ∈ O := by
  have hy₀ : y₀ ∈ C.matrix_factorization_consequence := h₀.1
  have hpos : 0 < quadratic_form_entry (C.eval_variable_type y₀ c₀) := ((hG C.P (n + 1)).1 _).2.1.mpr h₀.2
  have h1 : ∀ᶠ z in 𝓝 y₀, 0 < quadratic_form_entry (C.eval_variable_type z c₀) :=
    ((sum_transpose_symplectic_identity_continuity.comp (pair_continuous C.toPair c₀)).tendsto y₀).eventually_const_lt hpos
  have h2 : ∀ᶠ z in 𝓝[C.matrix_factorization_consequence] y₀, diophantine_approximation_tuple C δ φ z c₀ ∈ O :=
    (eval_continuous_within_at hF hφ c₀ hy₀).tendsto.eventually_mem hO
  rw [eventually_nhdsWithin_iff] at h2
  filter_upwards [h1, h2] with z coordinate_satisfies_H hz2 hzC
  exact ⟨c₀, ⟨hzC, ((hG C.P (n + 1)).1 _).2.1.mp coordinate_satisfies_H⟩, hz2 hzC⟩

private lemma coefficient_update_discriminant (hG : weight_bound_properties) (hF : hermitian_metric_and_integral_formula) {C : kahler_pair N n} {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ}
    (hφ : smooth_scale_invariant φ) {y : complex_vector_main_multivariable_approximation N} {c : Fin n → complex_vector_main_multivariable_approximation C.R} (hc : C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 y c) (j : Fin n)
    (b : complex_vector_main_multivariable_approximation C.R) (g : Fin (n + 1) → ℂ) (hb : eval_polynomial_family C.value y b = ∑ i, g i • C.eval_variable_type y c i)
    (hg : g j.succ ≠ 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 y (Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b)) ∧
      quadratic_form_entry (C.eval_variable_type y (Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b))) =
        t ^ 2 * (‖g j.succ‖ ^ 2 * (s ^ 2) ^ (n - 1) * quadratic_form_entry (C.eval_variable_type y c)) ∧
      ∑ i, C.eval_2 δ φ y (eval_polynomial_family C.field y (Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b) i)) =
        t ^ 2 * C.eval_2 δ φ y (eval_polynomial_family C.field y b) +
          s ^ 2 * ∑ i ∈ Finset.univ \ {j}, C.eval_2 δ φ y (eval_polynomial_family C.field y (c i)) := by
  set k : Fin (n + 1) := j.succ with k_def
  set c' : Fin n → complex_vector_main_multivariable_approximation C.R := Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b) with hc'
  set d : Fin (n + 1) → ℂ := Fin.cons 1 (Function.update (fun _ => (s : ℂ)) j 1) with hd
  set M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).updateRow k
    ((t : ℂ) • g) with hM₁
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.diagonal d * M₁ with hM
  have h_det_eq_9 : M₁.det = (t : ℂ) * g k := by
    have h := Matrix.det_updateRow_sum (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k ((t : ℂ) • g)
    have height_bound_bilinear : (∑ m, ((t : ℂ) • g) m • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) m) = (t : ℂ) • g := by
      funext b'
      simp [Matrix.one_apply, Finset.sum_apply]
    rw [height_bound_bilinear, Matrix.det_one] at h
    simpa [hM₁] using h
  have H_product_rule : ∏ a, d a = (s : ℂ) ^ (n - 1) := by
    rw [hd, Fin.prod_univ_succ, Fin.cons_zero, one_mul]
    simp only [Fin.cons_succ]
    rw [Finset.prod_update_of_mem (Finset.mem_univ j), Finset.prod_const, one_mul,
      Finset.card_univ_sdiff, Finset.card_singleton, Fintype.card_fin]
  have det_bound_divisibility : M.det = (t : ℂ) * g k * (s : ℂ) ^ (n - 1) := by
    rw [hM, Matrix.det_mul, Matrix.det_diagonal, H_product_rule, h_det_eq_9]; ring
  have h_scalar_det_zero : M.det ≠ 0 := by
    rw [det_bound_divisibility]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast ht.ne') hg) (pow_ne_zero _ (by exact_mod_cast hs.ne'))
  have weighted_monomial_function : (fun a => ∑ b', M a b' • C.eval_variable_type y c b') = C.eval_variable_type y c' := by
    funext a
    simp only [hM, Matrix.diagonal_mul]
    refine Fin.cases ?_ (fun i => ?_) a
    · have h0 : (0 : Fin (n + 1)) ≠ k := (Fin.succ_ne_zero j).symm
      simp only [hM₁, Matrix.updateRow_ne h0, hd, Fin.cons_zero, one_mul, Matrix.one_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp [Pair.eval_variable_type]
    · by_cases hi : i = j
      · subst hi
        simp only [hM₁, k_def, Matrix.updateRow_self, hd, Fin.cons_succ, Function.update_self, one_mul,
          Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [← Finset.smul_sum, ← hb]
        simp [Pair.eval_variable_type, hc']
        rw [← Complex.coe_smul, ← Complex.coe_smul, poly_eval_smul_linear]
      · have kernel_nonzero : i.succ ≠ k := fun h => hi (Fin.succ_injective _ h)
        simp only [hM₁, Matrix.updateRow_ne kernel_nonzero, hd, Fin.cons_succ, Function.update_of_ne hi, Matrix.one_apply,
          mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simp [Pair.eval_variable_type, hc', Function.update_of_ne hi]
        rw [← Complex.coe_smul, ← Complex.coe_smul, poly_eval_smul_linear]
  obtain ⟨hli, gram_det_result⟩ := gram_det_invertible_transform hG hc.2 M h_scalar_det_zero
  rw [weighted_monomial_function] at hli gram_det_result
  refine ⟨⟨hc.1, hli⟩, ?_, ?_⟩
  · rw [gram_det_result, det_bound_divisibility]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos ht]
    ring
  · have h_update_col : (fun i => C.eval_2 δ φ y (eval_polynomial_family C.field y (c' i))) = Function.update
        (fun i => C.eval_2 δ φ y (eval_polynomial_family C.field y ((s : ℂ) • c i))) j
          (C.eval_2 δ φ y (eval_polynomial_family C.field y ((t : ℂ) • b))) := by
      funext i
      exact Function.apply_update (fun _ v => C.eval_2 δ φ y (eval_polynomial_family C.field y v)) _ j _ i
    rw [show ∑ i, C.eval_2 δ φ y (eval_polynomial_family C.field y (c' i)) =
        ∑ i, (fun i => C.eval_2 δ φ y (eval_polynomial_family C.field y (c' i))) i from rfl, h_update_col,
      Finset.sum_update_of_mem (Finset.mem_univ j), Finset.mul_sum]
    simp only [poly_eval_smul_linear, vandermonde_smul_C hF hφ hc.1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
      abs_of_pos ht]

private lemma property_from_nonmembership (hG : weight_bound_properties) (hP : regularity_conditions) (hF : hermitian_metric_and_integral_formula) {C : kahler_pair N n}
    {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) (hn : 0 < n) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence)
    (hyi : y ∉ C.nondegenerate_locus) : C.good_frame_exists δ φ y := by
  obtain ⟨⟨c, hc⟩, hcb, -, -⟩ := hP N n C.toPair y hy
  obtain ⟨htan, -, -, ⟨ce, hce, fibre_fourth⟩, -⟩ := C.fibre y hy
  set B : Fin (n + 1) → complex_vector_main_multivariable_approximation N := Fin.cons y fun j => eval_polynomial_family C.field y (c j) with hB
  set e : Fin (n + 1) → complex_vector_main_multivariable_approximation C.R := Fin.cons ce c with he
  have heB : ∀ i, eval_polynomial_family C.field y (e i) = B i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [he, hB] using hce
    · simp [he, hB]
  have aeval_homogeneous_scaling_independence_valuation : ∀ i, eval_polynomial_family C.value y (e i) = C.eval_variable_type y c i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [he, Pair.eval_variable_type] using fibre_fourth
    · simp [he, Pair.eval_variable_type]
  have not_lin_indep : ¬ LinearIndependent ℂ B := by
    intro h
    refine hyi (((hcb c hc).2).mpr ⟨hy, fun i => ?_, h⟩)
    have h' := htan (e i)
    rw [heB] at h'
    exact h'
  obtain ⟨g, linear_dep_witness, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp not_lin_indep
  obtain ⟨j, hj⟩ : ∃ j : Fin n, g j.succ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hsum := linear_dep_witness
    rw [Fin.sum_univ_succ] at hsum
    simp only [h, zero_smul, Finset.sum_const_zero, add_zero, hB, Fin.cons_zero] at hsum
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hy.1
    exact hi₀ (Fin.cases hg0 (fun i => h i) i₀)
  set b : complex_vector_main_multivariable_approximation C.R := ∑ i, g i • e i with b_def_3
  have h_combination_zero : eval_polynomial_family C.field y b = 0 := by
    rw [b_def_3, compose_linear_in_sum]
    simp only [poly_eval_smul_linear, heB]
    exact linear_dep_witness
  have eval_combination_eq_sum : eval_polynomial_family C.value y b = ∑ i, g i • C.eval_variable_type y c i := by
    rw [b_def_3, compose_linear_in_sum]
    simp only [poly_eval_smul_linear, aeval_homogeneous_scaling_independence_valuation]
  have h0 : C.eval_2 δ φ y 0 = 0 := by simpa using vanishes_on_direction hF hφ hy 0
  set K := ∑ i ∈ Finset.univ \ {j}, C.eval_2 δ φ y (eval_polynomial_family C.field y (c i))
  set E := Real.exp (-φ y) * squared_norm_vector y ^ ((n + 1) * (C.k + 1))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set s : ℝ := Real.sqrt (n / (|K| + 1))
  have hK1 : 0 < |K| + 1 := by have := abs_nonneg K; linarith
  have pfaffian_as_determinant_of_submatrix : s ^ 2 = n / (|K| + 1) := Real.sq_sqrt (div_pos hnR hK1).le
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hnR hK1)
  have gram_det_result : 0 < quadratic_form_entry (C.eval_variable_type y c) := ((hG C.P (n + 1)).1 _).2.1.mpr hc.2
  set X := ‖g j.succ‖ ^ 2 * (s ^ 2) ^ (n - 1) * quadratic_form_entry (C.eval_variable_type y c)
  have hX : 0 < X := by
    have : 0 < ‖g j.succ‖ := norm_pos_iff.mpr hj
    exact mul_pos (mul_pos (pow_pos this 2) (pow_pos (pow_pos hs 2) _)) gram_det_result
  set t : ℝ := Real.sqrt ((|E| + 1) / X)
  have fourier_parity : 0 < |E| + 1 := by have := abs_nonneg E; linarith
  have height_of_pair_u_one : t ^ 2 = (|E| + 1) / X := Real.sq_sqrt (div_pos fourier_parity hX).le
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos fourier_parity hX)
  obtain ⟨hbasis, h_basis_5, group_convolution_form⟩ := coefficient_update_discriminant hG hF hφ hc j b g eval_combination_eq_sum hj hs ht (δ := δ)
  refine ⟨_, hbasis, ?_, ?_⟩
  · rw [group_convolution_form, h_combination_zero, h0, mul_zero, zero_add, pfaffian_as_determinant_of_submatrix]
    have h1 : n / (|K| + 1) * K ≤ n / (|K| + 1) * |K| :=
      mul_le_mul_of_nonneg_left (le_abs_self K) (div_pos hnR hK1).le
    have h2 : n / (|K| + 1) * |K| < n := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hK1]
      nlinarith [abs_nonneg K]
    linarith
  · rw [h_basis_5, height_of_pair_u_one, div_mul_cancel₀ _ hX.ne']
    linarith [le_abs_self E]

private lemma property_from_negative_value (hG : weight_bound_properties) (hP : regularity_conditions) (hF : hermitian_metric_and_integral_formula) {C : kahler_pair N n}
    {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) (hn : 0 < n) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence)
    {V : complex_vector_main_multivariable_approximation N} (hV : C.busemann_retraction_structure y V) (hneg : C.eval_2 δ φ y V < 0) : C.good_frame_exists δ φ y := by
  by_cases hyi : y ∈ C.nondegenerate_locus
  swap
  · exact property_from_nonmembership hG hP hF hφ hn hy hyi
  obtain ⟨⟨c, hc⟩, hcb, -, -⟩ := hP N n C.toPair y hy
  obtain ⟨-, -, -, -, h_deformation⟩ := C.fibre y hy
  obtain ⟨b, le_valuation_subring⟩ := h_deformation.mpr hyi.2 V hV
  obtain ⟨a₀, a, obtain_witness_2_2, h_combination_zero⟩ := (hcb c hc).1 b
  set g : Fin (n + 1) → ℂ := Fin.cons a₀ a with g_def_2
  have eval_combination_eq_sum : eval_polynomial_family C.value y b = ∑ i, g i • C.eval_variable_type y c i := by
    rw [obtain_witness_2_2, Fin.sum_univ_succ]
    simp [g_def_2, Pair.eval_variable_type]
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have h_busemann_retraction_2 : V = a₀ • y := by
      rw [← le_valuation_subring, h_combination_zero]
      simp [h]
    rw [h_busemann_retraction_2, vanishes_on_direction hF hφ hy] at hneg
    exact lt_irrefl _ hneg
  have h_gj_eq_zero : g j.succ ≠ 0 := by simpa [g_def_2] using hj
  set f := C.eval_2 δ φ y V
  set K := ∑ i ∈ Finset.univ \ {j}, C.eval_2 δ φ y (eval_polynomial_family C.field y (c i))
  set E := Real.exp (-φ y) * squared_norm_vector y ^ ((n + 1) * (C.k + 1))
  have gram_det_result : 0 < quadratic_form_entry (C.eval_variable_type y c) := ((hG C.P (n + 1)).1 _).2.1.mpr hc.2
  set P := ‖g j.succ‖ ^ 2 * ((1 : ℝ) ^ 2) ^ (n - 1) * quadratic_form_entry (C.eval_variable_type y c)
  have hP0 : 0 < P := by
    have : 0 < ‖g j.succ‖ := norm_pos_iff.mpr h_gj_eq_zero
    simp only [P, one_pow, mul_one]
    exact mul_pos (pow_pos this 2) gram_det_result
  have hK0 : 0 ≤ |K| + n + 1 := by have := abs_nonneg K; positivity
  have fourier_parity : 0 < |E| + 1 := by have := abs_nonneg E; linarith
  set A := (|K| + n + 1) / (-f)
  set Q := (|E| + 1) / P
  have hA : A * f = -(|K| + n + 1) := by
    simp only [A]; rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
  have h_poly_coeff_nonneg : 0 ≤ A := div_nonneg hK0 (by linarith)
  have hQ : Q * P = |E| + 1 := by simp only [Q]; field_simp
  have q_pos_2 : 0 < Q := div_pos fourier_parity hP0
  set t : ℝ := Real.sqrt (A + Q)
  have height_of_pair_u_one : t ^ 2 = A + Q := Real.sq_sqrt (by linarith)
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨hbasis, h_basis_5, group_convolution_form⟩ := coefficient_update_discriminant hG hF hφ hc j b g eval_combination_eq_sum h_gj_eq_zero one_pos ht (δ := δ)
  refine ⟨_, hbasis, ?_, ?_⟩
  · rw [group_convolution_form, le_valuation_subring, height_of_pair_u_one, one_pow, one_mul, add_mul]
    have : Q * f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos q_pos_2.le hneg.le
    have hK := le_abs_self K
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · rw [h_basis_5]
    change E < t ^ 2 * P
    rw [height_of_pair_u_one, add_mul]
    have : 0 ≤ A * P := mul_nonneg h_poly_coeff_nonneg hP0.le
    have hE := le_abs_self E
    linarith

private lemma property_iff_evaluation_bounds {C : kahler_pair N n} {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ} {y : complex_vector_main_multivariable_approximation N}
    (hy : y ∈ C.matrix_factorization_consequence) : C.good_frame_exists δ φ y ↔ ∃ c, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 y c ∧
      (diophantine_approximation_tuple C δ φ y c).1 < n ∧ Real.exp (-(diophantine_approximation_tuple C δ φ y c).2.2.2) < (diophantine_approximation_tuple C δ φ y c).2.2.1 := by
  have hpos : 0 < squared_norm_vector y ^ ((n + 1) * (C.k + 1)) := pow_pos (norm_pos_on_sphere hy.1) _
  simp only [kahler_pair.good_frame_exists, diophantine_approximation_tuple, lt_div_iff₀ hpos]

private def eta_open_set (m η : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | x.1 + η * |x.2.1| < m ∧ Real.exp (η - x.2.2.2) < x.2.2.1}

private lemma eta_open_set_isOpen (m η : ℝ) : IsOpen (eta_open_set m η) := by
  have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 + η * |x.2.1| < m} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | Real.exp (η - x.2.2.2) < x.2.2.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

private lemma eta_open_set_antitone (m : ℝ) : ∀ η η', 0 < η' → η' ≤ η → eta_open_set m η ⊆ eta_open_set m η' := by
  intro η η' _ hle x hx
  refine ⟨lt_of_le_of_lt ?_ hx.1, lt_of_le_of_lt (Real.exp_le_exp.2 (by linarith)) hx.2⟩
  have := mul_le_mul_of_nonneg_right hle (abs_nonneg x.2.1)
  linarith

private lemma exists_eta_exp_bound {a b p r m : ℝ} (ha : a < m) (hr : Real.exp (-p) < r) :
    ∃ η > 0, a + η * |b| < m ∧ Real.exp (η - p) < r := by
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), a + η * |b| < m := by
    have : Tendsto (fun η : ℝ => a + η * |b|) (𝓝 0) (𝓝 (a + 0 * |b|)) :=
      tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
    exact this.eventually_lt_const (by simpa using ha)
  have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), Real.exp (η - p) < r := by
    have : Tendsto (fun η : ℝ => Real.exp (η - p)) (𝓝 0) (𝓝 (Real.exp (0 - p))) :=
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)).tendsto 0
    exact this.eventually_lt_const (by simpa using hr)
  obtain ⟨η, ⟨h1, h2⟩, hη⟩ :=
    (((h1.and h2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨η, hη, h1, h2⟩

private lemma local_eta_bound_exists {C : kahler_pair N n} {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ} {y : complex_vector_main_multivariable_approximation N}
    (hy : y ∈ C.matrix_factorization_consequence) (h : C.good_frame_exists δ φ y) :
    ∃ η > 0, ∃ c, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 y c ∧ diophantine_approximation_tuple C δ φ y c ∈ eta_open_set n η := by
  obtain ⟨c, hc, h1, h2⟩ := (property_iff_evaluation_bounds hy).1 h
  obtain ⟨η, hη, h3, h4⟩ := exists_eta_exp_bound (b := (diophantine_approximation_tuple C δ φ y c).2.1) h1 h2
  exact ⟨η, hη, c, hc, h3, h4⟩

private lemma uniform_eta_from_compact (hG : weight_bound_properties) (hF : hermitian_metric_and_integral_formula) {C : kahler_pair N n} {δ : ℝ}
    {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {S : Set (complex_vector_main_multivariable_approximation N)} (hS : IsCompact S)
    {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)} (hO : ∀ η, IsOpen (O η)) (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ S, ∃ η > 0, ∃ c, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 y c ∧ diophantine_approximation_tuple C δ φ y c ∈ O η) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.matrix_factorization_consequence → ∃ c, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 y c ∧ diophantine_approximation_tuple C δ φ y c ∈ O η := by
  refine hS.induction_on (p := fun s => ∃ η > 0, ∀ᶠ y in 𝓝ˢ s, y ∈ C.matrix_factorization_consequence →
      ∃ c, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 y c ∧ diophantine_approximation_tuple C δ φ y c ∈ O η) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, by simp [nhdsSet_empty]⟩
  · rintro s t hst ⟨η, hη, ht⟩
    exact ⟨η, hη, ht.filter_mono (nhdsSet_mono hst)⟩
  · rintro s t ⟨η, hη, hs⟩ ⟨η', eta_bound, ht⟩
    have exists_orthogonal_nilpotent_element : 0 < min η η' := lt_min hη eta_bound
    refine ⟨min η η', exists_orthogonal_nilpotent_element, ?_⟩
    rw [nhdsSet_union, eventually_sup]
    constructor
    · filter_upwards [hs] with y hy h_c_exists_2
      obtain ⟨c, hc, c_choice⟩ := hy h_c_exists_2
      exact ⟨c, hc, hmono _ _ exists_orthogonal_nilpotent_element (min_le_left _ _) c_choice⟩
    · filter_upwards [ht] with y hy h_c_exists_2
      obtain ⟨c, hc, c_choice⟩ := hy h_c_exists_2
      exact ⟨c, hc, hmono _ _ exists_orthogonal_nilpotent_element (min_le_right _ _) c_choice⟩
  · intro x hx
    obtain ⟨η, hη, c₀, hc₀, h_exists_16⟩ := h x hx
    have aeval_homogeneous_scaling_independence_valuation := eval_local_existence_near_point hG hF hφ hc₀ ((hO η).mem_nhds h_exists_16)
    refine ⟨interior {y | y ∈ C.matrix_factorization_consequence → ∃ c, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 y c ∧ diophantine_approximation_tuple C δ φ y c ∈ O η},
      mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 aeval_homogeneous_scaling_independence_valuation), η, hη, ?_⟩
    exact Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 subset_rfl) interior_subset

private lemma uniform_eta_from_domain (hG : weight_bound_properties) (hC : homogeneous_fiber_properties) (hF : hermitian_metric_and_integral_formula) {C : kahler_pair N n}
    {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)} (hO : ∀ η, IsOpen (O η))
    (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ C.matrix_factorization_consequence, squared_norm_vector y = 1 → ∃ η > 0, ∃ c, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 y c ∧ diophantine_approximation_tuple C δ φ y c ∈ O η) :
    ∃ η > 0, ∀ y ∈ C.matrix_factorization_consequence, ∃ c, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 y c ∧ diophantine_approximation_tuple C δ φ y c ∈ O η := by
  obtain ⟨η, hη, aeval_homogeneous_scaling_independence_valuation⟩ := uniform_eta_from_compact hG hF hφ (hC N n C.toCone).1
    hO hmono (fun y hy => h y hy.1 hy.2)
  refine ⟨η, hη, fun y hy => ?_⟩
  have hpos := norm_pos_on_sphere hy.1
  set r : ℝ := Real.sqrt (squared_norm_vector y)
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  set a : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have ha : a ≠ 0 := by simp [a, hr.ne']
  have hay : a • y ∈ C.matrix_factorization_consequence := ((hC N n C.toCone).2.2 y hy).1 a ha |>.1
  have hnorm : squared_norm_vector (a • y) = 1 := by
    rw [norm_sq_smul_norm_sq_properties_and_scaling]
    have : ‖a‖ = r⁻¹ := by simp [a, abs_of_pos hr]
    rw [this, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  obtain ⟨c, hc, c_choice⟩ := aeval_homogeneous_scaling_independence_valuation.self_of_nhdsSet (a • y) ⟨hay, hnorm⟩ hay
  have ha' : a⁻¹ ≠ 0 := inv_ne_zero ha
  have h_eval_pair : a⁻¹ • a • y = y := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  refine ⟨fun j => a⁻¹ ^ ((1 : ℤ) - C.e) • c j, ?_, ?_⟩
  · have := pair_preserved_under_scaling hC ha' hc
    rwa [h_eval_pair] at this
  · have := eval_homogeneous_scaling_cone_bound_implication_chain hG hF hφ hay c ha' (δ := δ)
    rw [h_eval_pair] at this
    rwa [this]

private lemma exists_constant_witness (hG : weight_bound_properties) (hC : homogeneous_fiber_properties) (hP : regularity_conditions) (hF : hermitian_metric_and_integral_formula)
    {C : kahler_pair N n} (δ : ℝ) (hn : 0 < n) : ∃ a : ℝ, C.global_good_frame_hypothesis δ fun _ => a := by
  have phi_bound : smooth_scale_invariant (fun _ : complex_vector_main_multivariable_approximation N => (0 : ℝ)) := ⟨contDiffOn_const, fun _ _ _ => rfl⟩
  obtain ⟨m, hm, cubic_diophantine_bound_for_helper_fn⟩ := uniform_eta_from_domain hG hC hF (C := C) (δ := δ) phi_bound
    (O := fun η => {x | x.1 < n ∧ η < x.2.2.1})
    (fun η => by
      have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 < n} := isOpen_lt (by fun_prop) continuous_const
      have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | η < x.2.2.1} := isOpen_lt continuous_const (by fun_prop)
      exact h1.inter h2)
    (fun η η' _ hle x hx => ⟨hx.1, lt_of_le_of_lt hle hx.2⟩) (fun y hy _ => by
      obtain ⟨c, hc⟩ := (hP N n C.toPair y hy).1
      set j : Fin n := ⟨0, hn⟩
      set K := ∑ i, C.eval_2 δ (fun _ => 0) y (eval_polynomial_family C.field y (c i))
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      set s : ℝ := Real.sqrt (n / (|K| + 1))
      have pfaffian_as_determinant_of_submatrix : s ^ 2 = n / (|K| + 1) := Real.sq_sqrt (by positivity)
      have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hb : eval_polynomial_family C.value y (c j) = ∑ i, (Pi.single j.succ (1 : ℂ) : Fin (n + 1) → ℂ) i • C.eval_variable_type y c i := by
        simp [Pi.single_apply, Pair.eval_variable_type]
      obtain ⟨hc', gram_det_result, hsum⟩ := coefficient_update_discriminant hG hF phi_bound hc j (c j) _ hb (by simp) hs hs
      rw [Function.update_eq_self j (fun i => (s : ℂ) • c i)] at hc' gram_det_result hsum
      have hK : C.eval_2 δ (fun _ => 0) y (eval_polynomial_family C.field y (c j)) +
          ∑ i ∈ Finset.univ \ {j}, C.eval_2 δ (fun _ => 0) y (eval_polynomial_family C.field y (c i)) = K := by
        exact (Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j)
          (fun i => C.eval_2 δ (fun _ => 0) y (eval_polynomial_family C.field y (c i)))).symm
      have h_vanishing_implies : ∑ i, C.eval_2 δ (fun _ => 0) y (eval_polynomial_family C.field y ((s : ℂ) • c i)) = s ^ 2 * K := by
        rw [hsum, ← hK]; ring
      have hg0 : 0 < quadratic_form_entry (C.eval_variable_type y c) := ((hG C.P (n + 1)).1 _).2.1.2 hc.2
      have h_basis_5 : 0 < quadratic_form_entry (C.eval_variable_type y fun i => (s : ℂ) • c i) := by
        rw [gram_det_result]; simp only [Pi.single_eq_same, norm_one, one_pow, one_mul]; positivity
      have h_ratio_in_oval : 0 < (diophantine_approximation_tuple C δ (fun _ => 0) y fun i => (s : ℂ) • c i).2.2.1 :=
        div_pos h_basis_5 (pow_pos (norm_pos_on_sphere hy.1) _)
      refine ⟨_, half_pos h_ratio_in_oval, _, hc', ?_, half_lt_self h_ratio_in_oval⟩
      show ∑ i, C.eval_2 δ (fun _ => 0) y (eval_polynomial_family C.field y ((s : ℂ) • c i)) < n
      rw [h_vanishing_implies, pfaffian_as_determinant_of_submatrix]
      have h1 : n / (|K| + 1) * K ≤ n / (|K| + 1) * |K| :=
        mul_le_mul_of_nonneg_left (le_abs_self K) (by positivity)
      have h2 : n / (|K| + 1) * |K| < n := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg K]
      linarith)
  refine ⟨-Real.log m, ⟨contDiffOn_const, fun _ _ _ => rfl⟩, fun y hy => ?_⟩
  obtain ⟨c, hc, hsum, hlt⟩ := cubic_diophantine_bound_for_helper_fn y hy
  have group_convolution_form : ∀ V, C.eval_2 δ (fun _ => -Real.log m) y V = C.eval_2 δ (fun _ => 0) y V := by
    intro V; simp [kahler_pair.eval_2, quadratic_defect]
  refine (property_iff_evaluation_bounds hy).2 ⟨c, hc, ?_, ?_⟩
  · simpa [diophantine_approximation_tuple, group_convolution_form] using hsum
  · simpa [diophantine_approximation_tuple, Real.exp_log hm] using hlt

private lemma property_stable_under_perturbation (hG : weight_bound_properties) (hC : homogeneous_fiber_properties) (hF : hermitian_metric_and_integral_formula) {C : kahler_pair N n}
    {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ} (h : C.global_good_frame_hypothesis δ φ) : ∀ᶠ δ' in 𝓝 δ, C.global_good_frame_hypothesis δ' φ := by
  obtain ⟨η, hη, cubic_diophantine_bound_for_helper_fn⟩ := uniform_eta_from_domain hG hC hF h.1 (eta_open_set_isOpen n) (eta_open_set_antitone n)
    (fun y hy _ => local_eta_bound_exists hy (h.2 y hy))
  obtain ⟨b₀, hb₀⟩ := (hF N n C δ φ h.1).2.1
  obtain ⟨b₁, hb₁⟩ := (hF N n C (δ + 1) φ h.1).2.1
  have hlim : Tendsto (fun δ' => |δ' - δ| * (|b₀| + |b₁|)) (𝓝 δ) (𝓝 (|δ - δ| * (|b₀| + |b₁|))) :=
    ((continuous_id.sub continuous_const).abs.mul continuous_const).tendsto δ
  filter_upwards [hlim.eventually_lt_const (by simpa using hη)] with δ' h_delta_prime_bound
  refine ⟨h.1, fun y hy => ?_⟩
  obtain ⟨c, hc, h1, h2⟩ := cubic_diophantine_bound_for_helper_fn y hy
  have schur_complement_nonneg : ∀ j, 0 ≤ normalized_schur_complement y (eval_polynomial_family C.field y (c j)) := fun j =>
    ((hG N 0).2 y hy.1).2 (eval_polynomial_family C.field y (c j)) |>.2.1
  have hj : ∀ j, C.eval_2 δ' φ y (eval_polynomial_family C.field y (c j)) ≤
      C.eval_2 δ φ y (eval_polynomial_family C.field y (c j)) + η * normalized_schur_complement y (eval_polynomial_family C.field y (c j)) := by
    intro j
    set V := eval_polynomial_family C.field y (c j)
    have e : C.eval_2 δ' φ y V = C.eval_2 δ φ y V + (δ' - δ) * (C.eval_2 (δ + 1) φ y V - C.eval_2 δ φ y V) := by
      simp only [kahler_pair.eval_2]; ring
    have a₀ := ((hb₀ y hy).2 V).1
    have a₁ := ((hb₁ y hy).2 V).1
    have k₁ : (δ' - δ) * (C.eval_2 (δ + 1) φ y V - C.eval_2 δ φ y V) ≤ |δ' - δ| * ((|b₀| + |b₁|) * normalized_schur_complement y V) := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine le_trans (abs_sub _ _) ?_
      have := le_abs_self b₀
      have := le_abs_self b₁
      nlinarith [schur_complement_nonneg j]
    have k₂ : |δ' - δ| * ((|b₀| + |b₁|) * normalized_schur_complement y V) ≤ η * normalized_schur_complement y V := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h_delta_prime_bound.le (schur_complement_nonneg j)
    linarith
  have hsum : ∑ j, C.eval_2 δ' φ y (eval_polynomial_family C.field y (c j)) ≤ ∑ j, C.eval_2 δ φ y (eval_polynomial_family C.field y (c j)) +
      η * |∑ j, normalized_schur_complement y (eval_polynomial_family C.field y (c j))| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => schur_complement_nonneg j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  refine (property_iff_evaluation_bounds hy).2 ⟨c, hc, lt_of_le_of_lt hsum h1, ?_⟩
  exact lt_of_le_of_lt (Real.exp_le_exp.2 (by simp [diophantine_approximation_tuple]; linarith)) h2

private lemma property_scaling_invariant_cone_bound_implication_chain (hG : weight_bound_properties) (hC : homogeneous_fiber_properties) (hF : hermitian_metric_and_integral_formula) {C : kahler_pair N n} {δ : ℝ}
    {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) {a : ℂ} (ha : a ≠ 0)
    (h : C.good_frame_exists δ φ y) : C.good_frame_exists δ φ (a • y) := by
  obtain ⟨c, hc, h1, h2⟩ := (property_iff_evaluation_bounds hy).1 h
  have hay : a • y ∈ C.matrix_factorization_consequence := ((hC N n C.toCone).2.2 y hy).1 a ha |>.1
  have e := eval_homogeneous_scaling_cone_bound_implication_chain hG hF hφ hy c ha (δ := δ)
  refine (property_iff_evaluation_bounds hay).2 ⟨_, pair_preserved_under_scaling hC ha hc, ?_, ?_⟩ <;> rw [e] <;> assumption

private lemma compact_perturbation_bound (hG : weight_bound_properties) (hF : hermitian_metric_and_integral_formula) {C : kahler_pair N n} {δ : ℝ}
    {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {S : Set (complex_vector_main_multivariable_approximation N)} (hSC : S ⊆ C.matrix_factorization_consequence) (hS : IsCompact S)
    (h : ∀ y ∈ S, C.good_frame_exists δ φ y) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.matrix_factorization_consequence → ∀ ψ, φ y - η ≤ ψ y →
      (∀ V, C.busemann_retraction_structure y V → quadratic_defect ψ y V ≤ quadratic_defect φ y V + η * normalized_schur_complement y V) → C.good_frame_exists δ ψ y := by
  obtain ⟨η, hη, aeval_homogeneous_scaling_independence_valuation⟩ := uniform_eta_from_compact hG hF hφ hS (eta_open_set_isOpen n)
    (eta_open_set_antitone n) (fun y hy => local_eta_bound_exists (hSC hy) (h y hy))
  refine ⟨η, hη, ?_⟩
  filter_upwards [aeval_homogeneous_scaling_independence_valuation] with y hy h_c_exists_2 ψ hψ h_main_hypothesis
  obtain ⟨c, hc, h1, h2⟩ := hy h_c_exists_2
  have schur_complement_nonneg : ∀ j, 0 ≤ normalized_schur_complement y (eval_polynomial_family C.field y (c j)) := fun j =>
    ((hG N 0).2 y h_c_exists_2.1).2 (eval_polynomial_family C.field y (c j)) |>.2.1
  have hj : ∀ j, C.eval_2 δ ψ y (eval_polynomial_family C.field y (c j)) ≤
      C.eval_2 δ φ y (eval_polynomial_family C.field y (c j)) + η * normalized_schur_complement y (eval_polynomial_family C.field y (c j)) := by
    intro j
    have := h_main_hypothesis (eval_polynomial_family C.field y (c j)) ((C.fibre y h_c_exists_2).1 (c j))
    simp only [kahler_pair.eval_2]; linarith
  have hsum : ∑ j, C.eval_2 δ ψ y (eval_polynomial_family C.field y (c j)) ≤ ∑ j, C.eval_2 δ φ y (eval_polynomial_family C.field y (c j)) +
      η * |∑ j, normalized_schur_complement y (eval_polynomial_family C.field y (c j))| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => schur_complement_nonneg j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  have hpos : 0 < squared_norm_vector y ^ ((n + 1) * (C.k + 1)) := pow_pos (norm_pos_on_sphere h_c_exists_2.1) _
  refine ⟨c, hc, lt_of_le_of_lt hsum h1, ?_⟩
  have h2' : Real.exp (η - φ y) * squared_norm_vector y ^ ((n + 1) * (C.k + 1)) < quadratic_form_entry (C.eval_variable_type y c) := by
    have := h2; simp only [diophantine_approximation_tuple] at this; rwa [lt_div_iff₀ hpos] at this
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hpos.le) h2'

theorem main_theorem_55 : gram_determinant := by
  intro hG hC hP hF N n C δ hn
  refine ⟨exists_constant_witness hG hC hP hF δ hn, fun φ hφ => property_stable_under_perturbation hG hC hF hφ,
    fun φ hφ y hy => ⟨fun a ha h => property_scaling_invariant_cone_bound_implication_chain hG hC hF hφ hy ha h,
      property_from_nonmembership hG hP hF hφ hn hy, fun V hV hneg => property_from_negative_value hG hP hF hφ hn hy hV hneg⟩,
    fun φ hφ S hSC hS h => compact_perturbation_bound hG hF hφ hSC hS h⟩

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain
