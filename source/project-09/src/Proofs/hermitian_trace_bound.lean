import Proofs.viscosity_solution_equiv
import Proofs.density_matrix_constructions
import Proofs.hermitian_quadratic_forms_2
import Proofs.psd_determinant_bounds
import Proofs.hermitian_polynomial_selection
import Proofs.sesquilinear_form_symmetry
import Proofs.hermitian_posdef_continuity

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.density_matrix_constructions

namespace bounded_height_framework.main_multivariable_approximation

open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.hermitian_quadratic_form_identities
open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.psd_matrix_determinant_bounds
open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.hermitian_polynomial_selection
open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.sesquilinear_form_identities
open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.hermitian_posdef_continuity

private def matrix_trace_bound_condition {N R : ℕ} (n : ℕ) (H : complex_vector_main_multivariable_approximation N → Fin N → Fin N → ℂ)
    (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (φ : complex_vector_main_multivariable_approximation N → ℝ) (y : complex_vector_main_multivariable_approximation N)
    (c : Matrix (Fin R) (Fin R) ℂ) : Prop :=
  (∃ m > 0, ∀ x : complex_vector_main_multivariable_approximation R, m * squared_norm_sum_main_multivariable_approximation x ≤ (star x ⬝ᵥ c *ᵥ x).re) ∧
  (Matrix.of (H y) * density_matrix_from_vectors (fun i l => MvPolynomial.eval y (σ i l)) c).trace.re < n ∧
  Real.exp (-φ y) <
    normalized_submatrix_determinant_sum n (complement_matrix_density_matrix_constructions y * density_matrix_from_vectors (fun i l => MvPolynomial.eval y (σ i l)) c * complement_matrix_density_matrix_constructions y)

private theorem matrix_sum_decomposition_additive {N R : ℕ} (s : Fin R → complex_vector_main_multivariable_approximation N) (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) :
    density_matrix_from_vectors s (c₁ + c₂) = density_matrix_from_vectors s c₁ + density_matrix_from_vectors s c₂ := by
  simp only [density_matrix_from_vectors, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

private theorem matrix_sum_decomposition_smul {N R : ℕ} (s : Fin R → complex_vector_main_multivariable_approximation N) (t : ℝ) (c : Matrix (Fin R) (Fin R) ℂ) :
    density_matrix_from_vectors s (t • c) = t • density_matrix_from_vectors s c := by
  simp only [density_matrix_from_vectors, Matrix.smul_apply, Finset.smul_sum, smul_assoc]

private theorem quadratic_form_conjTranspose_eq_norm_sq {k R : ℕ} (S : Matrix (Fin k) (Fin R) ℂ) (w : complex_vector_main_multivariable_approximation R) :
    product_upper_set (Sᴴ * S) w = squared_norm_sum_main_multivariable_approximation (S *ᵥ w) := by
  unfold product_upper_set squared_norm_sum_main_multivariable_approximation
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem real_scalar_mul_hermitian {R : ℕ} {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) (t : ℝ) :
    (t • c).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hc.eq, star_trivial]

private theorem quadratic_form_linear_combination_main_multivariable_approximation {R : ℕ} (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) (x : complex_vector_main_multivariable_approximation R) :
    (star x ⬝ᵥ (a • c₁ + b • c₂) *ᵥ x).re = a * (star x ⬝ᵥ c₁ *ᵥ x).re + b * (star x ⬝ᵥ c₂ *ᵥ x).re := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]

private theorem trace_real_part_linear_combination {N R : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (s : Fin R → complex_vector_main_multivariable_approximation N)
    (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) :
    (A * density_matrix_from_vectors s (a • c₁ + b • c₂)).trace.re = a * (A * density_matrix_from_vectors s c₁).trace.re + b * (A * density_matrix_from_vectors s c₂).trace.re := by
  rw [matrix_sum_decomposition_additive, matrix_sum_decomposition_smul, matrix_sum_decomposition_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul]


theorem prop_i_from_weight_and_hermitian_hypotheses : hermitian_matrix_identities := by
  intro h_weight_bound_3 h_regularization height_with_unity_prepended N n C δ φ hsup
  obtain ⟨h_compact, ⟨R, e, σ, hhom, h_deformation⟩, existence_special_eigenvector⟩ := h_regularization N n C.toCone
  obtain ⟨⟨H, h_continuous_on, hH⟩, ⟨index_three, corollary_Q⟩, -, -⟩ := height_with_unity_prepended N n C δ φ hsup.1
  set S : Set (complex_vector_main_multivariable_approximation N) := {y ∈ C.cone_set | squared_norm_sum_main_multivariable_approximation y = 1} with h_s_def_3
  set s : complex_vector_main_multivariable_approximation N → Fin R → complex_vector_main_multivariable_approximation N := fun y i l => MvPolynomial.eval y (σ i l) with h_sigma_over_sqrt_m
  have h_busemann_retraction_3 : ∀ y ∈ C.cone_set, ∀ i, C.busemann_retraction_structure y (s y i) := fun y hy i =>
    (h_deformation y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have h_elimination_bound : ∀ y ∈ C.cone_set, Matrix.of (H y) *ᵥ y = 0 := by
    intro y hy
    refine hermitian_eigenvalue_implies_eigenvector ((hH y hy).1) fun V a => ?_
    have := ((corollary_Q y hy).2 V).2.2 1 a one_ne_zero
    rw [one_smul, one_smul, (hH y hy).2, (hH y hy).2] at this
    exact this
  have hconv : ∀ y ∈ S, Convex ℝ {c | c.IsHermitian ∧ matrix_trace_bound_condition n H σ φ y c} := by
    rintro y ⟨hy, hy1⟩ c₁ ⟨hh₁, ⟨m₁, hm₁, h_coeff_eq_5⟩, hΦ₁, h_equiv_2⟩ c₂ ⟨hh₂, ⟨m₂, hm₂, h_m2_exists⟩, hΦ₂, proof_x⟩ a b ha hb hab
    obtain ⟨V, hV⟩ := (existence_special_eigenvector y hy).2.1
    have h_in_span : ∀ i, s y i ∈ Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → complex_vector_main_multivariable_approximation N)) :=
      fun i => (existence_special_eigenvector y hy).2.2.1 _ hV _ (h_busemann_retraction_3 y hy i)
    obtain ⟨U, M, conjunction_of_hyp⟩ := outer_product_congruence_decomposition hy1 h_in_span
    refine ⟨(real_scalar_mul_hermitian hh₁ a).add (real_scalar_mul_hermitian hh₂ b), ⟨a * m₁ + b * m₂, ?_, fun x => ?_⟩, ?_, ?_⟩
    · rcases ha.lt_or_eq with ha' | ha'
      · positivity
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hm₂
    · rw [quadratic_form_linear_combination_main_multivariable_approximation]
      nlinarith [mul_le_mul_of_nonneg_left (h_coeff_eq_5 x) ha, mul_le_mul_of_nonneg_left (h_m2_exists x) hb]
    · show (Matrix.of (H y) * density_matrix_from_vectors (s y) (a • c₁ + b • c₂)).trace.re < n
      rw [trace_real_part_linear_combination]
      have h1 : a * (Matrix.of (H y) * density_matrix_from_vectors (s y) c₁).trace.re ≤ a * n := mul_le_mul_of_nonneg_left hΦ₁.le ha
      have h2 : b * (Matrix.of (H y) * density_matrix_from_vectors (s y) c₂).trace.re ≤ b * n := mul_le_mul_of_nonneg_left hΦ₂.le hb
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith [mul_lt_mul_of_pos_left hΦ₁ ha']
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hΦ₂
    · have hX : ∀ c : Matrix (Fin R) (Fin R) ℂ, c.IsHermitian → (∃ m > 0, ∀ x : complex_vector_main_multivariable_approximation R,
          m * squared_norm_sum_main_multivariable_approximation x ≤ (star x ⬝ᵥ c *ᵥ x).re) → (Mᴴ * cᵀ * M).PosSemidef := by
        rintro c hc ⟨m, hm, h_mem_6⟩
        exact (hermitian_lower_bound_implies_posdef hc hm h_mem_6).posSemidef.transpose.conjTranspose_mul_mul_same M
      have h_pos_semidef_matrix : ∀ c : Matrix (Fin R) (Fin R) ℂ, (Mᴴ * cᵀ * M).PosSemidef →
          normalized_submatrix_determinant_sum n (complement_matrix_density_matrix_constructions y * density_matrix_from_vectors (s y) c * complement_matrix_density_matrix_constructions y) =
            (Mᴴ * cᵀ * M).det.re * inner_product_of_up_maps_formula (N := N) (fun a l => U l a) := fun c hc => by
        rw [conjunction_of_hyp c, det_U_X_U_hermitian_formula h_weight_bound_3 U hc]
      have hP₁ := hX c₁ hh₁ ⟨m₁, hm₁, h_coeff_eq_5⟩
      have hP₂ := hX c₂ hh₂ ⟨m₂, hm₂, h_m2_exists⟩
      have h_rewritten := h_pos_semidef_matrix c₁ hP₁ ▸ h_equiv_2
      have hrewritten := h_pos_semidef_matrix c₂ hP₂ ▸ proof_x
      have h_det_eq_4 : 0 ≤ (Mᴴ * c₁ᵀ * M).det.re := by
        have := hP₁.det_nonneg
        exact (Complex.nonneg_iff.1 this).1
      have hg : 0 < inner_product_of_up_maps_formula (N := N) (fun a l => U l a) := by
        by_contra hg
        push Not at hg
        have := mul_nonpos_of_nonneg_of_nonpos h_det_eq_4 hg
        linarith [Real.exp_pos (-φ y)]
      have hsum : Mᴴ * (a • c₁ + b • c₂)ᵀ * M = ∑ i : Fin 2, ![a, b] i • ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M] i := by
        simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul]
      have hlt := det_of_convex_combo_psd_strict (n := n) Finset.univ ![a, b] ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M]
        (fun i _ => by fin_cases i <;> simp [ha, hb]) (by simp [hab])
        (fun i _ => by fin_cases i <;> simp [hP₁, hP₂]) (div_pos (Real.exp_pos (-φ y)) hg)
        (fun i _ => by
          fin_cases i
          · simpa using (div_lt_iff₀ hg).2 h_rewritten
          · simpa using (div_lt_iff₀ hg).2 hrewritten)
      have pos_semidef_sum : (Mᴴ * (a • c₁ + b • c₂)ᵀ * M).PosSemidef := hsum ▸ by
        simpa using (hP₁.smul ha).add (hP₂.smul hb)
      show Real.exp (-φ y) < normalized_submatrix_determinant_sum n (complement_matrix_density_matrix_constructions y * density_matrix_from_vectors (s y) (a • c₁ + b • c₂) * complement_matrix_density_matrix_constructions y)
      rw [h_pos_semidef_matrix _ pos_semidef_sum, hsum]
      exact (div_lt_iff₀ hg).1 hlt
  have hopen : ∀ y ∈ S, ∀ c, matrix_trace_bound_condition n H σ φ y c →
      ∀ᶠ p in 𝓝 (y, c), p.1 ∈ S → matrix_trace_bound_condition n H σ φ p.1 p.2 := by
    rintro y ⟨hy, hy1⟩ c ⟨⟨m, hm, h_mem_6⟩, hΦ, hΓ⟩
    have eval2_homogeneous_scaling_compatible_embedding_lifting : Continuous fun p : complex_vector_main_multivariable_approximation N × Matrix (Fin R) (Fin R) ℂ => s p.1 :=
      continuous_pi fun i => continuous_pi fun l => (MvPolynomial.continuous_eval (σ i l)).comp continuous_fst
    have hF : Continuous fun p : complex_vector_main_multivariable_approximation N × Matrix (Fin R) (Fin R) ℂ => density_matrix_from_vectors (s p.1) p.2 :=
      continuous_pair_map.comp (eval2_homogeneous_scaling_compatible_embedding_lifting.prodMk continuous_snd)
    have hT : ∀ p ∈ {p : complex_vector_main_multivariable_approximation N × Matrix (Fin R) (Fin R) ℂ | p.1 ∈ S}, p.1 ∈ C.cone_set := fun p hp => hp.1
    have split_factor : ContinuousWithinAt (fun p : complex_vector_main_multivariable_approximation N × Matrix (Fin R) (Fin R) ℂ => Matrix.of (H p.1))
        {p | p.1 ∈ S} (y, c) :=
      ContinuousWithinAt.comp (f := Prod.fst) (x := (y, c)) (h_continuous_on y hy) continuous_fst.continuousWithinAt hT
    have h_continuous_12 : Continuous fun q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        (q.1 * q.2).trace.re :=
      Complex.continuous_re.comp ((continuous_fst.matrix_mul continuous_snd).matrix_trace)
    have continuous_within_at : ContinuousWithinAt (fun p : complex_vector_main_multivariable_approximation N × Matrix (Fin R) (Fin R) ℂ =>
        (Matrix.of (H p.1) * density_matrix_from_vectors (s p.1) p.2).trace.re) {p | p.1 ∈ S} (y, c) :=
      ContinuousAt.comp_continuousWithinAt (x := (y, c))
        (f := fun p : complex_vector_main_multivariable_approximation N × Matrix (Fin R) (Fin R) ℂ =>
          ((Matrix.of (H p.1) : Matrix (Fin N) (Fin N) ℂ), density_matrix_from_vectors (s p.1) p.2))
        h_continuous_12.continuousAt (split_factor.prodMk hF.continuousWithinAt)
    have hφw : ContinuousWithinAt (fun p : complex_vector_main_multivariable_approximation N × Matrix (Fin R) (Fin R) ℂ => Real.exp (-φ p.1))
        {p | p.1 ∈ S} (y, c) := by
      have : ContinuousWithinAt φ C.cone_set y :=
        (hsup.1.1.continuousOn.mono fun z hz => hz.1) y hy
      exact (this.comp continuous_fst.continuousWithinAt hT).neg.rexp
    have h_continuous_map : Continuous fun p : complex_vector_main_multivariable_approximation N × Matrix (Fin R) (Fin R) ℂ =>
        normalized_submatrix_determinant_sum n (complement_matrix_density_matrix_constructions p.1 * density_matrix_from_vectors (s p.1) p.2 * complement_matrix_density_matrix_constructions p.1) :=
      continuous_some_map.comp
        (((continuous_another_map.comp continuous_fst).matrix_mul hF).matrix_mul (continuous_another_map.comp continuous_fst))
    have h1 : ∀ᶠ p in 𝓝[{p : complex_vector_main_multivariable_approximation N × Matrix (Fin R) (Fin R) ℂ | p.1 ∈ S}] (y, c),
        (Matrix.of (H p.1) * density_matrix_from_vectors (s p.1) p.2).trace.re < n :=
      continuous_within_at.eventually_lt continuousWithinAt_const hΦ
    have h2 : ∀ᶠ p in 𝓝[{p : complex_vector_main_multivariable_approximation N × Matrix (Fin R) (Fin R) ℂ | p.1 ∈ S}] (y, c),
        Real.exp (-φ p.1) < normalized_submatrix_determinant_sum n (complement_matrix_density_matrix_constructions p.1 * density_matrix_from_vectors (s p.1) p.2 * complement_matrix_density_matrix_constructions p.1) :=
      hφw.eventually_lt h_continuous_map.continuousWithinAt hΓ
    have h3 := (continuous_snd.tendsto (y, c)).eventually (posdef_persists_nearby_hermitian_posdef_continuity hm h_mem_6)
    have h12 := eventually_nhdsWithin_iff.1 (h1.and h2)
    filter_upwards [h12, h3] with p hp hp3 hpS
    exact ⟨⟨m / 2, by positivity, hp3⟩, (hp hpS).1, (hp hpS).2⟩
  have kernel_nonzero : ∀ y ∈ S, ∃ c, c.IsHermitian ∧ matrix_trace_bound_condition n H σ φ y c := by
    rintro y ⟨hy, hy1⟩
    obtain ⟨V, hV, h_sup_property, h_sup_witness⟩ := hsup.2 y hy
    have hVs : ∀ j, V j ∈ Submodule.span ℂ (Set.range (s y)) := fun j =>
      (h_deformation y hy (V j)).1 (by simpa using hV.2.1 j.succ)
    choose Sc hSc using fun j => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hVs j)
    set S' : Matrix (Fin n) (Fin R) ℂ := Matrix.of Sc
    have hξ : ∀ ξ : complex_vector_main_multivariable_approximation N, ξ ⬝ᵥ y = 0 → squared_norm_sum_main_multivariable_approximation (fun j => ξ ⬝ᵥ V j) = product_upper_set (S'ᴴ * S') fun i => ξ ⬝ᵥ s y i := by
      intro ξ _
      rw [quadratic_form_conjTranspose_eq_norm_sq]
      congr 1
      funext j
      rw [← hSc j, dotProduct_sum]
      simp only [Matrix.mulVec, dotProduct, S', Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have h_hermitian_conj_mul : (S'ᴴ * S').IsHermitian := Matrix.isHermitian_conjTranspose_mul_self S'
    have phi_zero := hermitian_quadratic_form_identity hy1 (hH y hy).1 (h_elimination_bound y hy) h_hermitian_conj_mul hξ
    have h_conj_product := cons_equals_conjugated_product h_weight_bound_3 hy1 h_hermitian_conj_mul hξ
    simp only [(hH y hy).2] at h_sup_property
    rw [phi_zero] at h_sup_property
    rw [hy1, one_pow, mul_one, h_conj_product] at h_sup_witness
    have hcont : Continuous fun t : ℝ => S'ᴴ * S' + t • (1 : Matrix (Fin R) (Fin R) ℂ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h_trace_lt_n : ∀ᶠ t in 𝓝 (0 : ℝ), (Matrix.of (H y) * density_matrix_from_vectors (s y) (S'ᴴ * S' + t • 1)).trace.re < n := by
      have : Continuous fun t : ℝ => (Matrix.of (H y) * density_matrix_from_vectors (s y) (S'ᴴ * S' + t • 1)).trace.re :=
        Complex.continuous_re.comp ((continuous_const.matrix_mul
          (continuous_pair_map.comp (continuous_const.prodMk hcont))).matrix_trace)
      exact this.continuousAt.eventually_lt continuousAt_const (by simpa using h_sup_property)
    have h_exp_bound_4 : ∀ᶠ t in 𝓝 (0 : ℝ), Real.exp (-φ y) <
        normalized_submatrix_determinant_sum n (complement_matrix_density_matrix_constructions y * density_matrix_from_vectors (s y) (S'ᴴ * S' + t • 1) * complement_matrix_density_matrix_constructions y) := by
      have : Continuous fun t : ℝ => normalized_submatrix_determinant_sum n (complement_matrix_density_matrix_constructions y * density_matrix_from_vectors (s y) (S'ᴴ * S' + t • 1) *
          complement_matrix_density_matrix_constructions y) :=
        continuous_some_map.comp ((continuous_const.matrix_mul
          (continuous_pair_map.comp (continuous_const.prodMk hcont))).matrix_mul continuous_const)
      exact continuousAt_const.eventually_lt this.continuousAt (by simpa using h_sup_witness)
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), _ := nhdsWithin_le_nhds (h_trace_lt_n.and h_exp_bound_4)
    obtain ⟨t, ⟨t_exists_2, second_pair_component⟩, ht⟩ := (homogeneous_form_eval_diophantine_approximation_main_2.and self_mem_nhdsWithin).exists
    refine ⟨S'ᴴ * S' + t • 1, h_hermitian_conj_mul.add (real_scalar_mul_hermitian Matrix.isHermitian_one t), ⟨t, ht, fun x => ?_⟩, t_exists_2, second_pair_component⟩
    have := quadratic_form_conjTranspose_eq_norm_sq S' x
    unfold product_upper_set at this
    have hx : 0 ≤ squared_norm_sum_main_multivariable_approximation (S' *ᵥ x) := Finset.sum_nonneg fun _ _ => by positivity
    have hxx : (star x ⬝ᵥ x).re = squared_norm_sum_main_multivariable_approximation x := by
      simp only [squared_norm_sum_main_multivariable_approximation, dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re,
      Complex.smul_re, smul_eq_mul, hxx]
    linarith
  have trace_bound_condition : ∀ y ∈ S, ∀ c, matrix_trace_bound_condition n H σ φ y c → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S →
      matrix_trace_bound_condition n H σ φ (a • y) c := by
    rintro y ⟨hy, hy1⟩ c ⟨h_mem_6, hΦ, hΓ⟩ a ha ⟨hay, -⟩
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    have hsa : s (a • y) = fun i => a ^ e • s y i := by
      funext i l
      simp [s, homogeneous_poly_scaling_gaussian_integral_polynomial (hhom i l) a y, smul_eq_mul]
    have hae : ‖a ^ e‖ = 1 := by rw [norm_pow, ha, one_pow]
    have h_analytic_on_nhd : Matrix.of (H (a • y)) = Matrix.of (H y) := by
      refine hermitian_matrix_determined_by_quadratic_form_sesquilinear_form_identities (hH _ hay).1 (hH y hy).1 fun V => ?_
      rw [← (hH _ hay).2, ← (hH y hy).2]
      have := ((corollary_Q y hy).2 (a⁻¹ • V)).2.2 a 0 ha0
      rw [zero_smul, add_zero, smul_smul, mul_inv_cancel₀ ha0, one_smul] at this
      rw [this, (hH y hy).2, (hH y hy).2, hermitian_form_scalar_mul, norm_inv, ha, inv_one, one_pow, one_mul]
    have hφa : φ (a • y) = φ y := hsup.1.2 a y ha0
    refine ⟨h_mem_6, ?_, ?_⟩
    · show (Matrix.of (H (a • y)) * density_matrix_from_vectors (s (a • y)) c).trace.re < n
      rw [h_analytic_on_nhd, hsa, bilinear_form_unit_scalar_invariance _ _ hae]
      exact hΦ
    · show Real.exp (-φ (a • y)) < normalized_submatrix_determinant_sum n (complement_matrix_density_matrix_constructions (a • y) * density_matrix_from_vectors (s (a • y)) c * complement_matrix_density_matrix_constructions (a • y))
      rw [hφa, hsa, bilinear_form_unit_scalar_invariance _ _ hae, sesquilinear_form_unit_scalar_invariance _ ha]
      exact hΓ
  obtain ⟨c, hc⟩ := polynomial_hermitian_selection_theorem h_compact (fun y hy => hy.2) _ hconv hopen kernel_nonzero trace_bound_condition
  refine ⟨R, e, σ, c, hhom, fun y hy hy1 => ?_⟩
  have hyS : y ∈ S := ⟨hy, hy1⟩
  obtain ⟨h_hermitian_conj_mul, ⟨m, hm, h_mem_6⟩, hΦ, hΓ⟩ := hc y hyS
  refine ⟨h_busemann_retraction_3 y hy, fun V hV => (h_deformation y hy V).1 hV, hermitian_lower_bound_implies_posdef h_hermitian_conj_mul hm h_mem_6, fun b _ hξ => ⟨?_, ?_⟩⟩
  · have := hermitian_quadratic_form_identity hy1 (hH y hy).1 (h_elimination_bound y hy) h_hermitian_conj_mul hξ
    simp only [(hH y hy).2]
    rw [this]
    exact hΦ.le
  · rw [cons_equals_conjugated_product h_weight_bound_3 hy1 h_hermitian_conj_mul hξ]
    exact hΓ.le

end bounded_height_framework.main_multivariable_approximation
