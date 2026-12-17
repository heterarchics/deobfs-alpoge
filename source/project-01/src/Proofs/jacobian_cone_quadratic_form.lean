import Proofs.viscosity_solution_equiv
import Proofs.jacobian_matrix_chain_rule
import Proofs.flatten_wronskian
import Proofs.pseudo_inverse_span_projection

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace bounded_height_framework_2.main_multivariable_approximation

open smooth_approximation_tools_2.matrix_polynomial_tools.jacobian_polynomial_evaluation smooth_approximation_tools_2.matrix_polynomial_tools.wronskian_determinant_ratio
  smooth_approximation_tools_2.matrix_polynomial_tools.pseudo_inverse_gram_schmidt MvPolynomial

variable {N n R : ℕ}

private def field (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (i : Fin R) (y : complex_vector_main_multivariable_approximation N) : complex_vector_main_multivariable_approximation N :=
  fun l => eval y (σ i l)

private def minor_determinant_matrix (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Fin (Fintype.card (Fin (n + 1) → Fin N)) → MvPolynomial (Fin N) ℂ :=
  fun m => (Matrix.of fun a b => σ (μ a) ((Fintype.equivFin (Fin (n + 1) → Fin N)).symm m b)).det

private lemma eval_minor_determinant_eq_det_eval (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y : complex_vector_main_multivariable_approximation N) : (fun m => eval y (minor_determinant_matrix σ μ m)) = tangent_determinant (fun a => field σ (μ a) y) := by
  funext m
  simp only [minor_determinant_matrix, tangent_determinant, det_update_col_def, field]
  rw [RingHom.map_det]
  rfl

private def cone_quadratic_form (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) (y W : complex_vector_main_multivariable_approximation N) : ℝ :=
  normalized_schur_complement (tangent_determinant fun a => field σ (μ a) y) (det_ratio_def (minor_determinant_matrix σ μ) y *ᵥ W)

private def gram_matrix_product (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) (y : complex_vector_main_multivariable_approximation N) :
    Matrix (Fin N) (Fin N) ℂ :=
  (det_ratio_def (minor_determinant_matrix σ μ) y * pseudo_inverse_matrix (fun a => field σ (μ a) y))ᴴ *
    rank_one_correction_matrix (tangent_determinant fun a => field σ (μ a) y) *
      (det_ratio_def (minor_determinant_matrix σ μ) y * pseudo_inverse_matrix (fun a => field σ (μ a) y))

private lemma cone_quadratic_form_via_matrix (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y V : complex_vector_main_multivariable_approximation N) : star V ⬝ᵥ gram_matrix_product σ μ y *ᵥ V =
      (cone_quadratic_form σ μ y (pseudo_inverse_matrix (fun a => field σ (μ a) y) *ᵥ V) : ℂ) := by
  rw [gram_matrix_product, conjugate_transpose_pullback_quadratic_form, rank_one_correction_quadratic_form_identity, cone_quadratic_form,
    ← mulVec_mulVec]

private lemma inner_product_scalar_mul (y V : complex_vector_main_multivariable_approximation N) (a : ℂ) : normalized_schur_complement y (a • V) = ‖a‖ ^ 2 * normalized_schur_complement y V := by
  simp only [normalized_schur_complement, squared_norm_vector, dotProduct_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  ring

private lemma cone_form_scalar_mul (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y W : complex_vector_main_multivariable_approximation N) (a : ℂ) : cone_quadratic_form σ μ y (a • W) = ‖a‖ ^ 2 * cone_quadratic_form σ μ y W := by
  rw [cone_quadratic_form, mulVec_smul, inner_product_scalar_mul, cone_quadratic_form]

private lemma cone_membership_scalar_closed {C : Cone N n} {y V : complex_vector_main_multivariable_approximation N} (h : C.busemann_retraction_structure y V) (a : ℂ) :
    C.busemann_retraction_structure y (a • V) := fun j => by rw [dotProduct_smul, h j, smul_zero]

section Cone

variable {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {μ ν : Fin (n + 1) → Fin R}

private lemma field_in_cone_span (hs : ∀ y ∈ C.matrix_factorization_consequence, ∀ V, C.busemann_retraction_structure y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) (i : Fin R) : C.busemann_retraction_structure y (field σ i y) :=
  (hs y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)

private lemma span_char_eq_submodule (hC : homogeneous_fiber_properties)
    (hs : ∀ y ∈ C.matrix_factorization_consequence, ∀ V, C.busemann_retraction_structure y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) (W : complex_vector_main_multivariable_approximation N) :
    W ∈ Submodule.span ℂ (Set.range fun a => field σ (μ a) y) ↔ C.busemann_retraction_structure y W := by
  refine ⟨fun hW => (hs y hy W).2 (Submodule.span_mono ?_ hW), fun hW =>
    ((hC N n C).2.2 y hy).2.2.1 _ ⟨hy, fun a => field_in_cone_span hs hy _, hμ⟩ W hW⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨μ a, rfl⟩

private lemma exists_linearly_independent_selection (hC : homogeneous_fiber_properties)
    (hs : ∀ y ∈ C.matrix_factorization_consequence, ∀ V, C.busemann_retraction_structure y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) : ∃ μ : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => field σ (μ a) y := by
  obtain ⟨-, ⟨V, hV⟩, h_local_var, -⟩ := (hC N n C).2.2 y hy
  have homogeneous_submodule_as_span : Submodule.span ℂ (Set.range fun i => field σ i y) =
      Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → complex_vector_main_multivariable_approximation N)) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
    · exact h_local_var _ hV _ (field_in_cone_span hs hy i)
    · exact (hs y hy _).1 (hV.2.1 i)
  obtain ⟨κ, a, ha, lin_indep_prop, hli⟩ := exists_linearIndependent' (K := ℂ) (fun i => field σ i y)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n + 1 := by
    have h1 := finrank_span_eq_card hli
    have h2 := finrank_span_eq_card hV.2.2
    rw [lin_indep_prop, homogeneous_submodule_as_span, h2] at h1
    simpa using h1.symm
  refine ⟨a ∘ (Fintype.equivFinOfCardEq hcard).symm, ?_⟩
  exact hli.comp _ (Fintype.equivFinOfCardEq hcard).symm.injective

private lemma field_matrix_continuous (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Continuous fun y => tangent_determinant fun a => field σ (μ a) y := by
  have : (fun y => tangent_determinant fun a => field σ (μ a) y) = fun y m => eval y (minor_determinant_matrix σ μ m) :=
    funext fun y => (eval_minor_determinant_eq_det_eval σ μ y).symm
  rw [this]
  exact continuous_pi fun m => MvPolynomial.continuous_eval _

private lemma eventually_valid_after_up (hG : weight_bound_properties) {y : complex_vector_main_multivariable_approximation N} (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) :
    ∀ᶠ x in 𝓝 y, LinearIndependent ℂ fun a => field σ (μ a) x :=
  ((field_matrix_continuous σ μ).continuousAt.eventually_ne ((flatten_ne_zero_iff_linear_independent hG _).2 hμ)).mono
    fun _ hx => (flatten_ne_zero_iff_linear_independent hG _).1 hx

private lemma deriv_in_tangent_cone {X : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ} (hX : DifferentiableAt ℂ X z)
    (h_cone_admissibility : ∀ᶠ t in 𝓝 z, X t ∈ C.matrix_factorization_consequence) : C.busemann_retraction_structure (X z) (deriv X z) := by
  intro j
  have h1 := hasDerivAt_eval_mvPolynomial (C.eqn j) hX.hasDerivAt
  have h2 : (fun s => eval (X s) (C.eqn j)) =ᶠ[𝓝 z] fun _ => 0 := h_cone_admissibility.mono fun t ht => ht.2 j
  rw [← h1.deriv, h2.deriv_eq]
  simp

private lemma eventually_frame_linear_independent (hG : weight_bound_properties)
    (hs : ∀ y ∈ C.matrix_factorization_consequence, ∀ V, C.busemann_retraction_structure y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {X : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ} (hX : ContinuousAt X z) (h_cone_admissibility : ∀ᶠ t in 𝓝 z, X t ∈ C.matrix_factorization_consequence)
    (hμ : LinearIndependent ℂ fun a => field σ (μ a) (X z)) :
    ∀ᶠ t in 𝓝 z, C.matrix_submodule_retraction (X t) (fun a => field σ (μ a) (X t)) := by
  filter_upwards [h_cone_admissibility, hX.tendsto.eventually (eventually_valid_after_up hG hμ)] with t ht ratio_le_sum_cross
  exact ⟨ht, fun a => field_in_cone_span hs ht _, ratio_le_sum_cross⟩

private lemma log_determinant_deriv_formula (hL : second_derivative_axioms) (hG : weight_bound_properties) (hC : homogeneous_fiber_properties)
    (hs : ∀ y ∈ C.matrix_factorization_consequence, ∀ V, C.busemann_retraction_structure y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {X : ℂ → complex_vector_main_multivariable_approximation N} {B : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation N} {z : ℂ} (hX : AnalyticAt ℂ X z) (hB : AnalyticAt ℂ B z)
    (hF : ∀ᶠ t in 𝓝 z, C.matrix_submodule_retraction (X t) (B t)) (hμ : LinearIndependent ℂ fun a => field σ (μ a) (X z)) :
    quadratic_defect (fun t => Real.log (quadratic_form_entry (B t))) z 1 = cone_quadratic_form σ μ (X z) (deriv X z) := by
  have hB' : AnalyticAt ℂ (fun t a => field σ (μ a) (X t)) z :=
    analytic_eval_polynomial_family (fun a l => σ (μ a) l) hX
  have h_deformation : ∀ᶠ t in 𝓝 z, ∀ a, field σ (μ a) (X t) ∈ Submodule.span ℂ (Set.range (B t)) :=
    hF.mono fun t ht a => ((hC N n C).2.2 (X t) ht.1).2.2.1 (B t) ht _ (field_in_cone_span hs ht.1 _)
  rw [log_derivative_equals_wronskian_ratio hL hG hB hF.self_of_nhds.2.2,
    wronskian_ratio_invariant_under_change_of_basis hG hB hB' hF.self_of_nhds.2.2 hμ h_deformation]
  have : (fun t => tangent_determinant fun a => field σ (μ a) (X t)) = fun t m => eval (X t) (minor_determinant_matrix σ μ m) :=
    funext fun t => (eval_minor_determinant_eq_det_eval σ μ (X t)).symm
  rw [this, (chain_rule_jacobian_matrix (minor_determinant_matrix σ μ) hX.differentiableAt.hasDerivAt).deriv]
  rfl

private lemma exists_analytic_curve_in_cone (hC : homogeneous_fiber_properties) {y W : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) (hW : C.busemann_retraction_structure y W) :
    ∃ X : ℂ → complex_vector_main_multivariable_approximation N, AnalyticAt ℂ X 0 ∧ X 0 = y ∧ deriv X 0 = W ∧ ∀ᶠ t in 𝓝 0, X t ∈ C.matrix_factorization_consequence := by
  obtain ⟨-, ⟨V, hV⟩, h_local_var, h_eval_product, -⟩ := (hC N n C).2.2 y hy
  obtain ⟨χ, h_chi_3, h_sum_eq_6, character_property⟩ := h_eval_product V hV
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h_local_var _ hV W hW)
  set b : complex_vector_main_multivariable_approximation n := fun j => c j.succ
  have h_embed_exists : χ 0 = y := by simpa [analytic_jacobian_extension] using congrFun h_sum_eq_6 0
  have hb : b = ∑ j, b j • pigeonhole_large_coordinate j := by
    ext i
    simp [pigeonhole_large_coordinate, Pi.single_apply]
  have fderiv_of_smooth_map_differentiable : fderiv ℂ χ 0 b = ∑ j, c j.succ • V j := by
    conv_lhs => rw [hb]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simpa [analytic_jacobian_extension] using congrFun h_sum_eq_6 j.succ
  have h1 : HasDerivAt (fun t : ℂ => 1 + t * c 0) (c 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (c 0)).const_add 1
  have h2 : HasDerivAt (fun t : ℂ => t • b) ((1 : ℂ) • b) 0 := (hasDerivAt_id (0 : ℂ)).smul_const b
  have h3 : HasDerivAt (fun t : ℂ => χ (t • b)) (fderiv ℂ χ 0 ((1 : ℂ) • b)) 0 :=
    h_chi_3.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)
  have ht : Tendsto (fun t : ℂ => t • b) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun t : ℂ => t • b := by fun_prop
    simpa using hcont.tendsto 0
  have kernel_nonzero : ∀ᶠ t in 𝓝 (0 : ℂ), 1 + t * c 0 ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp)
  refine ⟨fun t => (1 + t * c 0) • χ (t • b), ?_, by simp [h_embed_exists], ?_, ?_⟩
  · exact (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).smul
      (h_chi_3.comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp))
  · have h4 : HasDerivAt (fun t : ℂ => (1 + t * c 0) • χ (t • b)) _ 0 := h1.smul h3
    rw [h4.deriv, ← hc, Fin.sum_univ_succ]
    simp [h_embed_exists, fderiv_of_smooth_map_differentiable, b, add_comm]
  · filter_upwards [ht.eventually character_property, kernel_nonzero] with t h1 h2
    exact (((hC N n C).2.2 _ h1.1).1 _ h2).1

private lemma connection_form_independent_of_frame (hL : second_derivative_axioms) (hG : weight_bound_properties) (hC : homogeneous_fiber_properties)
    (hs : ∀ y ∈ C.matrix_factorization_consequence, ∀ V, C.busemann_retraction_structure y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y W : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y)
    (hν : LinearIndependent ℂ fun a => field σ (ν a) y) (hW : C.busemann_retraction_structure y W) :
    cone_quadratic_form σ μ y W = cone_quadratic_form σ ν y W := by
  obtain ⟨X, hX, h_log_height_nonneg_4, h_deriv_continuous_2, h_pow_bound_13⟩ := exists_analytic_curve_in_cone hC hy hW
  subst h_log_height_nonneg_4 h_deriv_continuous_2
  have hF := eventually_frame_linear_independent hG hs hX.continuousAt h_pow_bound_13 hμ
  rw [← log_determinant_deriv_formula hL hG hC hs hX (analytic_eval_polynomial_family (fun a l => σ (μ a) l) hX) hF hμ,
    ← log_determinant_deriv_formula hL hG hC hs hX (analytic_eval_polynomial_family (fun a l => σ (μ a) l) hX) hF hν]

private lemma wronskian_scaling_invariance (hL : second_derivative_axioms) (hG : weight_bound_properties) (hC : homogeneous_fiber_properties)
    (hs : ∀ y ∈ C.matrix_factorization_consequence, ∀ V, C.busemann_retraction_structure y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y W : complex_vector_main_multivariable_approximation N} {c : ℂ} (hc : c ≠ 0) (hy : y ∈ C.matrix_factorization_consequence) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y)
    (hν : LinearIndependent ℂ fun a => field σ (ν a) (c • y)) (hW : C.busemann_retraction_structure y W) :
    cone_quadratic_form σ μ y W = cone_quadratic_form σ ν (c • y) (c • W) := by
  obtain ⟨X, hX, h_log_height_nonneg_4, h_deriv_continuous_2, h_pow_bound_13⟩ := exists_analytic_curve_in_cone hC hy hW
  subst h_log_height_nonneg_4 h_deriv_continuous_2
  have hF := eventually_frame_linear_independent hG hs hX.continuousAt h_pow_bound_13 hμ
  have hB := analytic_eval_polynomial_family (fun a l => σ (μ a) l) hX
  have hF' : ∀ᶠ t in 𝓝 0, C.matrix_submodule_retraction (c • X t) (fun a => field σ (μ a) (X t)) := by
    filter_upwards [hF] with t ht
    have h := ((hC N n C).2.2 (X t) ht.1).1 c hc
    exact ⟨h.1, fun a => h.2 _ (ht.2.1 a), ht.2.2⟩
  have c_le_x : AnalyticAt ℂ (fun t => c • X t) 0 := hX.const_smul (c := c)
  have e := log_determinant_deriv_formula (X := fun t => c • X t) (B := fun t a => field σ (μ a) (X t)) (μ := ν) hL hG hC hs
    c_le_x hB hF' hν
  rw [← deriv_const_smul c hX.differentiableAt]
  exact (log_determinant_deriv_formula (B := fun t a => field σ (μ a) (X t)) hL hG hC hs hX hB hF hμ).symm.trans e

private lemma wronskian_at_same_point_is_zero (hL : second_derivative_axioms) (hG : weight_bound_properties) (hC : homogeneous_fiber_properties)
    (hs : ∀ y ∈ C.matrix_factorization_consequence, ∀ V, C.busemann_retraction_structure y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) :
    cone_quadratic_form σ μ y y = 0 := by
  have kernel_nonzero : ∀ᶠ t in 𝓝 (0 : ℂ), 1 + t ≠ 0 := ContinuousAt.eventually_ne (by fun_prop) (by simp)
  have hF : ∀ᶠ t in 𝓝 (0 : ℂ), C.matrix_submodule_retraction ((1 + t) • y) (fun a => field σ (μ a) y) := by
    filter_upwards [kernel_nonzero] with t ht
    have h := ((hC N n C).2.2 y hy).1 _ ht
    exact ⟨h.1, fun a => h.2 _ (field_in_cone_span hs hy _), hμ⟩
  have hd : HasDerivAt (fun t : ℂ => (1 + t) • y) ((1 : ℂ) • y) 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_add 1).smul_const y
  have e := log_determinant_deriv_formula hL hG hC hs (X := fun t : ℂ => (1 + t) • y) (by fun_prop) analyticAt_const hF
    (by simpa using hμ)
  rw [hd.deriv] at e
  simpa [quadratic_defect] using e.symm

private lemma matrix_vec_in_cone (hC : homogeneous_fiber_properties)
    (hs : ∀ y ∈ C.matrix_factorization_consequence, ∀ V, C.busemann_retraction_structure y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) (V : complex_vector_main_multivariable_approximation N) :
    C.busemann_retraction_structure y (pseudo_inverse_matrix (fun a => field σ (μ a) y) *ᵥ V) :=
  (span_char_eq_submodule hC hs hy hμ _).1 (pseudo_inverse_projects_into_span _ V)

private lemma matrix_vec_idempotent (hC : homogeneous_fiber_properties)
    (hs : ∀ y ∈ C.matrix_factorization_consequence, ∀ V, C.busemann_retraction_structure y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y W : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) (hW : C.busemann_retraction_structure y W) :
    pseudo_inverse_matrix (fun a => field σ (μ a) y) *ᵥ W = W :=
  pseudo_inverse_fixes_span hμ ((span_char_eq_submodule hC hs hy hμ W).2 hW)

private lemma projection_determined_by_tangent_cone (hC : homogeneous_fiber_properties)
    (hs : ∀ y ∈ C.matrix_factorization_consequence, ∀ V, C.busemann_retraction_structure y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y y' : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) (hy' : y' ∈ C.matrix_factorization_consequence) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y)
    (hν : LinearIndependent ℂ fun a => field σ (ν a) y') (h : ∀ W, C.busemann_retraction_structure y W ↔ C.busemann_retraction_structure y' W) :
    pseudo_inverse_matrix (fun a => field σ (μ a) y) = pseudo_inverse_matrix (fun a => field σ (ν a) y') :=
  gram_schmidt_eq_of_same_span hμ hν (Submodule.ext fun W => by rw [span_char_eq_submodule hC hs hy hμ, span_char_eq_submodule hC hs hy' hν, h])

end Cone

open Classical in
private def gauss_norm (C : Cone N n) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N) :
    Matrix (Fin N) (Fin N) ℂ :=
  if h : y ∈ C.matrix_factorization_consequence ∧ ∃ μ : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => field σ (μ a) y then
    gram_matrix_product σ h.2.choose y else 0

private lemma transition_matrix_well_defined {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {μ : Fin (n + 1) → Fin R}
    (hL : second_derivative_axioms) (hG : weight_bound_properties) (hC : homogeneous_fiber_properties)
    (hs : ∀ y ∈ C.matrix_factorization_consequence, ∀ V, C.busemann_retraction_structure y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) :
    gauss_norm C σ y = gram_matrix_product σ μ y := by
  have h : y ∈ C.matrix_factorization_consequence ∧ ∃ μ : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => field σ (μ a) y := ⟨hy, μ, hμ⟩
  unfold gauss_norm
  split_ifs
  have hν := h.2.choose_spec
  apply matrix_eq_of_quadratic_forms_eq
  intro V
  rw [cone_quadratic_form_via_matrix, cone_quadratic_form_via_matrix, projection_determined_by_tangent_cone hC hs hy hy hν hμ fun _ => Iff.rfl,
    connection_form_independent_of_frame hL hG hC hs hy hν hμ (matrix_vec_in_cone hC hs hy hμ V)]

theorem main_result_from_implication_chain : matrix_polynomial_tools := by
  intro hL hG hC N n C
  obtain ⟨-, ⟨R, e, σ, -, hs⟩, -⟩ := hC N n C
  have upper_half_apply : ∀ M : Matrix (Fin N) (Fin N) ℂ, Matrix.of (M : Fin N → Fin N → ℂ) = M := fun _ => rfl
  refine ⟨gauss_norm C σ, ?_, ?_, ?_⟩
  · intro y₀ hy₀
    obtain ⟨μ, hμ⟩ := exists_linearly_independent_selection hC hs hy₀
    have heq : gauss_norm C σ =ᶠ[𝓝[C.matrix_factorization_consequence] y₀] gram_matrix_product σ μ := by
      filter_upwards [self_mem_nhdsWithin, (eventually_valid_after_up hG hμ).filter_mono nhdsWithin_le_nhds] with y hy ratio_le_sum_cross
      exact transition_matrix_well_defined hL hG hC hs hy ratio_le_sum_cross
    refine (ContinuousAt.continuousWithinAt ?_).congr_of_eventuallyEq heq (transition_matrix_well_defined hL hG hC hs hy₀ hμ)
    have hF : Continuous fun y => fun a => field σ (μ a) y :=
      continuous_pi fun a => continuous_pi fun l => MvPolynomial.continuous_eval _
    have hP := gram_schmidt_continuous hF.continuousAt hμ
    have left_kernel_of_one_minus_eps := (jacobian_matrix_continuous (minor_determinant_matrix σ μ)).continuousAt (x := y₀)
    have hQ : ContinuousAt (fun y => rank_one_correction_matrix (tangent_determinant fun a => field σ (μ a) y)) y₀ :=
      (rank_one_correction_continuous ((flatten_ne_zero_iff_linear_independent hG _).2 hμ)).comp
        (f := fun y => tangent_determinant fun a => field σ (μ a) y) (field_matrix_continuous σ μ).continuousAt
    unfold gram_matrix_product
    fun_prop
  · intro y hy
    obtain ⟨μ, hμ⟩ := exists_linearly_independent_selection hC hs hy
    have hK := transition_matrix_well_defined hL hG hC hs hy hμ
    have h_pos_semidef : (gram_matrix_product σ μ y).PosSemidef :=
      (rank_one_correction_is_pos_semi_def hG ((flatten_ne_zero_iff_linear_independent hG _).2 hμ)).conjTranspose_mul_mul_same _
    obtain ⟨ball_nonzero, ⟨V, hV⟩, -⟩ := (hC N n C).2.2 y hy
    refine ⟨by rw [hK]; exact h_pos_semidef, ?_, fun c hc => ?_⟩
    · have hyT : C.busemann_retraction_structure y y := by simpa using hV.2.1 0
      rw [hK, upper_half_apply, ← h_pos_semidef.dotProduct_mulVec_zero_iff, cone_quadratic_form_via_matrix,
        matrix_vec_idempotent hC hs hy              hμ hyT]
      simpa using wronskian_at_same_point_is_zero hL hG hC    hs hy hμ
    · obtain ⟨h_smul_eq_2, htan⟩ := ball_nonzero c hc
      obtain ⟨ν, hν⟩ := exists_linearly_independent_selection hC hs h_smul_eq_2
      have hiff : ∀ W, C.busemann_retraction_structure (c • y) W ↔ C.busemann_retraction_structure y W := fun W =>
        ⟨fun h => by simpa [smul_smul, inv_mul_cancel₀ hc] using ((hC N n C).2.2 _ h_smul_eq_2).1 c⁻¹ (inv_ne_zero hc) |>.2 W h,
          htan W⟩
      rw [hK, transition_matrix_well_defined hL hG hC hs h_smul_eq_2 hν]
      have hm : gram_matrix_product σ μ y = (‖c‖ ^ 2 : ℝ) • gram_matrix_product σ ν (c • y) := by
        apply matrix_eq_of_quadratic_forms_eq
        intro W
        rw [Matrix.smul_mulVec, dotProduct_smul, cone_quadratic_form_via_matrix, cone_quadratic_form_via_matrix,
          projection_determined_by_tangent_cone hC hs h_smul_eq_2 hy hν hμ hiff]
        have hT := matrix_vec_in_cone hC hs hy hμ W
        have key := wronskian_scaling_invariance hL hG hC hs hc hy hμ hν (cone_membership_scalar_closed hT c⁻¹)
        rw [smul_inv_smul₀ hc, cone_form_scalar_mul] at key
        rw [← key, Complex.real_smul, ← Complex.ofReal_mul, norm_inv, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), one_pow, one_mul]
      exact hm
  · intro X B z hX hB hF
    have hy := hF.self_of_nhds.1
    obtain ⟨μ, hμ⟩ := exists_linearly_independent_selection hC hs hy
    rw [product_upper_set, transition_matrix_well_defined hL hG hC hs hy hμ, upper_half_apply, cone_quadratic_form_via_matrix, Complex.ofReal_re,
      matrix_vec_idempotent hC hs hy hμ (deriv_in_tangent_cone hX.differentiableAt (hF.mono fun _ ht => ht.1))]
    exact log_determinant_deriv_formula hL hG hC hs hX hB hF hμ

end bounded_height_framework_2.main_multivariable_approximation
