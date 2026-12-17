import Proofs.cone_bound_implication_chain
import Proofs.jacobian_matrix_chain_rule
import Proofs.flatten_wronskian
import Proofs.pseudo_inverse_span_projection

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain

open smooth_approximation_tools_2.matrix_polynomial_tools.jacobian_polynomial_evaluation smooth_approximation_tools_2.matrix_polynomial_tools.wronskian_determinant_ratio
  smooth_approximation_tools_2.matrix_polynomial_tools.pseudo_inverse_gram_schmidt MvPolynomial

variable {N n R M : ℕ}

private def evaluate_multivariate_polynomials_at_point (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (i : Fin R) (y : complex_vector_main_multivariable_approximation N) : complex_vector_main_multivariable_approximation M :=
  fun l => eval y (σ i l)

private def minor_determinant_matrix (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Fin (Fintype.card (Fin (n + 1) → Fin M)) → MvPolynomial (Fin N) ℂ :=
  fun m => (Matrix.of fun a b => σ (μ a) ((Fintype.equivFin (Fin (n + 1) → Fin M)).symm m b)).det

private lemma eval_minor_determinant_eq_det_eval (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y : complex_vector_main_multivariable_approximation N) : (fun m => eval y (minor_determinant_matrix σ μ m)) = tangent_determinant (fun a => evaluate_multivariate_polynomials_at_point σ (μ a) y) := by
  funext m
  simp only [minor_determinant_matrix, tangent_determinant, det_update_col_def, evaluate_multivariate_polynomials_at_point]
  rw [RingHom.map_det]
  rfl

private lemma det_eval_continuous (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Continuous fun y => tangent_determinant fun a => evaluate_multivariate_polynomials_at_point σ (μ a) y := by
  have : (fun y => tangent_determinant fun a => evaluate_multivariate_polynomials_at_point σ (μ a) y) = fun y m => eval y (minor_determinant_matrix σ μ m) :=
    funext fun y => (eval_minor_determinant_eq_det_eval σ μ y).symm
  rw [this]
  exact continuous_pi fun m => MvPolynomial.continuous_eval _

private lemma linear_indep_eventually (hG : weight_bound_properties) {σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ}
    {μ : Fin (n + 1) → Fin R} {y : complex_vector_main_multivariable_approximation N} (hμ : LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point σ (μ a) y) :
    ∀ᶠ x in 𝓝 y, LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point σ (μ a) x :=
  ((det_eval_continuous σ μ).continuousAt.eventually_ne ((flatten_ne_zero_iff_linear_independent hG _).2 hμ)).mono
    fun _ hx => (flatten_ne_zero_iff_linear_independent hG _).1 hx

private lemma eval_homogeneous_scalar_mul_gaussian_theta_transformations {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℂ)
    (y : complex_vector_main_multivariable_approximation N) : eval (c • y) p = c ^ d * eval y p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support hs]
  ring

private lemma homogeneous_eval_smul_cone_bound_implication_chain {σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ} {d : ℕ} (hσ : ∀ i l, (σ i l).IsHomogeneous d)
    (c : ℂ) (y : complex_vector_main_multivariable_approximation N) (i : Fin R) : evaluate_multivariate_polynomials_at_point σ i (c • y) = c ^ d • evaluate_multivariate_polynomials_at_point σ i y := by
  funext l
  simp [evaluate_multivariate_polynomials_at_point, eval_homogeneous_scalar_mul_gaussian_theta_transformations (hσ i l)]

private def cone_quadratic_form (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) (y W : complex_vector_main_multivariable_approximation N) : ℝ :=
  normalized_schur_complement (tangent_determinant fun a => evaluate_multivariate_polynomials_at_point σ (μ a) y) (det_ratio_def (minor_determinant_matrix σ μ) y *ᵥ W)

private def gram_matrix_product (ρ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) {S : ℕ}
    (σ : Fin S → Fin N → MvPolynomial (Fin N) ℂ) (ν : Fin (n + 1) → Fin S) (y : complex_vector_main_multivariable_approximation N) :
    Matrix (Fin N) (Fin N) ℂ :=
  (det_ratio_def (minor_determinant_matrix ρ μ) y * pseudo_inverse_matrix (fun a => evaluate_multivariate_polynomials_at_point σ (ν a) y))ᴴ *
    rank_one_correction_matrix (tangent_determinant fun a => evaluate_multivariate_polynomials_at_point ρ (μ a) y) *
      (det_ratio_def (minor_determinant_matrix ρ μ) y * pseudo_inverse_matrix (fun a => evaluate_multivariate_polynomials_at_point σ (ν a) y))

private lemma cone_quadratic_form_via_matrix (ρ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    {S : ℕ} (σ : Fin S → Fin N → MvPolynomial (Fin N) ℂ) (ν : Fin (n + 1) → Fin S) (y V : complex_vector_main_multivariable_approximation N) :
    star V ⬝ᵥ gram_matrix_product ρ μ σ ν y *ᵥ V = (cone_quadratic_form ρ μ y (pseudo_inverse_matrix (fun a => evaluate_multivariate_polynomials_at_point σ (ν a) y) *ᵥ V) : ℂ) := by
  rw [gram_matrix_product, conjugate_transpose_pullback_quadratic_form, rank_one_correction_quadratic_form_identity, cone_quadratic_form,
    ← mulVec_mulVec]

private lemma inner_product_scalar_mul (y V : complex_vector_main_multivariable_approximation N) (a : ℂ) : normalized_schur_complement y (a • V) = ‖a‖ ^ 2 * normalized_schur_complement y V := by
  simp only [normalized_schur_complement, squared_norm_vector, dotProduct_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  ring

private lemma cone_form_scalar_mul (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y W : complex_vector_main_multivariable_approximation N) (a : ℂ) : cone_quadratic_form σ μ y (a • W) = ‖a‖ ^ 2 * cone_quadratic_form σ μ y W := by
  rw [cone_quadratic_form, mulVec_smul, inner_product_scalar_mul, cone_quadratic_form]

private lemma log_determinant_deriv_formula (hL : second_derivative_axioms) (hG : weight_bound_properties) {σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ}
    {μ : Fin (n + 1) → Fin R} {X : ℂ → complex_vector_main_multivariable_approximation N} {B : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation M} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (hB : AnalyticAt ℂ B z) (hli : LinearIndependent ℂ (B z))
    (hμ : LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point σ (μ a) (X z))
    (h_deformation : ∀ᶠ t in 𝓝 z, ∀ a, evaluate_multivariate_polynomials_at_point σ (μ a) (X t) ∈ Submodule.span ℂ (Set.range (B t))) :
    quadratic_defect (fun t => Real.log (quadratic_form_entry (B t))) z 1 = cone_quadratic_form σ μ (X z) (deriv X z) := by
  have hB' : AnalyticAt ℂ (fun t a => evaluate_multivariate_polynomials_at_point σ (μ a) (X t)) z :=
    analytic_eval_polynomial_family (fun a l => σ (μ a) l) hX
  rw [log_derivative_equals_wronskian_ratio hL hG hB hli, wronskian_ratio_invariant_under_change_of_basis hG hB hB' hli hμ h_deformation]
  have : (fun t => tangent_determinant fun a => evaluate_multivariate_polynomials_at_point σ (μ a) (X t)) = fun t m => eval (X t) (minor_determinant_matrix σ μ m) :=
    funext fun t => (eval_minor_determinant_eq_det_eval σ μ (X t)).symm
  rw [this, (chain_rule_jacobian_matrix (minor_determinant_matrix σ μ) hX.differentiableAt.hasDerivAt).deriv]
  rfl

private lemma cone_membership_scalar_closed {C : Cone N n} {y V : complex_vector_main_multivariable_approximation N} (h : C.busemann_retraction_structure y V) (a : ℂ) :
    C.busemann_retraction_structure y (a • V) := fun j => by rw [dotProduct_smul, h j, smul_zero]

section Cone

variable {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {ν : Fin (n + 1) → Fin R}

private lemma eval_in_span_cone_bound_implication_chain
    (hs : ∀ y ∈ C.matrix_factorization_consequence, ∀ V, C.busemann_retraction_structure y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => evaluate_multivariate_polynomials_at_point σ i y))
    {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) (i : Fin R) : C.busemann_retraction_structure y (evaluate_multivariate_polynomials_at_point σ i y) :=
  (hs y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)

private lemma span_char_eq_submodule (hC : homogeneous_fiber_properties)
    (hs : ∀ y ∈ C.matrix_factorization_consequence, ∀ V, C.busemann_retraction_structure y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => evaluate_multivariate_polynomials_at_point σ i y))
    {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) (hν : LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point σ (ν a) y) (W : complex_vector_main_multivariable_approximation N) :
    W ∈ Submodule.span ℂ (Set.range fun a => evaluate_multivariate_polynomials_at_point σ (ν a) y) ↔ C.busemann_retraction_structure y W := by
  refine ⟨fun hW => (hs y hy W).2 (Submodule.span_mono ?_ hW), fun hW =>
    ((hC N n C).2.2 y hy).2.2.1 _ ⟨hy, fun a => eval_in_span_cone_bound_implication_chain hs hy _, hν⟩ W hW⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨ν a, rfl⟩

private lemma exists_linear_indep_subset (hC : homogeneous_fiber_properties)
    (hs : ∀ y ∈ C.matrix_factorization_consequence, ∀ V, C.busemann_retraction_structure y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => evaluate_multivariate_polynomials_at_point σ i y))
    {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) : ∃ ν : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point σ (ν a) y := by
  obtain ⟨-, ⟨V, hV⟩, h_local_var, -⟩ := (hC N n C).2.2 y hy
  have homogeneous_submodule_as_span : Submodule.span ℂ (Set.range fun i => evaluate_multivariate_polynomials_at_point σ i y) =
      Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → complex_vector_main_multivariable_approximation N)) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
    · exact h_local_var _ hV _ (eval_in_span_cone_bound_implication_chain hs hy i)
    · exact (hs y hy _).1 (hV.2.1 i)
  obtain ⟨κ, a, ha, lin_indep_prop, hli⟩ := exists_linearIndependent' (K := ℂ) (fun i => evaluate_multivariate_polynomials_at_point σ i y)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n + 1 := by
    have h1 := finrank_span_eq_card hli
    have h2 := finrank_span_eq_card hV.2.2
    rw [lin_indep_prop, homogeneous_submodule_as_span, h2] at h1
    simpa using h1.symm
  exact ⟨a ∘ (Fintype.equivFinOfCardEq hcard).symm, hli.comp _ (Fintype.equivFinOfCardEq hcard).symm.injective⟩

private lemma deriv_in_tangent_cone {X : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ} (hX : DifferentiableAt ℂ X z)
    (h_cone_admissibility : ∀ᶠ t in 𝓝 z, X t ∈ C.matrix_factorization_consequence) : C.busemann_retraction_structure (X z) (deriv X z) := by
  intro j
  have h1 := hasDerivAt_eval_mvPolynomial (C.eqn j) hX.hasDerivAt
  have h2 : (fun s => eval (X s) (C.eqn j)) =ᶠ[𝓝 z] fun _ => 0 := h_cone_admissibility.mono fun t ht => ht.2 j
  rw [← h1.deriv, h2.deriv_eq]
  simp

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

private lemma matrix_vec_in_cone (hC : homogeneous_fiber_properties)
    (hs : ∀ y ∈ C.matrix_factorization_consequence, ∀ V, C.busemann_retraction_structure y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => evaluate_multivariate_polynomials_at_point σ i y))
    {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) (hν : LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point σ (ν a) y) (V : complex_vector_main_multivariable_approximation N) :
    C.busemann_retraction_structure y (pseudo_inverse_matrix (fun a => evaluate_multivariate_polynomials_at_point σ (ν a) y) *ᵥ V) :=
  (span_char_eq_submodule hC hs hy hν _).1 (pseudo_inverse_projects_into_span _ V)

private lemma matrix_vec_idempotent (hC : homogeneous_fiber_properties)
    (hs : ∀ y ∈ C.matrix_factorization_consequence, ∀ V, C.busemann_retraction_structure y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => evaluate_multivariate_polynomials_at_point σ i y))
    {y W : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) (hν : LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point σ (ν a) y) (hW : C.busemann_retraction_structure y W) :
    pseudo_inverse_matrix (fun a => evaluate_multivariate_polynomials_at_point σ (ν a) y) *ᵥ W = W :=
  pseudo_inverse_fixes_span hν ((span_char_eq_submodule hC hs hy hν W).2 hW)

private lemma wronskian_independent_of_same_span (hC : homogeneous_fiber_properties)
    (hs : ∀ y ∈ C.matrix_factorization_consequence, ∀ V, C.busemann_retraction_structure y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => evaluate_multivariate_polynomials_at_point σ i y))
    {ν' : Fin (n + 1) → Fin R} {y y' : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) (hy' : y' ∈ C.matrix_factorization_consequence)
    (hν : LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point σ (ν a) y) (hν' : LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point σ (ν' a) y')
    (h : ∀ W, C.busemann_retraction_structure y W ↔ C.busemann_retraction_structure y' W) :
    pseudo_inverse_matrix (fun a => evaluate_multivariate_polynomials_at_point σ (ν a) y) = pseudo_inverse_matrix (fun a => evaluate_multivariate_polynomials_at_point σ (ν' a) y') :=
  gram_schmidt_eq_of_same_span hν hν' (Submodule.ext fun W => by rw [span_char_eq_submodule hC hs hy hν, span_char_eq_submodule hC hs hy' hν', h])

end Cone

section Pair

variable {C : Pair N n}

private lemma span_finrank_eq_n_plus_one {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun i => evaluate_multivariate_polynomials_at_point C.value i y)) = n + 1 := by
  have h := (C.fibre y hy).2.1
  rw [Matrix.rank_eq_finrank_span_row] at h
  exact h

private lemma exists_linear_independent_evaluations {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) :
    ∃ μ : Fin (n + 1) → Fin C.R, LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point C.value (μ a) y := by
  obtain ⟨κ, a, ha, lin_indep_prop, hli⟩ := exists_linearIndependent' (K := ℂ) (fun i => evaluate_multivariate_polynomials_at_point C.value i y)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n + 1 := by
    have h1 := finrank_span_eq_card hli
    rw [lin_indep_prop, span_finrank_eq_n_plus_one hy] at h1
    exact h1.symm
  exact ⟨a ∘ (Fintype.equivFinOfCardEq hcard).symm, hli.comp _ (Fintype.equivFinOfCardEq hcard).symm.injective⟩

private lemma evaluation_in_span_of_independent_family {y : complex_vector_main_multivariable_approximation N} {μ : Fin (n + 1) → Fin C.R} (hy : y ∈ C.matrix_factorization_consequence)
    (hμ : LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point C.value (μ a) y) (i : Fin C.R) :
    evaluate_multivariate_polynomials_at_point C.value i y ∈ Submodule.span ℂ (Set.range fun a => evaluate_multivariate_polynomials_at_point C.value (μ a) y) := by
  have hle : Submodule.span ℂ (Set.range fun a => evaluate_multivariate_polynomials_at_point C.value (μ a) y) ≤
      Submodule.span ℂ (Set.range fun i => evaluate_multivariate_polynomials_at_point C.value i y) :=
    Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨μ a, rfl⟩)
  rw [Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_span_eq_card hμ, span_finrank_eq_n_plus_one hy, Fintype.card_fin])]
  exact Submodule.subset_span ⟨i, rfl⟩

private lemma evaluation_in_span_of_coefficient_map (hP : regularity_conditions) {y : complex_vector_main_multivariable_approximation N} {c : Fin n → complex_vector_main_multivariable_approximation C.R}
    (hc : C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 y c) (i : Fin C.R) : evaluate_multivariate_polynomials_at_point C.value i y ∈ Submodule.span ℂ (Set.range (C.eval_variable_type y c)) := by
  obtain ⟨a₀, a, h, -⟩ := ((hP N n C y hc.1).2.1 c hc).1 (Pi.single i 1)
  have height_bound_bilinear : eval_polynomial_family C.value y (Pi.single i 1) = evaluate_multivariate_polynomials_at_point C.value i y := by
    funext l
    simp [eval_polynomial_family, evaluate_multivariate_polynomials_at_point, Pi.single_apply]
  rw [← height_bound_bilinear, h]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, ?_⟩))
  simp [Pair.eval_variable_type]

private lemma eval_mvpolynomial_analytic (p : MvPolynomial (Fin N) ℂ) {X : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ}
    (hX : AnalyticAt ℂ X z) : AnalyticAt ℂ (fun t => eval (X t) p) z := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [hX.eventually_analyticAt] with s hs
  exact (hasDerivAt_eval_mvPolynomial p hs.differentiableAt.hasDerivAt).differentiableAt

private lemma analytic_at_pair_apply {X : ℂ → complex_vector_main_multivariable_approximation N} {c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (hc : AnalyticAt ℂ c z) : AnalyticAt ℂ (fun t => C.eval_variable_type (X t) (c t)) z := by
  rw [analyticAt_pi_iff]
  intro a
  rw [analyticAt_pi_iff]
  intro l
  cases a using Fin.cases with
  | zero => simpa [Pair.eval_variable_type] using eval_mvpolynomial_analytic (C.euler l) hX
  | succ j =>
    simp only [Pair.eval_variable_type, Fin.cons_succ, eval_polynomial_family]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hc j) i).mul (eval_mvpolynomial_analytic _ hX)

private lemma connection_form_independent_of_frame (hL : second_derivative_axioms) (hG : weight_bound_properties) (hC : homogeneous_fiber_properties) {μ μ' : Fin (n + 1) → Fin C.R}
    {y W : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) (hμ : LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point C.value (μ a) y)
    (hμ' : LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point C.value (μ' a) y) (hW : C.busemann_retraction_structure y W) :
    cone_quadratic_form C.value μ y W = cone_quadratic_form C.value μ' y W := by
  obtain ⟨X, hX, h_log_height_nonneg_4, h_deriv_continuous_2, h_pow_bound_13⟩ := exists_analytic_curve_in_cone hC hy hW
  subst h_log_height_nonneg_4 h_deriv_continuous_2
  have hB : AnalyticAt ℂ (fun t a => evaluate_multivariate_polynomials_at_point C.value (μ a) (X t)) 0 :=
    analytic_eval_polynomial_family (fun a l => C.value (μ a) l) hX
  have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ t in 𝓝 0, X t ∈ C.matrix_factorization_consequence ∧ LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point C.value (μ a) (X t) :=
    h_pow_bound_13.and (hX.continuousAt.tendsto.eventually (linear_indep_eventually hG hμ))
  rw [← log_determinant_deriv_formula hL hG hX hB hμ hμ (aeval_homogeneous_scaling_independence_valuation.mono fun t ht a => evaluation_in_span_of_independent_family ht.1 ht.2 _),
    ← log_determinant_deriv_formula hL hG hX hB hμ hμ' (aeval_homogeneous_scaling_independence_valuation.mono fun t ht a => evaluation_in_span_of_independent_family ht.1 ht.2 _)]

private lemma wronskian_scaling_invariance (hL : second_derivative_axioms) (hG : weight_bound_properties) (hC : homogeneous_fiber_properties) {μ ν : Fin (n + 1) → Fin C.R}
    {y W : complex_vector_main_multivariable_approximation N} {c : ℂ} (hy : y ∈ C.matrix_factorization_consequence) (hμ : LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point C.value (μ a) y)
    (hν : LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point C.value (ν a) (c • y)) (hW : C.busemann_retraction_structure y W) :
    cone_quadratic_form C.value μ y W = cone_quadratic_form C.value ν (c • y) (c • W) := by
  obtain ⟨X, hX, h_log_height_nonneg_4, h_deriv_continuous_2, h_pow_bound_13⟩ := exists_analytic_curve_in_cone hC hy hW
  subst h_log_height_nonneg_4 h_deriv_continuous_2
  have hB : AnalyticAt ℂ (fun t a => evaluate_multivariate_polynomials_at_point C.value (μ a) (X t)) 0 :=
    analytic_eval_polynomial_family (fun a l => C.value (μ a) l) hX
  have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ t in 𝓝 0, X t ∈ C.matrix_factorization_consequence ∧ LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point C.value (μ a) (X t) :=
    h_pow_bound_13.and (hX.continuousAt.tendsto.eventually (linear_indep_eventually hG hμ))
  have e1 := log_determinant_deriv_formula hL hG hX hB hμ hμ (aeval_homogeneous_scaling_independence_valuation.mono fun t ht a => evaluation_in_span_of_independent_family ht.1 ht.2 _)
  have e2 := log_determinant_deriv_formula (X := fun t => c • X t) (μ := ν) hL hG (hX.const_smul (c := c)) hB hμ hν
    (aeval_homogeneous_scaling_independence_valuation.mono fun t ht a => by
      rw [homogeneous_eval_smul_cone_bound_implication_chain C.degrees.2.1]
      exact Submodule.smul_mem _ _ (evaluation_in_span_of_independent_family ht.1 ht.2 _))
  rw [← deriv_const_smul c hX.differentiableAt]
  exact e1.symm.trans e2

private lemma wronskian_at_same_point_is_zero (hL : second_derivative_axioms) (hG : weight_bound_properties) {μ : Fin (n + 1) → Fin C.R} {y : complex_vector_main_multivariable_approximation N}
    (hμ : LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point C.value (μ a) y) : cone_quadratic_form C.value μ y y = 0 := by
  have hd : HasDerivAt (fun t : ℂ => (1 + t) • y) ((1 : ℂ) • y) 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_add 1).smul_const y
  have hX : AnalyticAt ℂ (fun t : ℂ => (1 + t) • y) 0 := (analyticAt_const.add analyticAt_id).smul analyticAt_const
  have hB : AnalyticAt ℂ (fun (_ : ℂ) a => evaluate_multivariate_polynomials_at_point C.value (μ a) y) 0 := analyticAt_const
  have hμ0 : LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point C.value (μ a) ((1 + (0 : ℂ)) • y) := by
    rw [add_zero, one_smul]
    exact hμ
  have h_deformation : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ a, evaluate_multivariate_polynomials_at_point C.value (μ a) ((1 + t) • y) ∈
      Submodule.span ℂ (Set.range fun a => evaluate_multivariate_polynomials_at_point C.value (μ a) y) := Eventually.of_forall fun t a => by
    rw [homogeneous_eval_smul_cone_bound_implication_chain C.degrees.2.1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have e := log_determinant_deriv_formula hL hG hX hB hμ hμ0 h_deformation
  rw [hd.deriv] at e
  simpa [quadratic_defect] using e.symm

end Pair

open Classical in
private def gauss_norm (C : Pair N n) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N) :
    Matrix (Fin N) (Fin N) ℂ :=
  if h : y ∈ C.matrix_factorization_consequence ∧ (∃ μ : Fin (n + 1) → Fin C.R, LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point C.value (μ a) y) ∧
      ∃ ν : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point σ (ν a) y then
    gram_matrix_product C.value h.2.1.choose σ h.2.2.choose y else 0

private lemma transition_matrix_well_defined {C : Pair N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {μ : Fin (n + 1) → Fin C.R}
    {ν : Fin (n + 1) → Fin R} (hL : second_derivative_axioms) (hG : weight_bound_properties) (hC : homogeneous_fiber_properties)
    (hs : ∀ y ∈ C.matrix_factorization_consequence, ∀ V, C.busemann_retraction_structure y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => evaluate_multivariate_polynomials_at_point σ i y))
    {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) (hμ : LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point C.value (μ a) y)
    (hν : LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point σ (ν a) y) : gauss_norm C σ y = gram_matrix_product C.value μ σ ν y := by
  have h : y ∈ C.matrix_factorization_consequence ∧ (∃ μ : Fin (n + 1) → Fin C.R, LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point C.value (μ a) y) ∧
      ∃ ν : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => evaluate_multivariate_polynomials_at_point σ (ν a) y := ⟨hy, ⟨μ, hμ⟩, ν, hν⟩
  rw [gauss_norm, dite_eq_left h]
  apply matrix_eq_of_quadratic_forms_eq
  intro V
  rw [cone_quadratic_form_via_matrix, cone_quadratic_form_via_matrix,
    wronskian_independent_of_same_span hC hs hy hy h.2.2.choose_spec hν fun _ => Iff.rfl,
    connection_form_independent_of_frame hL hG hC hy h.2.1.choose_spec hμ (matrix_vec_in_cone hC hs hy hν V)]

theorem main_result_from_implication_chain : matrix_polynomial_tools := by
  intro hL hG hC hP N n C
  obtain ⟨-, ⟨R, e, σ, -, hs⟩, -⟩ := hC N n C.toCone
  have upper_half_apply : ∀ M : Matrix (Fin N) (Fin N) ℂ, Matrix.of (M : Fin N → Fin N → ℂ) = M := fun _ => rfl
  refine ⟨gauss_norm C σ, ?_, ?_, ?_⟩
  · intro y₀ hy₀
    obtain ⟨μ, hμ⟩ := exists_linear_independent_evaluations hy₀
    obtain ⟨ν, hν⟩ := exists_linear_indep_subset hC hs hy₀
    have heq : gauss_norm C σ =ᶠ[𝓝[C.matrix_factorization_consequence] y₀] gram_matrix_product C.value μ σ ν := by
      filter_upwards [self_mem_nhdsWithin, (linear_indep_eventually hG hμ).filter_mono nhdsWithin_le_nhds,
        (linear_indep_eventually hG hν).filter_mono nhdsWithin_le_nhds] with y hy h1 h2
      exact transition_matrix_well_defined hL hG hC hs hy h1 h2
    refine (ContinuousAt.continuousWithinAt ?_).congr_of_eventuallyEq heq (transition_matrix_well_defined hL hG hC hs hy₀ hμ hν)
    have hF : Continuous fun y => fun a => evaluate_multivariate_polynomials_at_point σ (ν a) y :=
      continuous_pi fun a => continuous_pi fun l => MvPolynomial.continuous_eval _
    have hP := gram_schmidt_continuous hF.continuousAt hν
    have left_kernel_of_one_minus_eps := (jacobian_matrix_continuous (minor_determinant_matrix C.value μ)).continuousAt (x := y₀)
    have hQ : ContinuousAt (fun y => rank_one_correction_matrix (tangent_determinant fun a => evaluate_multivariate_polynomials_at_point C.value (μ a) y)) y₀ :=
      (rank_one_correction_continuous ((flatten_ne_zero_iff_linear_independent hG _).2 hμ)).comp
        (f := fun y => tangent_determinant fun a => evaluate_multivariate_polynomials_at_point C.value (μ a) y) (det_eval_continuous C.value μ).continuousAt
    unfold gram_matrix_product
    fun_prop
  · intro y hy
    obtain ⟨μ, hμ⟩ := exists_linear_independent_evaluations hy
    obtain ⟨ν, hν⟩ := exists_linear_indep_subset hC hs hy
    have hK := transition_matrix_well_defined hL hG hC hs hy hμ hν
    have h_pos_semidef : (gram_matrix_product C.value μ σ ν y).PosSemidef :=
      (rank_one_correction_is_pos_semi_def hG ((flatten_ne_zero_iff_linear_independent hG _).2 hμ)).conjTranspose_mul_mul_same _
    obtain ⟨ball_nonzero, ⟨V, hV⟩, -⟩ := (hC N n C.toCone).2.2 y hy
    refine ⟨by rw [hK]; exact h_pos_semidef, ?_, fun c hc => ?_⟩
    · have hyT : C.busemann_retraction_structure y y := by simpa using hV.2.1 0
      rw [hK, upper_half_apply, ← h_pos_semidef.dotProduct_mulVec_zero_iff, cone_quadratic_form_via_matrix,
        matrix_vec_idempotent hC hs hy              hν hyT]
      simpa using wronskian_at_same_point_is_zero hL hG hμ
    · obtain ⟨h_smul_eq_2, htan⟩ := ball_nonzero c hc
      obtain ⟨μ', hμ'⟩ := exists_linear_independent_evaluations h_smul_eq_2
      obtain ⟨ν', hν'⟩ := exists_linear_indep_subset hC hs h_smul_eq_2
      have hiff : ∀ W, C.busemann_retraction_structure (c • y) W ↔ C.busemann_retraction_structure y W := by
        intro W
        refine ⟨fun h => ?_, htan W⟩
        have h' := (((hC N n C.toCone).2.2 _ h_smul_eq_2).1 c⁻¹ (inv_ne_zero hc)).2 W h
        simpa [smul_smul, inv_mul_cancel₀ hc] using h'
      rw [hK, transition_matrix_well_defined hL hG hC hs h_smul_eq_2 hμ' hν']
      have hm : gram_matrix_product C.value μ σ ν y = (‖c‖ ^ 2 : ℝ) • gram_matrix_product C.value μ' σ ν' (c • y) := by
        apply matrix_eq_of_quadratic_forms_eq
        intro W
        rw [Matrix.smul_mulVec, dotProduct_smul, cone_quadratic_form_via_matrix, cone_quadratic_form_via_matrix,
          wronskian_independent_of_same_span hC hs h_smul_eq_2 hy hν' hν hiff]
        have hT := matrix_vec_in_cone hC hs hy hν W
        have key := wronskian_scaling_invariance hL hG hC hy hμ hμ' (cone_membership_scalar_closed hT c⁻¹)
        rw [smul_inv_smul₀ hc, cone_form_scalar_mul] at key
        rw [← key, Complex.real_smul, ← Complex.ofReal_mul, norm_inv, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), one_pow, one_mul]
      exact hm
  · intro X c z hX hc hF
    have hy := hF.self_of_nhds.1
    obtain ⟨μ, hμ⟩ := exists_linear_independent_evaluations hy
    obtain ⟨ν, hν⟩ := exists_linear_indep_subset hC hs hy
    rw [product_upper_set, transition_matrix_well_defined hL hG hC hs hy hμ hν, upper_half_apply, cone_quadratic_form_via_matrix, Complex.ofReal_re,
      matrix_vec_idempotent hC hs hy hν (deriv_in_tangent_cone hX.differentiableAt (hF.mono fun _ ht => ht.1))]
    exact log_determinant_deriv_formula hL hG hX (analytic_at_pair_apply hX hc) hF.self_of_nhds.2 hμ
      (hF.mono fun t ht _ => evaluation_in_span_of_coefficient_map hP ht _)

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain
