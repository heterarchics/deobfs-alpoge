import Proofs.eight_fold_decomposition_transfer
import Proofs.analytic_continuation_algebraicity
import Proofs.theta_series_deformation
import Proofs.theta_weighted_homogeneity

namespace matrix_quadratic_forms_2.field_jacobian_criterion_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec NumberField Height Module shimura_data_matrix_quadratic_forms height_approximation_main bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open scoped Polynomial AlgebraicGeometry

namespace polynomial_homogenization_2

open CategoryTheory AlgebraicGeometry Filter Topology MvPolynomial

variable {G : ℕ}

noncomputable def homogenize_mvpoly (D : ℕ) (P : MvPolynomial (Fin G) ℂ) : MvPolynomial (Option (Fin G)) ℂ :=
  ∑ m ∈ P.support, C (P.coeff m) * X none ^ (D - m.degree) * rename some (monomial m 1)

theorem homogenize_is_homogeneous_matrix_quadratic_forms {D : ℕ} {P : MvPolynomial (Fin G) ℂ} (hD : P.totalDegree ≤ D) :
    (homogenize_mvpoly D P).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have h := ((isHomogeneous_C _ (P.coeff m)).mul (isHomogeneous_X_pow (R := ℂ) none (D - m.degree))).mul
    ((isHomogeneous_monomial (d := m) (1 : ℂ) rfl).rename_isHomogeneous (f := some))
  have le : m.degree ≤ D := (le_totalDegree hm).trans hD
  rwa [show 0 + (D - m.degree) + m.degree = D by omega] at h

theorem homogenize_dehomogenize (D : ℕ) (P : MvPolynomial (Fin G) ℂ) :
    bind₁ (fun o : Option (Fin G) => o.elim 1 X) (homogenize_mvpoly D P) = P := by
  have e (q : MvPolynomial (Fin G) ℂ) : bind₁ (fun o : Option (Fin G) => o.elim 1 X) (rename some q) = q := by
    rw [bind₁_rename]
    exact congrFun (congrArg DFunLike.coe (bind₁_X_left (R := ℂ) (σ := Fin G))) q
  simp only [homogenize_mvpoly, map_sum, map_mul, map_pow, bind₁_C_right, bind₁_X_right, e, Option.elim_none, one_pow,
    mul_one, C_mul_monomial]
  exact support_sum_monomial_coeff P

theorem homogenize_eval_formula_polynomial_homogenization_3 {D : ℕ} {P : MvPolynomial (Fin G) ℂ} (hD : P.totalDegree ≤ D) (y : Option (Fin G) → ℂ)
    (hy : y none ≠ 0) : eval y (homogenize_mvpoly D P) = y none ^ D * eval (fun i => y (some i) / y none) P := by
  set v : Fin G → ℂ := fun i => y (some i) / y none
  have e : y = y none • fun o => o.elim 1 v := funext fun o => by
    cases o with
    | none => simp
    | some i => simp [v, mul_div_cancel₀ _ hy]
  conv_lhs => rw [e]
  rw [eval_homogeneous_scalar_mul_gaussian_theta_transformations (homogenize_is_homogeneous_matrix_quadratic_forms hD)]
  congr 1
  have h := congrArg (aeval v) (homogenize_dehomogenize D P)
  rw [aeval_bind₁] at h
  have h₂ : (fun o : Option (Fin G) => aeval v (o.elim (1 : MvPolynomial (Fin G) ℂ) X)) = fun o => o.elim 1 v := by
    funext o
    cases o <;> simp
  rw [h₂] at h
  simpa using h

theorem nonvanishing_homogeneous_open_dense {Ω : Matrix (Fin G) (Fin G) ℂ} (sym_implies : symmetric_positive_definite_imaginary Ω) {f : Option (Fin G) → extended_index_type_sieve_bilinear_intersection_axioms (Fin G) 4}
    (hf : vertical_independent Ω f) {Q : MvPolynomial (Option (Fin G)) ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) (Q₀ : Q ≠ 0) :
    IsOpen {b : V (Fin G) | eval (evaluate_period_matrix Ω b ∘ f) Q ≠ 0} ∧ Dense {b : V (Fin G) | eval (evaluate_period_matrix Ω b ∘ f) Q ≠ 0} := by
  obtain ⟨R, hR⟩ := sym_implies.lift_equiv_from_images
  choose F h_exists_f_2 hF using fun o => (theta_weighted_homogeneous sym_implies (by decide : Even 4) (f o)).c_prime_is_valid
  let q : (Fin G → ℂ) → ℂ := fun z => eval (fun o => F o z) Q
  have hq : Differentiable ℂ q := by
    simp only [q, eval_eq]
    fun_prop
  have key (a : V (Fin G)) : eval (evaluation_2 4 Ω a ∘ f) Q =
      ex ((((1 : ℕ) : ℝ) : ℂ) * (cast_to_complex a.1 ⬝ᵥ affine_transform Ω a)) ^ n * q (affine_transform Ω a) := by
    have : evaluation_2 4 Ω a ∘ f = ex ((((1 : ℕ) : ℝ) : ℂ) * (cast_to_complex a.1 ⬝ᵥ affine_transform Ω a)) • fun o => F o (affine_transform Ω a) :=
      funext fun o => hF o a
    rw [this, eval_homogeneous_scalar_mul_gaussian_theta_transformations hQ]
  have construction_property (z : ℂ) : ex z ≠ 0 := Complex.exp_ne_zero _
  let L : V (Fin G) →ₗ[ℝ] (Fin G → ℂ) := (R : V (Fin G) →ₗ[ℝ] (Fin G → ℂ)) ∘ₗ ((4 : ℝ) • LinearMap.id)
  have hL (b : V (Fin G)) : L b = affine_transform Ω ((4 : ℝ) • b) := by rw [← hR]; rfl
  have set_eq : {b : V (Fin G) | eval (evaluate_period_matrix Ω b ∘ f) Q ≠ 0} = L ⁻¹' {z | q z ≠ 0} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hL]
    have : evaluate_period_matrix Ω b ∘ f = evaluation_2 4 Ω ((4 : ℝ) • b) ∘ f := by
      funext o
      simp [cone_eval_at_scaled_point]
    rw [this, key, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (construction_property _))]
  have posdef_matrix_surjectivity : Function.Surjective L := fun z => by
    obtain ⟨a, rfl⟩ := (R : V (Fin G) ≃ₗ[ℝ] (Fin G → ℂ)).surjective z
    exact ⟨(4 : ℝ)⁻¹ • a, by simp [L]⟩
  have op : IsOpen {z | q z ≠ 0} := isOpen_ne_fun hq.continuous continuous_const
  have de : Dense {z | q z ≠ 0} := by
    refine dense_iff_inter_open.2 fun O hO ⟨z₀, hz₀⟩ => ?_
    by_contra h
    have zero : ∀ z ∈ O, q z = 0 := fun z hz => by_contra fun k => h ⟨z, hz, k⟩
    have all : Set.EqOn q 0 Set.univ := (group_action_lifting.T.analytic_continuation_bounds.analytic_det_from_analytic_coefficients isOpen_univ hq.differentiableOn).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z₀) (Filter.eventually_of_mem (hO.mem_nhds hz₀) zero)
    exact Q₀ (hf Q n hQ fun a => by rw [key, all (Set.mem_univ _), Pi.zero_apply, mul_zero])
  rw [set_eq]
  exact ⟨op.preimage (L.continuous_of_finiteDimensional), de.preimage (L.isOpenMap_of_finiteDimensional posdef_matrix_surjectivity)⟩


theorem countable_open_dense_family {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {σ : K →+* ℂ} {g : ℕ} {U : A.X.left.Opens}
    {t : Fin g → Γ(A.X.left, U)} {u : (Fin g → ℂ) →+ valuation_ring_structure A σ} (hu : schematization_data t u) :
    ∃ (ι : Type) (_ : Countable ι) (S : ι → Set (Fin g → ℂ)), (∀ i, IsOpen (S i)) ∧ (∀ i, Dense (S i)) ∧
      ∀ z, (∀ i, z ∈ S i) → ∀ O : A.X.left.Opens, Nonempty O → ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ O := by
  have hu' : axiom_bundle.schematization_data (X := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) t u := ⟨hu.1, hu.2, hu.3, hu.4⟩
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  obtain ⟨W₀, h_min_model, w₁, -⟩ := exists_isAffineOpen_mem_and_subset (X := A.X.left) (U := ⊤) (x := (u 0).additive_spec_hom_left_component default) trivial
  have := matrix_quadratic_forms_2.countable_sections_affine_open (A := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) h_min_model
  refine ⟨Γ(A.X.left, W₀), inferInstance, fun s => {z | (A.X.left.basicOpen s : Set A.X.left).Nonempty →
    ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ A.X.left.basicOpen s}, fun s => ?_, fun s => ?_, fun z hz O hO => ?_⟩
  · by_cases h : (A.X.left.basicOpen s : Set A.X.left).Nonempty
    · simpa [h] using (hu.c_prime_is_valid (A.X.left.basicOpen s) 0).1
    · simp [h]
  · by_cases h : (A.X.left.basicOpen s : Set A.X.left).Nonempty
    · exact fun z => mem_closure_iff_frequently.2 ((group_action_lifting.T.limit_top_le_preimage_opens hu' h z).mono fun w hw _ => hw)
    · simp [h]
  · obtain ⟨q, q_maps_into_valuation_subring, h_preirreducible⟩ := nonempty_preirreducible_inter O.2 W₀.2 (Set.nonempty_coe_sort.1 hO) ⟨_, w₁⟩
    obtain ⟨s, s₁, s₂⟩ := h_min_model.exists_basicOpen_le (V := O) ⟨q, q_maps_into_valuation_subring⟩ h_preirreducible
    exact fun x hx => s₁ (hz s ⟨q, s₂⟩ hx)

end polynomial_homogenization_2

open polynomial_homogenization_2 MvPolynomial in
theorem alg_indep_generators : filtration_transfer_main := by
  intro K _ A e m c U t u hu k Z X G W χ f hX hχ hf
  let _ := e.toAlgebra
  obtain ⟨ι, _, S, sort_tag, construction_data_foundations, symmetric_positive_definite_imaginary⟩ := countable_open_dense_family hu
  obtain ⟨R, hR⟩ := Z.symm_implies.lift_equiv_from_images
  let φ : V (Fin G) →ₗ[ℝ] (Fin (dim A) → ℂ) :=
    (Matrix.mulVecLin Z.linear).restrictScalars ℝ ∘ₗ (R : V (Fin (dim A)) →ₗ[ℝ] (Fin (dim A) → ℂ)) ∘ₗ χ.real
  have hφ (b : V (Fin G)) : Z.cover (χ.real b) = u (φ b) := by
    rw [Z.opens_range_cover, ← hR]
    rfl
  have φs : Function.Surjective φ := by
    intro z
    have hu : IsUnit Z.linear := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 Z.det_ne_zero)
    obtain ⟨a, ha⟩ := R.surjective (Z.linear⁻¹ *ᵥ z)
    obtain ⟨b, rfl⟩ := hχ a
    refine ⟨b, ?_⟩
    change Z.linear *ᵥ R (χ.real b) = z
    rw [ha, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu),
      Matrix.one_mulVec]
  let Q (P : MvPolynomial (Fin G) algebraic_closure_Q_galois_stabilizer_arithmetic) : MvPolynomial (Option (Fin G)) ℂ :=
    MvPolynomial.X none * polynomial_homogenization_2.homogenize_mvpoly (P.map e).totalDegree (P.map e)
  have hQ (P) : (Q P).IsHomogeneous (1 + (P.map e).totalDegree) :=
    (isHomogeneous_X ℂ none).mul (polynomial_homogenization_2.homogenize_is_homogeneous_matrix_quadratic_forms le_rfl)
  have Q₀ (P : MvPolynomial (Fin G) algebraic_closure_Q_galois_stabilizer_arithmetic) (h : P ≠ 0) : Q P ≠ 0 := by
    refine mul_ne_zero (MvPolynomial.X_ne_zero _) fun h' => h (map_injective e e.injective ?_)
    rw [← polynomial_homogenization_2.homogenize_dehomogenize (P.map e).totalDegree (P.map e), h', map_zero, map_zero]
  let T (P : MvPolynomial (Fin G) algebraic_closure_Q_galois_stabilizer_arithmetic) : Set (V (Fin G)) := {b | P ≠ 0 → eval (evaluate_period_matrix W.Ω b ∘ f) (Q P) ≠ 0}
  have hT (P : MvPolynomial (Fin G) algebraic_closure_Q_galois_stabilizer_arithmetic) : IsOpen (T P) ∧ Dense (T P) := by
    by_cases h : P = 0
    · simp [T, h]
    · simpa [T, h] using nonvanishing_homogeneous_open_dense W.symm_implies hf (hQ P) (Q₀ P h)
  have : Countable algebraic_closure_Q_galois_stabilizer_arithmetic := group_action_lifting.T.algebraic_closure_countable_theta_function_analytic_lattice
  let F : ι ⊕ MvPolynomial (Fin G) algebraic_closure_Q_galois_stabilizer_arithmetic → Set (V (Fin G)) := Sum.elim (fun i => φ ⁻¹' S i) T
  have dense := dense_iInter_of_isOpen (f := F)
    (by rintro (i | P); exacts [(sort_tag i).preimage φ.continuous_of_finiteDimensional, (hT P).1])
    (by rintro (i | P); exacts [(construction_data_foundations i).preimage (φ.isOpenMap_of_finiteDimensional φs), (hT P).2])
  obtain ⟨b, hb⟩ := dense.nonempty
  rw [Set.mem_iInter] at hb
  have y₀ : evaluate_period_matrix W.Ω b (f none) ≠ 0 := by
    have := hb (Sum.inr 1) one_ne_zero
    simp only [Q, map_mul, MvPolynomial.eval_X, Function.comp_apply] at this
    exact left_ne_zero_of_mul this
  refine ⟨b, y₀, algebraicIndependent_iff.2 fun P hP => by_contra fun h => hb (Sum.inr P) h ?_, fun O hO => ?_⟩
  · simp only [Q, map_mul, MvPolynomial.eval_X]
    rw [polynomial_homogenization_2.homogenize_eval_formula_polynomial_homogenization_3 le_rfl (evaluate_period_matrix W.Ω b ∘ f) y₀]
    have : eval (fun i => (evaluate_period_matrix W.Ω b ∘ f) (some i) / (evaluate_period_matrix W.Ω b ∘ f) none) (P.map e) =
        aeval (image_of_e_as_finset (evaluate_period_matrix W.Ω) f b) P := by
      rw [eval_map, aeval_def]
      rfl
    rw [this, hP, mul_zero, mul_zero]
  · rw [hφ]
    exact symmetric_positive_definite_imaginary _ (fun i => hb (Sum.inl i)) O hO

end matrix_quadratic_forms_2.field_jacobian_criterion_main
