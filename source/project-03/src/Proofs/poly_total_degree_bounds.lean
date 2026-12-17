module
public import Proofs.derivation_existence_frobenius

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

open MvPolynomial

variable {k : Type} [Field k]

private theorem total_degree_preserved_under_injective_map {σ R S : Type} [CommRing R] [CommRing S]
    {φ : R →+* S} (hφ : Function.Injective φ) (Q : MvPolynomial σ R) :
    (map φ Q).totalDegree = Q.totalDegree := by
  simp only [totalDegree, support_map_of_injective Q hφ]

private theorem affine_polynomial_total_degree_bound {σ R : Type} [CommRing R] [Nontrivial R] [Fintype σ]
    (a : R) (b : σ → R) : (C a + ∑ s, X s * C (b s) : MvPolynomial σ R).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le fun s _ => ?_))
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]
  exact (totalDegree_X s).le

private theorem eval2_coeff_formula {σ R : Type} [Finite σ] [CommRing R] [Algebra k R]
    (φ : R →+* R) (s : k) (Q : MvPolynomial σ R) (I : σ →₀ ℕ) :
    (eval₂ (C.comp φ) (fun i => s • X i) Q).coeff I = s ^ I.degree • φ (Q.coeff I) := by
  classical
  have := Fintype.ofFinite σ
  induction Q using MvPolynomial.induction_on' with
  | monomial J a =>
    have hX (i : σ) (e : ℕ) :
        (s • X i : MvPolynomial σ R) ^ e = C (algebraMap k R s) ^ e * X i ^ e := by
      rw [← algebraMap_smul R s (X i : MvPolynomial σ R), smul_eq_C_mul, mul_pow]
    have left_kernel_of_one_minus_eps : (J.prod fun i e => (s • X i : MvPolynomial σ R) ^ e) =
        monomial J (algebraMap k R (s ^ J.degree)) := by
      simp only [hX, Finsupp.prod_mul, monomial_eq, map_pow]
      congr 1
      rw [Finsupp.prod_pow, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
    rw [eval₂_monomial, left_kernel_of_one_minus_eps, RingHom.comp_apply, C_mul_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h, Algebra.smul_def, mul_comm]
    · rw [map_zero, smul_zero]
  | add Q Q' hQ hQ' =>
    simp only [eval₂_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hQ, hQ', map_add,
      smul_add]

private theorem units_of_infinite_field_are_infinite [Infinite k] : (Set.univ : Set kˣ).Infinite := by
  refine Set.Infinite.of_image Units.val ?_
  have : Units.val '' (Set.univ : Set kˣ) = {0}ᶜ := by
    ext x
    simp only [Set.image_univ, Set.mem_range, Set.mem_compl_singleton_iff]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ u.ne_zero, fun hx => ⟨Units.mk0 x hx, rfl⟩⟩
  rw [this, Set.compl_eq_univ_sdiff]
  exact Set.infinite_univ.sdiff (Set.finite_singleton 0)

private theorem extended_polynomial_valuation_conditions.ideal_one_contains_all_red {𝒮 : graded_ring_data k} (𝒜 : extended_polynomial_valuation_conditions 𝒮) (a : 𝒮.Red) :
    (𝒜.graded_unit_scaling_alg_hom 1).grading_aut a = a := by
  classical
  conv_rhs => rw [← DirectSum.sum_support_decompose 𝒮.grade a]
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒮.grade a, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [(𝒜.graded_unit_scaling_alg_hom 1).h_grade_action d _ (SetLike.coe_mem _), Units.val_one, one_pow, one_smul]

private theorem poly_total_degree_bounded_by_dim (det_bound_divisibility : block_matrix_det_degree_bound) {p : ℕ} {𝒮 : graded_ring_data k}
    {𝒜 : extended_polynomial_valuation_conditions 𝒮} {P : 𝒮.rational_approximation_data → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red}
    (hP : 𝒜.algebra_has_derivations p P) (l : 𝒮.rational_approximation_data) (f : 𝒮.Frame) : (P l f).totalDegree ≤ 𝒮.dim := by
  obtain ⟨-, chosen_elem, ϖ, -, -, coefficients_realizable_as_mvpolynomials⟩ := hP.1
  rw [← total_degree_preserved_under_injective_map (φ := (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)) 𝒜.cochain_map_injective,
    show map _ (P l f) = _ from coefficients_realizable_as_mvpolynomials l f, geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules.polynomial, geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules.submatrix_deletion]
  refine det_bound_divisibility _ _ _ _ _ (fun i a => ?_) fun i b => ?_
  · simp only [Matrix.of_apply, Sum.elim_inl, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules.eval_variable_type]
    exact affine_polynomial_total_degree_bound _ _
  · simp [geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules.eval_variable_type]

private theorem poly_coeff_frobenius_grade (frobenius_data : graded_eigenvector_characterization_descent_data_frobenius_lifting_3) (homogeneous_scaling_identity : derivation_equivariance_descent_data_frobenius_lifting_2)
    {p : ℕ} [Fact p.Prime] [CharP k p] [Infinite k] {𝒮 : graded_ring_data k} {𝒜 : extended_polynomial_valuation_conditions 𝒮}
    {P : 𝒮.rational_approximation_data → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red} (hP : 𝒜.algebra_has_derivations p P)
    (l : 𝒮.rational_approximation_data) (f : 𝒮.Frame) (I : 𝒮.Coord →₀ ℕ) : (P l f).coeff I = 0 ∨
      ∃ d : ℕ, (d : ℤ) + p * (I.degree : ℕ) = 𝒮.action_2 p ∧ (P l f).coeff I ∈ 𝒮.grade d := by
  refine (frobenius_data k 𝒮.Red 𝒮.grade Set.univ ((P l f).coeff I) (𝒮.action_2 p - p * I.degree)
    units_of_infinite_field_are_infinite fun t _ => ⟨(𝒜.graded_unit_scaling_alg_hom t).grading_aut, (𝒜.graded_unit_scaling_alg_hom t).h_grade_action, ?_⟩).imp_right
    fun ⟨d, hd, hmem⟩ => ⟨d, by omega, hmem⟩
  have h := congrArg (fun Q => Q.coeff I) (homogeneous_scaling_identity p k 𝒮 𝒜 P hP t 0 l f)
  simp only [zero_smul, map_zero, add_zero, coeff_smul, eval2_coeff_formula] at h
  have ht : (t : k) ^ (p * I.degree) ≠ 0 := pow_ne_zero _ t.ne_zero
  rw [← Nat.cast_mul, zpow_sub₀ t.ne_zero, zpow_natCast, div_eq_inv_mul, mul_smul, ← h,
    smul_smul, ← pow_mul, inv_mul_cancel₀ ht, one_smul]
  rfl

private theorem eigenvalue_translation_invariance (h_valuation_filtration : aeval_translation_invariance_descent_data_frobenius_lifting) (homogeneous_scaling_identity : derivation_equivariance_descent_data_frobenius_lifting_2) {p : ℕ}
    [Fact p.Prime] [CharP k p] [Infinite k] {𝒮 : graded_ring_data k} {𝒜 : extended_polynomial_valuation_conditions 𝒮}
    {P : 𝒮.rational_approximation_data → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red} (hP : 𝒜.algebra_has_derivations p P)
    (l : 𝒮.rational_approximation_data) (f : 𝒮.Frame) (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A)
    (z : A) : eval₂ x (fun i => t i + z * x (𝒮.red (𝒮.frame f i)) ^ p) (P l f) =
      eval₂ x t (P l f) := by
  have hC : (C.comp ((𝒜.graded_unit_scaling_alg_hom 1).grading_aut : 𝒮.Red →+* 𝒮.Red) :
      𝒮.Red →+* MvPolynomial 𝒮.Coord 𝒮.Red) = C :=
    RingHom.ext fun a => by simp [𝒜.ideal_one_contains_all_red a]
  have hinv (w : k) : aeval (fun i => X i + C (w • 𝒮.red (𝒮.frame f i) ^ p)) (P l f) = P l f := by
    have h := homogeneous_scaling_identity p k 𝒮 𝒜 P hP 1 w l f
    simp only [hC, Units.val_one, one_pow, one_smul, one_zpow] at h
    rwa [aeval_def, algebraMap_eq]
  simpa only [map_pow] using h_valuation_filtration k 𝒮.Red 𝒮.Coord (P l f) _ hinv A x t z

theorem main_frobenius_invariant_result : frobenius_invariant_polynomial_main_hypothesis := by
  intro det_bound_divisibility frobenius_data h_valuation_filtration homogeneous_scaling_identity p _ k _ _ _ 𝒮 𝒜 P hP l f
  exact ⟨poly_total_degree_bounded_by_dim det_bound_divisibility hP l f, poly_coeff_frobenius_grade frobenius_data homogeneous_scaling_identity hP l f,
    eigenvalue_translation_invariance h_valuation_filtration homogeneous_scaling_identity hP l f⟩

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
