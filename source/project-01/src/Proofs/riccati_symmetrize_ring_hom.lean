module
public import Proofs.gaussian_theta_transformations_11

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix MvPolynomial

variable {g : ℕ}

private def symmetrize_matrix {S : Type*} [Add S] (v : Fin g × Fin g → S) : Matrix (Fin g) (Fin g) S :=
  Matrix.of fun j k => v (j, k) + v (k, j)

private def riccati_expression {S : Type*} [CommRing S] (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (X : Matrix (Fin g) (Fin g) S) : Matrix (Fin g) (Fin g) S :=
  A.map Int.cast * X + B.map Int.cast - X * C.map Int.cast * X - X * D.map Int.cast +
    C.map Int.cast

private def linear_part_expression {S : Type*} [CommRing S] (A C D : Matrix (Fin g) (Fin g) ℤ)
    (X : Matrix (Fin g) (Fin g) S) : Matrix (Fin g) (Fin g) S :=
  A.map Int.cast - X * C.map Int.cast - C.map Int.cast * X - D.map Int.cast

private lemma ring_hom_map_int_matrix_id {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (A : Matrix (Fin g) (Fin g) ℤ) : f.mapMatrix (A.map Int.cast) = A.map Int.cast := by
  ext j k
  simp

private lemma ring_hom_commutes_with_gaussian_theta_transformations_2 {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (A B C D : Matrix (Fin g) (Fin g) ℤ) (X : Matrix (Fin g) (Fin g) S) :
    f.mapMatrix (riccati_expression A B C D X) = riccati_expression A B C D (f.mapMatrix X) := by
  simp only [riccati_expression, map_add, map_sub, map_mul, ring_hom_map_int_matrix_id]

private lemma ring_hom_commutes_with_gaussian_theta_transformations_3 {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (A C D : Matrix (Fin g) (Fin g) ℤ) (X : Matrix (Fin g) (Fin g) S) :
    f.mapMatrix (linear_part_expression A C D X) = linear_part_expression A C D (f.mapMatrix X) := by
  simp only [linear_part_expression, map_sub, map_mul, ring_hom_map_int_matrix_id]

private lemma ring_hom_commutes_with_gaussian_theta_transformations_4 {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (v : Fin g × Fin g → S) : f.mapMatrix (symmetrize_matrix v) = symmetrize_matrix (f ∘ v) := by
  ext j k
  simp [symmetrize_matrix]

private lemma real_transcendental_over_int : Algebra.Transcendental ℤ ℝ := by
  rw [Algebra.transcendental_iff_not_isAlgebraic]
  intro h
  have hle := Algebra.IsAlgebraic.cardinalMk_le_max ℤ ℝ
  rw [Cardinal.mk_real, Cardinal.mk_int, max_self] at hle
  exact (not_le.mpr Cardinal.aleph0_lt_continuum) hle

private lemma exists_algebraically_independent_theta (ι : Type) [Finite ι] :
    ∃ x : ι → ℝ, AlgebraicIndependent ℤ x := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℤ ℝ
  have : Algebra.Transcendental ℤ ℝ := real_transcendental_over_int
  have kernel_nonzero : Nonempty s := hs.nonempty_iff_transcendental.2 this
  have hcard := hs.lift_cardinalMk_eq_max_lift
  have hinf : Infinite s := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    simp only [Cardinal.lift_id, Cardinal.mk_real, Cardinal.mk_int] at hcard
    have hs0 : Cardinal.mk s ≤ Cardinal.aleph0 := (Cardinal.lt_aleph0_of_finite s).le
    have : Cardinal.continuum ≤ Cardinal.aleph0 := by
      rw [hcard]
      exact sup_le (sup_le le_rfl hs0) le_rfl
    exact (not_le.mpr Cardinal.aleph0_lt_continuum) this
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let f : ι → s := fun i => Infinite.natEmbedding s (e i)
  have hf : Function.Injective f :=
    (Infinite.natEmbedding s).injective.comp (Fin.val_injective.comp e.injective)
  exact ⟨Subtype.val ∘ f, hs.1.comp f hf⟩

private lemma alg_indep_matrix_poly_vanishing {ι : Type} {x : ι → ℝ} (hx : AlgebraicIndependent ℤ x)
    {P : Matrix (Fin g) (Fin g) (MvPolynomial ι ℤ)}
    (h : (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] ℝ).toRingHom.mapMatrix P = 0) : P = 0 := by
  ext j k : 1
  have hjk := congrArg (fun M => M j k) h
  simp only [RingHom.mapMatrix_apply, map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Matrix.zero_apply] at hjk
  simpa using hx.eq_zero_of_aeval_eq_zero _ hjk

private lemma alg_indep_integer_vector_transfer {x : Fin g × Fin g → ℝ}
    (hx : AlgebraicIndependent ℤ x) (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (hasFDeriv_re_of_hasDerivAt : riccati_expression A B C D (symmetrize_matrix x) = 0) (hasFDeriv_im_of_hasDerivAt : linear_part_expression A C D (symmetrize_matrix x) = 0)
    (v : Fin g × Fin g → ℤ) :
    riccati_expression A B C D (symmetrize_matrix v) = 0 ∧ linear_part_expression A C D (symmetrize_matrix v) = 0 := by
  let φ := (aeval x : MvPolynomial (Fin g × Fin g) ℤ →ₐ[ℤ] ℝ).toRingHom
  let ψ := (MvPolynomial.eval v : MvPolynomial (Fin g × Fin g) ℤ →+* ℤ)
  have hφ : φ ∘ (X : Fin g × Fin g → MvPolynomial (Fin g × Fin g) ℤ) = x := by
    funext p
    simp [φ]
  have hψ : ψ ∘ (X : Fin g × Fin g → MvPolynomial (Fin g × Fin g) ℤ) = v := by
    funext p
    simp [ψ]
  have h1 : riccati_expression A B C D (symmetrize_matrix (X : Fin g × Fin g → MvPolynomial (Fin g × Fin g) ℤ)) = 0 :=
    alg_indep_matrix_poly_vanishing hx (by rw [ring_hom_commutes_with_gaussian_theta_transformations_2, ring_hom_commutes_with_gaussian_theta_transformations_4, hφ, hasFDeriv_re_of_hasDerivAt])
  have h2 : linear_part_expression A C D (symmetrize_matrix (X : Fin g × Fin g → MvPolynomial (Fin g × Fin g) ℤ)) = 0 :=
    alg_indep_matrix_poly_vanishing hx (by rw [ring_hom_commutes_with_gaussian_theta_transformations_3, ring_hom_commutes_with_gaussian_theta_transformations_4, hφ, hasFDeriv_im_of_hasDerivAt])
  constructor
  · have := congrArg ψ.mapMatrix h1
    rwa [ring_hom_commutes_with_gaussian_theta_transformations_2, ring_hom_commutes_with_gaussian_theta_transformations_4, hψ, map_zero] at this
  · have := congrArg ψ.mapMatrix h2
    rwa [ring_hom_commutes_with_gaussian_theta_transformations_3, ring_hom_commutes_with_gaussian_theta_transformations_4, hψ, map_zero] at this

private lemma int_matrix_map_id_eq_self (A : Matrix (Fin g) (Fin g) ℤ) : A.map (Int.cast : ℤ → ℤ) = A := by
  ext j k
  simp

private lemma commuting_all_vectors_implies_scalar (A : Matrix (Fin g) (Fin g) ℤ)
    (h : ∀ v : Fin g × Fin g → ℤ, A * symmetrize_matrix v = symmetrize_matrix v * A) (i j k : Fin g) :
    A j k = if j = k then A i i else 0 := by
  have hoff : ∀ a b : Fin g, a ≠ b → A a b = 0 := by
    intro a b hab
    have := congrArg (fun M => M a b) (h (Pi.single (b, b) 1))
    simp [Matrix.mul_apply, symmetrize_matrix, Pi.single_apply, hab, mul_add, Finset.sum_add_distrib] at this
    omega
  have hdiag : ∀ a b : Fin g, a ≠ b → A a a = A b b := by
    intro a b hab
    have := congrArg (fun M => M a b) (h (Pi.single (a, b) 1))
    simp [Matrix.mul_apply, symmetrize_matrix, Pi.single_apply, hab, Ne.symm hab] at this
    omega
  split_ifs with hjk
  · subst hjk
    by_cases hij : j = i
    · rw [hij]
    · exact hdiag j i hij
  · exact hoff j k hjk

private lemma vanishing_conditions_force_structure (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (h : ∀ v : Fin g × Fin g → ℤ,
      riccati_expression A B C D (symmetrize_matrix v) = 0 ∧ linear_part_expression A C D (symmetrize_matrix v) = 0) :
    B = 0 ∧ C = 0 ∧ D = A ∧ ∀ v : Fin g × Fin g → ℤ, A * symmetrize_matrix v = symmetrize_matrix v * A := by
  have house_zero_eq_zero_house_function_and_theta_polynomials : symmetrize_matrix (0 : Fin g × Fin g → ℤ) = 0 := by
    ext j k
    simp [symmetrize_matrix]
  obtain ⟨h_zero_case_2, h_zero_case⟩ := h 0
  simp only [riccati_expression, linear_part_expression, int_matrix_map_id_eq_self, house_zero_eq_zero_house_function_and_theta_polynomials, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, sub_zero] at h_zero_case_2 h_zero_case
  have hD : D = A := (sub_eq_zero.mp h_zero_case).symm
  have htwo : symmetrize_matrix (fun p : Fin g × Fin g => if p.1 = p.2 then (1 : ℤ) else 0) =
      (2 : ℤ) • (1 : Matrix (Fin g) (Fin g) ℤ) := by
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp [symmetrize_matrix]
    · simp [symmetrize_matrix, hjk, Ne.symm hjk]
  have hC : C = 0 := by
    have hasFDeriv_im_of_hasDerivAt := (h fun p => if p.1 = p.2 then (1 : ℤ) else 0).2
    rw [htwo] at hasFDeriv_im_of_hasDerivAt
    simp only [linear_part_expression, int_matrix_map_id_eq_self, hD, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one] at hasFDeriv_im_of_hasDerivAt
    ext j k
    have hjk := congrArg (fun M => M j k) hasFDeriv_im_of_hasDerivAt
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hjk
    rw [Matrix.zero_apply]
    omega
  have hB : B = 0 := by
    rw [hC, add_zero] at h_zero_case_2
    exact h_zero_case_2
  refine ⟨hB, hC, hD, fun v => ?_⟩
  have hasFDeriv_re_of_hasDerivAt := (h v).1
  simp only [riccati_expression, int_matrix_map_id_eq_self, hB, hC, hD, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    sub_zero] at hasFDeriv_re_of_hasDerivAt
  exact sub_eq_zero.mp hasFDeriv_re_of_hasDerivAt

private def alg_indep_generators (x : Fin g × Fin g → ℝ) : Matrix (Fin g) (Fin g) ℂ :=
  (symmetrize_matrix x).map (↑) + Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)

private lemma complex_matrix_has_nonzero_det (x : Fin g × Fin g → ℝ) : symmetric_positive_definite_complex_matrix (alg_indep_generators x) := by
  refine ⟨Matrix.IsSymm.ext fun j k => ?_, ?_⟩
  · by_cases hjk : j = k
    · rw [hjk]
    · simp [alg_indep_generators, symmetrize_matrix, hjk, Ne.symm hjk, add_comm]
  · have hasFDeriv_im_of_hasDerivAt : (alg_indep_generators x).map Complex.im = 1 := by
      ext j k
      by_cases hjk : j = k
      · subst hjk
        simp [alg_indep_generators, symmetrize_matrix]
      · simp [alg_indep_generators, symmetrize_matrix, hjk]
    rw [hasFDeriv_im_of_hasDerivAt]
    exact Matrix.PosDef.one

private lemma block_matrix_eigenvalue_equation {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ≠ 0) (h : numerator_block γ τ = τ) :
    (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ =
      τ * denominator_block γ τ := by
  unfold numerator_block at h
  by_cases hd : IsUnit (denominator_block γ τ).det
  · calc _ = (_ * (denominator_block γ τ)⁻¹) * denominator_block γ τ := by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
      _ = τ * denominator_block γ τ := by rw [h]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hd, Matrix.mul_zero] at h
    exact absurd h.symm hτ

private lemma complex_eigenvalue_implies_vanishing (A B C D : Matrix (Fin g) (Fin g) ℤ) (X : Matrix (Fin g) (Fin g) ℝ)
    (h : A.map (Int.cast : ℤ → ℂ) * (X.map (↑) + Complex.I • 1) + B.map Int.cast =
      (X.map (↑) + Complex.I • 1) *
        (C.map Int.cast * (X.map (↑) + Complex.I • 1) + D.map Int.cast)) :
    riccati_expression A B C D X = 0 ∧ linear_part_expression A C D X = 0 := by
  let φ := (Complex.ofRealHom : ℝ →+* ℂ).mapMatrix (m := Fin g)
  have hcast : ∀ M : Matrix (Fin g) (Fin g) ℤ, M.map (Int.cast : ℤ → ℂ) = φ (M.map Int.cast) := by
    intro M
    ext j k
    simp [φ]
  have hX : X.map (↑) = φ X := rfl
  have key : φ (riccati_expression A B C D X) + Complex.I • φ (linear_part_expression A C D X) = 0 := by
    rw [hcast, hcast, hcast, hcast, hX, ← sub_eq_zero] at h
    rw [← h]
    simp only [riccati_expression, linear_part_expression, map_add, map_sub, map_mul, mul_add, add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_sub, smul_smul,
      Complex.I_mul_I, Matrix.mul_assoc]
    module
  refine ⟨?_, ?_⟩ <;> ext j k
  · have := congrArg Complex.re (congrArg (fun M => M j k) key)
    simpa [φ] using this
  · have := congrArg Complex.im (congrArg (fun M => M j k) key)
    simpa [φ] using this

theorem symplectic_action_faithful_holds : symplectic_action_faithful := by
  intro g
  obtain ⟨x, hx⟩ := exists_algebraically_independent_theta (Fin g × Fin g)
  refine ⟨alg_indep_generators x, complex_matrix_has_nonzero_det x, fun γ hγ hfix => ?_⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · left
    ext i
    rcases i with i | i <;> exact i.elim0
  have hτ : alg_indep_generators x ≠ 0 := by
    intro h0
    have := congrArg (fun M => (M ⟨0, hg⟩ ⟨0, hg⟩).im) h0
    simp [alg_indep_generators] at this
  have heq := block_matrix_eigenvalue_equation hτ hfix
  have h_reindex_equiv : ∀ M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      (M.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ = M.toBlocks₁₁.map Int.cast ∧
      (M.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ = M.toBlocks₁₂.map Int.cast ∧
      (M.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ = M.toBlocks₂₁.map Int.cast ∧
      (M.map (Int.cast : ℤ → ℂ)).toBlocks₂₂ = M.toBlocks₂₂.map Int.cast :=
    fun M => ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hd_one_one, h12, h21, blocks_eq⟩ := h_reindex_equiv γ
  unfold denominator_block at heq
  rw [hd_one_one, h12, h21, blocks_eq] at heq
  obtain ⟨hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt⟩ := complex_eigenvalue_implies_vanishing _ _ _ _ _ heq
  obtain ⟨hB, hC, hD, hcomm⟩ := vanishing_conditions_force_structure _ _ _ _
    (alg_indep_integer_vector_transfer hx _ _ _ _ hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt)
  have hA : γ.toBlocks₁₁ = γ.toBlocks₁₁ ⟨0, hg⟩ ⟨0, hg⟩ • 1 := by
    ext j k
    rw [commuting_all_vectors_implies_scalar _ hcomm ⟨0, hg⟩ j k]
    by_cases hjk : j = k <;> simp [hjk]
  obtain ⟨c, hc⟩ : ∃ c : ℤ, γ.toBlocks₁₁ = c • 1 := ⟨_, hA⟩
  have h_continuous_3 : γ = c • (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks γ]
    rw [hB, hC, hD, hc, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  rw [SymplecticGroup.mem_iff, h_continuous_3, transpose_smul, transpose_one, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul] at hγ
  have hentry := congrArg (fun M => M (Sum.inl ⟨0, hg⟩) (Sum.inr ⟨0, hg⟩)) hγ
  simp only [Matrix.smul_apply, Matrix.J, fromBlocks_apply₁₂, Matrix.neg_apply,
    Matrix.one_apply_eq, smul_eq_mul] at hentry
  have hcc : c * c = 1 := by linear_combination -hentry
  rcases mul_self_eq_one_iff.mp hcc with h1 | h1
  · left
    rw [h_continuous_3, h1, one_smul]
  · right
    rw [h_continuous_3, h1, neg_smul, one_smul]

end bounded_height_framework_2.gaussian_theta_transformations

