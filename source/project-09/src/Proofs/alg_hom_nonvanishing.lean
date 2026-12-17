module
public import Proofs.polynomial_height_finiteness
public import Proofs.symplectic_embedding_evaluation
public import Proofs.height_bound_auxiliary

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.polynomial_height_finiteness

open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

private theorem aeval_commutes_with_alg_hom_polynomial_height_finiteness {σ A F : Type} [CommRing A] [CommRing F] [Algebra ℚ A] [Algebra ℚ F]
    (φ : A →ₐ[ℚ] F) (y : σ → A) (p : MvPolynomial σ ℤ) :
    aeval (fun i => φ (y i)) p = φ (aeval y p) :=
  (comp_aeval_apply y φ.toRingHom.toIntAlgHom p).symm

private theorem aeval_commutes_with_complex_coercion {σ K : Type} [CommRing K] [Algebra ℚ K] {S : Subalgebra ℚ K} (y : σ → S)
    (p : MvPolynomial σ ℤ) : ((aeval y p : S) : K) = aeval (fun i => (y i : K)) p :=
  (aeval_commutes_with_alg_hom_polynomial_height_finiteness S.val y p).symm

private theorem alg_hom_preserves_units {A F : Type} [CommRing A] [Field F] [Algebra ℚ A] [Algebra ℚ F]
    (φ : A →ₐ[ℚ] F) {a b : A} (hab : a * b = 1) : φ a ≠ 0 := by
  intro h
  have := congrArg φ hab
  rw [map_mul, h, zero_mul, map_one] at this
  exact zero_ne_one this

theorem pair_extension_preserves_property (P : Pair) {N : ℕ} {f : Fin N → P.K} (U : P.FinitelyGeneratedSubalgebra f) {F : Type}
    [CommRing F] [Algebra ℚ F] (φ : U.A →ₐ[ℚ] F) :
    zero_preserving_map P.x fun i => φ ⟨P.x i, U.x_map_in_span_singleton i⟩ := by
  intro p hp
  rw [aeval_commutes_with_alg_hom_polynomial_height_finiteness φ (fun i => (⟨P.x i, U.x_map_in_span_singleton i⟩ : U.A)) p]
  have h0 : aeval (fun i => (⟨P.x i, U.x_map_in_span_singleton i⟩ : U.A)) p = 0 := by
    apply Subtype.val_injective
    rw [aeval_commutes_with_complex_coercion]
    exact hp
  rw [h0, map_zero]

private theorem aeval_nonzero_under_discriminant {σ K : Type} [Field K] [CharZero K] {y : σ → K}
    (hy : AlgebraicIndependent ℚ y) {H : MvPolynomial σ ℤ} (hH : H ≠ 0) : aeval y H ≠ 0 := by
  rw [← aeval_map_algebraMap ℚ]
  intro h
  refine hH (map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) ?_)
  exact hy (by rw [h, map_zero, map_zero])

theorem pair_nonvanishing_and_avoidance (P : Pair) {N : ℕ} (f : Fin N → P.K) {n : ℕ}
    (T : Fin n → Fin (P.M + 1))
    (hT : AlgebraicIndependent ℚ (P.x ∘ T)) (e : ℕ) {q : P.K} (hq : q ≠ 0) :
    ∃ (U : P.FinitelyGeneratedSubalgebra f) (tail_in_u : q ∈ U.A), ∀ (F : Type) [Field F] [Algebra ℚ F] (φ : U.A →ₐ[ℚ] F),
      φ ⟨q, tail_in_u⟩ ≠ 0 ∧ ¬ has_small_degree_annihilator e fun i => φ ⟨P.x (T i), U.x_map_in_span_singleton (T i)⟩ := by
  classical
  set S := {H : MvPolynomial (Fin n) ℤ | main_estimates_and_descent e H}
  have hS : S.Finite := bounded_poly_set_finite_polynomial_height_finiteness (Fin n) e
  set v : MvPolynomial (Fin n) ℤ → P.K := fun H => aeval (P.x ∘ T) H
  set G : Set P.K := {q, q⁻¹} ∪ Set.range f ∪ v '' S ∪ (fun H => (v H)⁻¹) '' S
  have hG : G.Finite :=
    (((Set.toFinite _).union (Set.finite_range f)).union (hS.image v)).union (hS.image _)
  obtain ⟨g, -, hle⟩ := bounded_height_framework.V.main_estimates_and_descent.fg_subalgebra_nonvanishing_evaluation P (Algebra.adjoin ℚ G) ⟨hG.toFinset, by simp⟩
  have mem : ∀ a ∈ G, a ∈ P.adjoin_inverse_eval g := fun a ha => hle (Algebra.subset_adjoin ha)
  refine ⟨Pair.FinitelyGeneratedSubalgebra.mk_data_from_adjoin_inverse_eval P g fun i => mem _ (by simp [G]), mem q (by simp [G]),
    fun F _ _ φ => ⟨?_, ?_⟩⟩
  · exact alg_hom_preserves_units φ (b := ⟨q⁻¹, mem _ (by simp [G])⟩) (Subtype.ext (mul_inv_cancel₀ hq))
  · rintro ⟨H, h_alg_indep_apply, h_nonneg_6, hH⟩
    have h_bounded_growth : v H ∈ P.adjoin_inverse_eval g := mem _ (Or.inl (Or.inr ⟨H, h_nonneg_6, rfl⟩))
    have inv_in_adjoin : (v H)⁻¹ ∈ P.adjoin_inverse_eval g := mem _ (Or.inr ⟨H, h_nonneg_6, rfl⟩)
    have hy : aeval (fun i => (⟨P.x (T i), P.x_i_in_adjoin_inverse_eval g (T i)⟩ : P.adjoin_inverse_eval g)) H = ⟨v H, h_bounded_growth⟩ := by
      apply Subtype.val_injective
      rw [aeval_commutes_with_complex_coercion]
      rfl
    refine alg_hom_preserves_units φ (a := ⟨v H, h_bounded_growth⟩) (b := ⟨(v H)⁻¹, inv_in_adjoin⟩)
      (Subtype.ext (mul_inv_cancel₀ (aeval_nonzero_under_discriminant hT h_alg_indep_apply))) ?_
    exact (congrArg φ hy.symm).trans ((aeval_commutes_with_alg_hom_polynomial_height_finiteness φ _ H).symm.trans hH)

end bounded_height_framework.height_bound_counting_lift.polynomial_height_finiteness
