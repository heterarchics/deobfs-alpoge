import Proofs.nonzero_common_zero

namespace abelian_variety_computability

namespace finite_place_norm_bounds_2

open MvPolynomial

theorem nullstellensatz_over_alg_closure {k E L : Type} [Field k] [Field E] [IsAlgClosed E] [Algebra k E] [Field L]
    [Algebra k L] {N : ℕ} (S : Set (MvPolynomial (Fin N) k)) (x : Fin N → L) (hx : ∀ s ∈ S, aeval x s = 0)
    (a : MvPolynomial (Fin N) k) (ha : ∀ y : Fin N → E, (∀ s ∈ S, aeval y s = 0) → aeval y a = 0) :
    aeval x a = 0 := by
  classical
  by_contra hxa
  set σ := Fin N ⊕ Unit
  let φ : MvPolynomial σ k →ₐ[k] L := aeval (Sum.elim x fun _ => (aeval x a)⁻¹)
  let I : Ideal (MvPolynomial σ k) :=
    Ideal.span ((rename Sum.inl '' S) ∪ {rename Sum.inl a * X (Sum.inr ()) - 1})
  have i_le_ker_phi : I ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro p (⟨s, hs, rfl⟩ | hp)
    · simp [φ, aeval_rename, Function.comp_def, hx s hs]
    · rw [Set.mem_singleton_iff] at hp
      subst hp
      simp [φ, aeval_rename, Function.comp_def, hxa]
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : MvPolynomial σ k) ∈ RingHom.ker φ := i_le_ker_phi (h ▸ Submodule.mem_top)
    simp at h1
  obtain ⟨algebraic_structure_data_centralizer_adjoin_approximation, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  letI : Field (MvPolynomial σ k ⧸ algebraic_structure_data_centralizer_adjoin_approximation) := Ideal.Quotient.field algebraic_structure_data_centralizer_adjoin_approximation
  haveI : Algebra.FiniteType k (MvPolynomial σ k ⧸ algebraic_structure_data_centralizer_adjoin_approximation) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k algebraic_structure_data_centralizer_adjoin_approximation)
      (Ideal.Quotient.mkₐ_surjective k algebraic_structure_data_centralizer_adjoin_approximation)
  haveI : Module.Finite k (MvPolynomial σ k ⧸ algebraic_structure_data_centralizer_adjoin_approximation) :=
    finite_of_finite_type_of_isJacobsonRing k _
  haveI : Algebra.IsAlgebraic k (MvPolynomial σ k ⧸ algebraic_structure_data_centralizer_adjoin_approximation) := inferInstance
  let ψ : MvPolynomial σ k →ₐ[k] E :=
    (IsAlgClosed.lift (R := k) (S := MvPolynomial σ k ⧸ algebraic_structure_data_centralizer_adjoin_approximation) (M := E)).comp (Ideal.Quotient.mkₐ k algebraic_structure_data_centralizer_adjoin_approximation)
  have hψ : ∀ p ∈ algebraic_structure_data_centralizer_adjoin_approximation, ψ p = 0 := fun p hp => by
    simp [ψ, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hp]
  have h_sum_eq_21 : ∀ p ∈ I, ψ p = 0 := fun p hp => hψ p (hIM hp)
  have analytic_at_zero : ψ = aeval (ψ ∘ X) := aeval_unique ψ
  let y : Fin N → E := fun i => ψ (X (Sum.inl i))
  have hy : ∀ p : MvPolynomial (Fin N) k, aeval y p = ψ (rename Sum.inl p) := fun p => by
    rw [analytic_at_zero, aeval_rename]; rfl
  have hyS : ∀ s ∈ S, aeval y s = 0 := fun s hs => by
    rw [hy]; exact h_sum_eq_21 _ (Ideal.subset_span (Or.inl ⟨s, hs, rfl⟩))
  have h0 := h_sum_eq_21 (rename Sum.inl a * X (Sum.inr ()) - 1)
    (Ideal.subset_span (Or.inr (Set.mem_singleton _)))
  rw [map_sub, map_mul, map_one, ← hy, ha y hyS, zero_mul, zero_sub] at h0
  exact one_ne_zero (neg_eq_zero.mp h0)

end finite_place_norm_bounds_2

end abelian_variety_computability
