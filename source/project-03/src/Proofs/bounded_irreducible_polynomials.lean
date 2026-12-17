module
public import Proofs.uniform_height_bound_6
public import Proofs.transcendence_adjoin_rank
public import Proofs.bounded_poly_finiteness
public import Proofs.irreducible_kernel_principal
public import Proofs.kernel_fraction_ring_iso

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open NumberField IsDedekindDomain IntermediateField Module

def bounded_irreducible_polynomials_exist : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))), 2 ≤ g →
    ∃ T : Finset (MvPolynomial (Fin 2) F),
      ∀ (K L : Type) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L] [Algebra (AlgebraicClosure F) L]
        [IsScalarTower F K L] [IsScalarTower F (AlgebraicClosure F) L],
        Algebra.IsPushout F K (AlgebraicClosure F) L → valuation_derivation_degree.V.transcendental_extension_class_valuation_derivation_degree (AlgebraicClosure F) L →
        valuation_derivation_degree.V.genus_2 (AlgebraicClosure F) L = g → (∀ l ∉ S, exists_good_base_change K (AlgebraicClosure F) L l) →
          ∃ G ∈ T, Irreducible G ∧ Nonempty (K ≃ₐ[F] FractionRing (MvPolynomial (Fin 2) F ⧸ Ideal.span {G}))

theorem exists_transcendental_in_adjoin {F K k L σ : Type} [Field F] [Field K] [Field k] [Field L]
    [Algebra F K] [Algebra F k] [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L]
    [IsScalarTower F k L] [Algebra.IsPushout F K k L] [valuation_derivation_degree.V.transcendental_extension_class_valuation_derivation_degree k L] {z : σ → K}
    (hz : adjoin F (Set.range z) = ⊤) : ∃ i, Transcendental F (z i) := by
  by_contra! h
  have htop := adjoin_image_top_of_adjoin_top k L hz
  have hle : adjoin k (algebraMap K L '' Set.range z) ≤ algebraicClosure k L := by
    rw [adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact mem_algebraicClosure_iff.mpr
      (((not_not.mp (h i)).algebraMap (A := L)).tower_top k)
  obtain ⟨t, ht, -⟩ := valuation_derivation_degree.V.transcendental_extension_class_valuation_derivation_degree.ex (k := k) (F := L)
  have hmem : t ∈ algebraicClosure k L := hle (htop ▸ mem_top)
  exact ht (mem_algebraicClosure_iff.mp hmem)

theorem hypothesis_implies_bounded_polynomials (h : uniform_bound_exists_linear_recurrence_and_polynomial_bounds) : bounded_irreducible_polynomials_exist := by
  intro F _ _ g S hg
  obtain ⟨A, hA⟩ := h g (finrank ℚ F) hg
  refine ⟨(bounded_mv_poly_finite F (8 * g - 8) (A * conductor_bound F S)).toFinset, ?_⟩
  intro K L _ _ _ _ _ _ _ _ hp hf hgen hS
  obtain ⟨z, G, hz, hG, h0, hd, hh⟩ := hA F rfl K L hp hf hgen S hS
  refine ⟨G, (Set.Finite.mem_toFinset _).2 ⟨hd, hh⟩, hG, kernel_isomorphism_fraction_ring hz ?_⟩
  exact kernel_of_aeval_is_principal
    (exists_transcendental_in_adjoin (k := AlgebraicClosure F) (L := L) hz) hG h0

theorem bounded_irreducible_polynomials_from_height_bound (h : main_height_bound_statement_linear_recurrence_and_polynomial_bounds) : bounded_irreducible_polynomials_exist :=
  hypothesis_implies_bounded_polynomials (uniform_bound_from_height_bound h)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
