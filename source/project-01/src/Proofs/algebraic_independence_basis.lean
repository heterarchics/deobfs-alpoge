import Mathlib
import Proofs.hecke_algebraicity_finiteness

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.C

noncomputable section

namespace valuation_degree_torsion

open MvPolynomial

theorem aeval_commutes_with_ring_hom_algebraic_integrality_and_evaluation {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (σ : ℂ →+* ℂ)
    (g : MvPolynomial (Fin n) K) (x : Fin n → ℂ)
    (hσ : ∀ d ∈ g.support, σ (algebraMap K ℂ (g.coeff d)) = algebraMap K ℂ (g.coeff d)) :
    aeval (fun a => σ (x a)) g = σ (aeval x g) := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [map_mul, map_prod, hσ d hd]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow]

open Classical in
def coeff_image_finset {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (G : Finset (MvPolynomial (Fin n) K)) :
    Finset ℂ :=
  G.biUnion (fun g => g.support.image (fun d => algebraMap K ℂ (g.coeff d)))

theorem coeff_mem_coeff_image_finset {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (G : Finset (MvPolynomial (Fin n) K)) (g : MvPolynomial (Fin n) K) (hg : g ∈ G)
    (d : Fin n →₀ ℕ) (hd : d ∈ g.support) : algebraMap K ℂ (g.coeff d) ∈ coeff_image_finset G := by
  classical
  unfold coeff_image_finset
  rw [Finset.mem_biUnion]
  exact ⟨g, hg, Finset.mem_image.2 ⟨d, hd, rfl⟩⟩

theorem alg_indep_extend_to_maximal (S : Finset ℂ) : ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧
    ∀ s ∈ S, IsAlgebraic (nonzero_divisor_bounded_evaluation t) s := by
  obtain ⟨u, -, hu⟩ := exists_maximal_algebraicIndependent (R := ℚ) (∅ : Set ℂ) (S : Set ℂ)
    (Set.empty_subset _) (by
      unfold AlgebraicIndepOn
      exact (algebraicIndependent_empty_iff ℚ ℂ).2 (algebraMap ℚ ℂ).injective)
  have h_subset_8 : u ⊆ S := hu.prop.2
  have hui : AlgebraicIndepOn ℚ id u := hu.prop.1
  have hfin : u.Finite := (S.finite_toSet).subset h_subset_8
  obtain ⟨r, ⟨e⟩⟩ : ∃ r : ℕ, Nonempty (u ≃ Fin r) := by
    have := hfin.fintype
    exact ⟨_, ⟨Fintype.equivFin u⟩⟩
  let t : Fin r → ℂ := fun i => (e.symm i : ℂ)
  have hr : Set.range t = u := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hy
      exact ⟨e ⟨y, hy⟩, by simp [t]⟩
  have hti : AlgebraicIndependent ℚ t := by
    have h1 : AlgebraicIndependent ℚ (fun i : u => (i : ℂ)) := hui
    exact h1.comp e.symm e.symm.injective
  refine ⟨r, t, hti, fun s hs => ?_⟩
  have h_matrix_eq_5 : nonzero_divisor_bounded_evaluation t = IntermediateField.adjoin ℚ u := by
    unfold nonzero_divisor_bounded_evaluation
    rw [hr]
  by_cases transcendence_basis_implies_intermediate_field_generation : s ∈ u
  · have hmem : s ∈ nonzero_divisor_bounded_evaluation t := by
      rw [h_matrix_eq_5]
      exact IntermediateField.subset_adjoin ℚ u transcendence_basis_implies_intermediate_field_generation
    exact isAlgebraic_algebraMap (⟨s, hmem⟩ : nonzero_divisor_bounded_evaluation t)
  · by_contra hna
    have pred_trace : Transcendental (Algebra.adjoin ℚ (id '' u)) (id s) := by
      rw [Set.image_id]
      intro halg
      apply hna
      rw [h_matrix_eq_5]
      exact (IntermediateField.isAlgebraic_adjoin_iff).2 halg
    have h_algebraic_indep_2 := hui.insert pred_trace
    have hle := hu.2 ⟨h_algebraic_indep_2, Set.insert_subset (Finset.mem_coe.2 hs) h_subset_8⟩ (Set.subset_insert s u)
    exact transcendence_basis_implies_intermediate_field_generation (hle (Set.mem_insert s u))

end valuation_degree_torsion

theorem existence_finite_dim_field_extension : existence_finite_dim_field := by
  intro K _ _ n p
  classical
  obtain ⟨G, hG⟩ : p.FG := IsNoetherian.noetherian p
  obtain ⟨r, t, ht, halg⟩ := valuation_degree_torsion.alg_indep_extend_to_maximal (valuation_degree_torsion.coeff_image_finset G)
  refine ⟨r, t, ht, IntermediateField.adjoin (nonzero_divisor_bounded_evaluation t) (↑(valuation_degree_torsion.coeff_image_finset G) : Set ℂ), ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin (fun s hs => (halg s hs).isIntegral)
  · intro σ x hx
    have hfix : ∀ g ∈ G, ∀ d ∈ g.support,
        σ (algebraMap K ℂ (g.coeff d)) = algebraMap K ℂ (g.coeff d) := by
      intro g hg d hd
      have hmem : algebraMap K ℂ (g.coeff d) ∈
          IntermediateField.adjoin (nonzero_divisor_bounded_evaluation t) (↑(valuation_degree_torsion.coeff_image_finset G) : Set ℂ) :=
        IntermediateField.subset_adjoin _ _ (valuation_degree_torsion.coeff_mem_coeff_image_finset G g hg d hd)
      exact σ.commutes (⟨_, hmem⟩ : IntermediateField.adjoin (nonzero_divisor_bounded_evaluation t) (↑(valuation_degree_torsion.coeff_image_finset G) : Set ℂ))
    intro F hF
    have hle : p ≤ RingHom.ker (MvPolynomial.aeval (fun a => σ (x a)) :
        MvPolynomial (Fin n) K →ₐ[K] ℂ).toRingHom := by
      rw [← hG]
      refine Submodule.span_le.2 fun g hg => ?_
      have hgp : g ∈ p := by
        rw [← hG]
        exact Submodule.subset_span hg
      show MvPolynomial.aeval (fun a => σ (x a)) g = 0
      have h1 := valuation_degree_torsion.aeval_commutes_with_ring_hom_algebraic_integrality_and_evaluation (σ : ℂ →+* ℂ) g x (hfix g hg)
      simp only [AlgHom.coe_toRingHom] at h1
      rw [h1, hx g hgp, map_zero]
    exact hle hF

end

end abc_analytic_foundation.C
