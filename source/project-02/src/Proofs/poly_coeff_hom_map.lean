import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace map_add_hom_poly

open MvPolynomial

variable {L : Type} [Field L] {N : ℕ}

def map_add_hom_poly_2 (ψ : L →+ L) (P : MvPolynomial (Fin N) L) : MvPolynomial (Fin N) L :=
  ∑ d ∈ P.support, monomial d (ψ (P.coeff d))

theorem map_add_hom_poly_coeff (ψ : L →+ L) (P : MvPolynomial (Fin N) L) (d : Fin N →₀ ℕ) :
    (map_add_hom_poly_2 ψ P).coeff d = ψ (P.coeff d) := by
  classical
  simp only [map_add_hom_poly_2, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  by_cases h : P.coeff d = 0 <;> simp [h]

theorem map_add_hom_poly_sum (ψ : L →+ L) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) L) :
    map_add_hom_poly_2 ψ (∑ i ∈ s, f i) = ∑ i ∈ s, map_add_hom_poly_2 ψ (f i) := by
  ext d
  simp only [map_add_hom_poly_coeff, coeff_sum, map_sum]

theorem map_add_hom_poly_mul (ψ : L →+ L) (S : Set L) (hψ : ∀ c a, a ∈ S → ψ (c * a) = ψ c * a)
    (P g : MvPolynomial (Fin N) L) (hg : ∀ d, g.coeff d ∈ S) :
    map_add_hom_poly_2 ψ (P * g) = map_add_hom_poly_2 ψ P * g := by
  ext d
  rw [map_add_hom_poly_coeff, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_add_hom_poly_coeff, hψ _ _ (hg _)]

end map_add_hom_poly

theorem map_add_hom_poly : finite_set_coefficient_descent := by
  intro L K _ _ _ N x
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian
    (RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin N) L →ₐ[L] K))
  refine ⟨s.biUnion fun g => g.support.image g.coeff, ?_⟩
  intro F _ _ hA φ G G' hG' hG
  let ψ : L →+ L := (algebraMap F L).toAddMonoidHom.comp φ.toAddMonoidHom
  have hψ : ∀ c a, a ∈ Set.range (algebraMap F L) → ψ (c * a) = ψ c * a := by
    rintro c _ ⟨a, rfl⟩
    have h1 : c * algebraMap F L a = a • c := by rw [Algebra.smul_def, mul_comm]
    simp only [ψ, AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, LinearMap.toAddMonoidHom_coe, h1, map_smul, smul_eq_mul, map_mul]
    ring
  have is_unit_preserved_under_ring_map : MvPolynomial.map (algebraMap F L) G' = map_add_hom_poly.map_add_hom_poly_2 ψ G := by
    ext d
    rw [MvPolynomial.coeff_map, map_add_hom_poly.map_add_hom_poly_coeff, hG']
    rfl
  have hmem : G ∈ Submodule.span (MvPolynomial (Fin N) L) (s : Set _) := by
    rw [hs]; exact (RingHom.mem_ker).2 hG
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hmem
  rw [is_unit_preserved_under_ring_map, ← hc, map_add_hom_poly.map_add_hom_poly_sum, map_sum]
  refine Finset.sum_eq_zero fun g hg => ?_
  have co_intertwining : ∀ d, g.coeff d ∈ Set.range (algebraMap F L) := by
    intro d
    by_cases h0 : g.coeff d = 0
    · exact ⟨0, by rw [h0, map_zero]⟩
    · exact hA _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_image.2
        ⟨d, (MvPolynomial.mem_support_iff).2 h0, rfl⟩⟩)
  have hg0 : MvPolynomial.aeval x g = 0 := by
    have h : g ∈ Submodule.span (MvPolynomial (Fin N) L) (s : Set _) := Submodule.subset_span hg
    rw [hs] at h
    exact (RingHom.mem_ker).1 h
  rw [smul_eq_mul, map_add_hom_poly.map_add_hom_poly_mul ψ _ hψ _ _ co_intertwining, map_mul, hg0, mul_zero]

end bounded_height_framework.height_valuation_transfer
