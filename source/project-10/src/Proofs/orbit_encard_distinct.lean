module
public import Proofs.cusp_form_integral_decay

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem orbit_encard_implies_distinct_orbit_condition {M : ℕ} {a : ℕ → ℤ} {c : ℕ} {L : PeriodPair} {k : ℕ} {w : ℂ}
    (hk : (k : ℕ∞) ≤ {x : MulAction.orbitRel.Quotient (Gamma0 M) ℍ |
      ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * period_function a τ - w ∈ L.lattice}.encard) :
    distinct_orbit_condition M a c L k w := by
  obtain ⟨t, height_one_spectrum_of_maximal, main_approximation_existence_e7_padic_matrix_and_dense_action⟩ := Set.exists_subset_encard_eq hk
  have htf : t.Finite := Set.finite_of_encard_eq_coe main_approximation_existence_e7_padic_matrix_and_dense_action
  have hcard : Nat.card t = k := by
    rw [Nat.card_coe_set_eq]
    exact_mod_cast htf.cast_ncard_eq.trans main_approximation_existence_e7_padic_matrix_and_dense_action
  have : Finite t := htf.to_subtype
  let e : Fin k ≃ t := (finCongr hcard.symm).trans (Finite.equivFin t).symm
  have hmem : ∀ i, ∃ τ : ℍ, Quotient.mk'' τ = (e i : MulAction.orbitRel.Quotient (Gamma0 M) ℍ) ∧
      c * period_function a τ - w ∈ L.lattice := fun i => height_one_spectrum_of_maximal (e i).2
  choose τ hτ using hmem
  refine ⟨τ, fun i => (hτ i).2, fun i j γ hγ h => ?_⟩
  have hq : (Quotient.mk'' (τ j) : MulAction.orbitRel.Quotient (Gamma0 M) ℍ) =
      Quotient.mk'' (τ i) := by
    apply Quotient.sound'
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact ⟨⟨γ, hγ⟩, h⟩
  rw [(hτ i).1, (hτ j).1] at hq
  exact e.injective (Subtype.ext hq).symm

end valuation_height_bounds_4
