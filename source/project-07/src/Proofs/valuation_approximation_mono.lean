module
public import Proofs.hasse_invariant_eisenstein

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [Field L] [Algebra F L]

def valuation_approximation_condition_valuation_height_bounds_5_3 {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) {Ω : Type} [Field Ω] [Algebra L Ω]
    (ν : AddValuation Ω (WithTop ℝ)) (κ : cyclotomic_subring p →+* L) (x : Ω) (g : SL(2, ℤ)) (Λ : ℝ) :
    Prop :=
  ∀ (k : Fin 3) (a : Fin 2 → ZMod p) (β : ℕ → cyclotomic_subring p), a ≠ 0 →
    qparam_expansion_property p p (fun τ => power_of_twelve_p k p *
      scaled_weierstrass_triple k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a) τ) (fun i => β i) →
    ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
      ν (algebraMap L Ω ((power_of_twelve_p k p : L) * hasse_invariant_component e k a) * x ^ p -
        ∑ i ∈ Finset.range (D + 1), algebraMap L Ω (κ (β i)) * x ^ i)

theorem valuation_approximation_condition_valuation_height_bounds_5_3.mono {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {Ω : Type} [Field Ω] [Algebra L Ω]
    {ν : AddValuation Ω (WithTop ℝ)} {κ : cyclotomic_subring p →+* L} {x : Ω} {g : SL(2, ℤ)}
    {Λ Λ' : ℝ} (h : valuation_approximation_condition_valuation_height_bounds_5_3 e ν κ x g Λ) (hΛ : Λ' ≤ Λ) : valuation_approximation_condition_valuation_height_bounds_5_3 e ν κ x g Λ' := by
  intro k a β ha hβ
  obtain ⟨D₀, hD⟩ := h k a β ha hβ
  exact ⟨D₀, fun D h_eventually_2 => le_trans (WithTop.coe_le_coe.2 hΛ) (hD D h_eventually_2)⟩

end valuation_height_bounds_4
