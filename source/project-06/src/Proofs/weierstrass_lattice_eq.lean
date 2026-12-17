module
public import Proofs.weierstrass_p_identity

@[expose] public section

namespace valuation_height_bounds_3

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private theorem weierstrassP_eq_of_g2_g3 {L L' : PeriodPair} (h₂ : L.g₂ = L'.g₂)
    (h₃ : L.g₃ = L'.g₃) (x : ℂ) : L.weierstrassP =ᶠ[𝓝[≠] x] L'.weierstrassP := by
  have hm : Meromorphic (L.weierstrassP - L'.weierstrassP) :=
    L.meromorphic_weierstrassP.sub L'.meromorphic_weierstrassP
  have h0 : meromorphicOrderAt (L.weierstrassP - L'.weierstrassP) 0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [weierstrass_p_equal_near_zero h₂ h₃] with z hz
    simp [hz]
  have hx : meromorphicOrderAt (L.weierstrassP - L'.weierstrassP) x = ⊤ := by
    by_contra kernel_nonzero
    exact (hm.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨x, kernel_nonzero⟩ 0) h0
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hx] with z hz
  exact sub_eq_zero.mp hz

private theorem lattice_le_of_g2_g3 {L L' : PeriodPair} (h₂ : L.g₂ = L'.g₂)
    (h₃ : L.g₃ = L'.g₃) : L'.lattice ≤ L.lattice := by
  intro ω hω
  by_contra hL
  have add_order_eq_n : meromorphicOrderAt L.weierstrassP ω = meromorphicOrderAt L'.weierstrassP ω :=
    meromorphicOrderAt_congr (weierstrassP_eq_of_g2_g3 h₂ h₃ ω)
  have hnn := (L.analyticOnNhd_weierstrassP ω hL).meromorphicOrderAt_nonneg
  rw [add_order_eq_n, L'.order_weierstrassP ω hω] at hnn
  exact absurd hnn (by decide)

theorem lattice_eq_of_g2_g3 {L L' : PeriodPair} (h₂ : L.g₂ = L'.g₂) (h₃ : L.g₃ = L'.g₃) :
    L.lattice = L'.lattice :=
  le_antisymm (lattice_le_of_g2_g3 h₂.symm h₃.symm) (lattice_le_of_g2_g3 h₂ h₃)

end valuation_height_bounds_3
