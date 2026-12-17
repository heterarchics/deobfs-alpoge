module

public import Proofs.weierstrass_torsion_bounds_2

@[expose] public section

namespace valuation_height_bounds_4

open NumberField WeierstrassCurve

open Classical in
theorem torsion_point_weierstrass_p_embedding {L : Type} [Field L] [NumberField L] (hU : existence_of_period_pair_valuation_height_bounds_5_2)
    (hA : weierstrass_parametrization_surjective) (W : WeierstrassCurve L) (hΔ : W.Δ ≠ 0) (v : InfinitePlace L) (p : ℕ)
    (P : W.toAffine.Point) (hP : P ≠ 0) (hpP : p • P = 0) :
    ∃ (Lp : PeriodPair) (z : ℂ), period_pair_matches_invariants (W.map v.embedding) Lp ∧ z ∉ Lp.lattice ∧
      (p : ℂ) * z ∈ Lp.lattice ∧ v.embedding (P.xRep 0 + W.b₂ / 12) = Lp.weierstrassP z := by
  let _ : Algebra L ℂ := v.embedding.toAlgebra
  have delta_ne_zero_5 : (W.map v.embedding).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  obtain ⟨Lp, hLp⟩ := hU _ delta_ne_zero_5
  obtain ⟨φ, phi_comp_i_eq_s, h_phi_trans, h_phi_eval_eq⟩ := hA _ Lp hLp
  let ι : W.toAffine.Point →+ (W.map v.embedding).toAffine.Point :=
    Affine.Point.map (W' := W) (Algebra.ofId L ℂ)
  have hι : Function.Injective ι := Affine.Point.map_injective (W' := W) (Algebra.ofId L ℂ)
  obtain ⟨z, hz⟩ := phi_comp_i_eq_s (ι P)
  have norm_nonneg_z : z ∉ Lp.lattice := by
    intro h
    apply hP
    apply hι
    rw [map_zero, ← hz]
    exact (h_phi_trans z).mpr h
  refine ⟨Lp, z, hLp, norm_nonneg_z, ?_, ?_⟩
  · apply (h_phi_trans _).mp
    rw [← nsmul_eq_mul, map_nsmul, hz, ← map_nsmul, hpP, map_zero]
  · have hx := h_phi_eval_eq z norm_nonneg_z
    rw [hz] at hx
    rcases P with _ | ⟨x, y, h⟩
    · exact absurd rfl hP
    · have h_cover_3 : (ι (Affine.Point.some x y h)).xRep 0 = v.embedding x := rfl
      rw [h_cover_3, WeierstrassCurve.map_b₂] at hx
      rw [map_add, map_div₀, map_ofNat]
      change v.embedding x + _ = _
      rw [hx]
      ring

end valuation_height_bounds_4
