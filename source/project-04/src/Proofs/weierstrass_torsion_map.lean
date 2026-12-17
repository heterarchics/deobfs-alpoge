module
public import Proofs.torsion_embedding_lattice
public import Proofs.algebraic_closure_automorphism_2
public import Proofs.torsion_algebraicity
public import Proofs.alg_closed_ring_hom_surj

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve WeierstrassCurve.Affine

private theorem galois_equivariance_of_point_lifting {F : Type} [Field F]
    [DecidableEq (AlgebraicClosure F)] (W : WeierstrassCurve F) (σ : F →+* ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (hW : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ)
    (τ : ℂ →+* ℂ) (h : (W.map σ).map τ = W.map σ)
    (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (hg : ∀ x, ι (g x) = τ (ι x))
    (P : (W.baseChange (AlgebraicClosure F)).toAffine.Point) :
    point_map_of_curve_eq τ h (point_map_of_curve_eq ι hW P) = point_map_of_curve_eq ι hW (Point.map (W' := W) g P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · change point_map_of_curve_eq τ h (point_map_of_curve_eq ι hW 0) = point_map_of_curve_eq ι hW (Point.map (W' := W) g 0)
    simp only [map_zero]
  · obtain ⟨h₁, e₁⟩ := nonsingular_preserved_under_curve_map ι hW hxy
    obtain ⟨h₂, e₂⟩ := nonsingular_preserved_under_curve_map τ h h₁
    obtain ⟨h₃, e₃⟩ := nonsingular_preserved_under_curve_map ι hW
      ((W.toAffine.baseChange_nonsingular g.injective x y).mpr hxy)
    rw [e₁, e₂, Point.map_some, e₃]
    simp only [Point.some.injEq]
    exact ⟨(hg x).symm, (hg y).symm⟩

private theorem weierstrass_torsion_transfer (hU : existence_of_period_pair_valuation_height_bounds_5_2) (hF : weierstrass_p_surjectivity_and_fiber_structure)
    {F : Type} [Field F] [NumberField F] [DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (hW : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ) {p : ℕ} (hp : p.Prime)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) :
    is_full_p_torsion_embedding (W.map σ) p ((point_map_of_curve_eq ι hW).comp e) := by
  refine ⟨(point_map_injective_valuation_height_bounds_5_3 ι hW).comp he.1, ?_⟩
  rintro (_ | ⟨x, y, hxy⟩) hT
  · exact zero_mem _
  obtain ⟨hx, hy⟩ := torsion_points_are_algebraic_over_Q hU hF W σ hΔ hp.pos hxy hT
  obtain ⟨x₀, rfl⟩ := RingHom.mem_range.mp (alg_closed_ring_hom_surjective_on_algebraic ι hx)
  obtain ⟨y₀, rfl⟩ := RingHom.mem_range.mp (alg_closed_ring_hom_surjective_on_algebraic ι hy)
  have hxy' := hxy
  rw [← hW] at hxy'
  have h₀ := (((W.baseChange (AlgebraicClosure F)).toAffine.map_nonsingular ι.injective x₀ y₀).1
    hxy')
  obtain ⟨h₁, e₁⟩ := nonsingular_preserved_under_curve_map ι hW h₀
  have hP : point_map_of_curve_eq ι hW (.some x₀ y₀ h₀) = .some (ι x₀) (ι y₀) hxy := e₁
  have hp₀ : p • (Point.some x₀ y₀ h₀ : (W.baseChange (AlgebraicClosure F)).toAffine.Point) = 0 :=
    point_map_injective_valuation_height_bounds_5_3 ι hW (by rw [map_nsmul, hP, hT, map_zero])
  obtain ⟨a, ha⟩ := he.2 _ hp₀
  exact ⟨a, by rw [AddMonoidHom.comp_apply, ha, hP]⟩

theorem weierstrass_torsion_isomorphism_compat (hU : existence_of_period_pair_valuation_height_bounds_5_2) (hF : weierstrass_p_surjectivity_and_fiber_structure) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0) (delta_ne_zero : W₂.Δ ≠ 0)
    (σ : F →+* ℂ) {p : ℕ} (hp : p.Prime) (h : weierstrass_curves_isogenous_at_prime W₁ W₂ p) :
    ∃ (e₁ : (Fin 2 → ZMod p) →+ (W₁.map σ).toAffine.Point)
      (e₂ : (Fin 2 → ZMod p) →+ (W₂.map σ).toAffine.Point),
      is_full_p_torsion_embedding (W₁.map σ) p e₁ ∧ is_full_p_torsion_embedding (W₂.map σ) p e₂ ∧
      ∀ (τ : ℂ ≃+* ℂ) (h₁ : (W₁.map σ).map (τ : ℂ →+* ℂ) = W₁.map σ)
        (h₂ : (W₂.map σ).map (τ : ℂ →+* ℂ) = W₂.map σ), (τ : ℂ →+* ℂ).comp σ = σ →
        ∀ a b, point_map_of_curve_eq (τ : ℂ →+* ℂ) h₁ (e₁ a) = e₁ b →
          point_map_of_curve_eq (τ : ℂ →+* ℂ) h₂ (e₂ a) = e₂ b := by
  classical
  obtain ⟨e₁, e₂, hb₁, hb₂, hc⟩ := h
  let _ : Algebra F ℂ := σ.toAlgebra
  let ι : AlgebraicClosure F →+* ℂ := (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).toRingHom
  have hι : ι.comp (algebraMap F _) = σ := by
    ext x
    exact (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).commutes x
  have hW (W : WeierstrassCurve F) : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hι]
  refine ⟨(point_map_of_curve_eq ι (hW W₁)).comp e₁, (point_map_of_curve_eq ι (hW W₂)).comp e₂,
    weierstrass_torsion_transfer hU hF W₁ hΔ₁ σ ι (hW W₁) hp e₁ hb₁,
    weierstrass_torsion_transfer hU hF W₂ delta_ne_zero σ ι (hW W₂) hp e₂ hb₂, ?_⟩
  intro τ h₁ h₂ hτ a b hab
  obtain ⟨g, hg⟩ := extend_automorphism_to_algebraic_closure σ ι hι τ hτ
  simp only [AddMonoidHom.comp_apply] at hab ⊢
  rw [galois_equivariance_of_point_lifting W₁ σ ι (hW W₁) _ h₁ g hg] at hab
  rw [galois_equivariance_of_point_lifting W₂ σ ι (hW W₂) _ h₂ g hg]
  exact congrArg _ (hc g a b (point_map_injective_valuation_height_bounds_5_3 ι (hW W₁) hab))

end valuation_height_bounds_4
