module
public import Proofs.torsion_embedding_lattice
public import Proofs.alg_closed_field_iso
public import Proofs.torsion_algebraicity
public import Proofs.alg_closed_ring_hom_surj

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve WeierstrassCurve.Affine
open scoped MatrixGroups

private theorem surjectivity_of_point_lifting {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (ι : K →+* ℂ) {W₀ : WeierstrassCurve K} {W' : WeierstrassCurve ℂ} (hW : W₀.map ι = W')
    {x y : ℂ} (hxy : W'.toAffine.Nonsingular x y) (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    ∃ P, point_map_of_curve_eq ι hW P = .some x y hxy := by
  subst hW
  obtain ⟨x', rfl⟩ := alg_closed_ring_hom_surjective_on_algebraic ι hx
  obtain ⟨y', rfl⟩ := alg_closed_ring_hom_surjective_on_algebraic ι hy
  exact ⟨.some x' y' ((W₀.toAffine.map_nonsingular ι.injective x' y').1 hxy), rfl⟩

open scoped Classical in
private theorem galois_equivariance_of_point_lifting {F : Type} [Field F] (W : WeierstrassCurve F)
    {W' : WeierstrassCurve ℂ} (ι : AlgebraicClosure F →+* ℂ)
    (hι : (W.baseChange (AlgebraicClosure F)).map ι = W')
    (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (τ : ℂ →+* ℂ) (hτ : W'.map τ = W')
    (tau_embedding_eq : ∀ x, τ (ι x) = ι (g x)) (P : weierstrass_points_algebraic_closure W) :
    point_map_of_curve_eq τ hτ (point_map_of_curve_eq ι hι P) = point_map_of_curve_eq ι hι (galois_action_on_weierstrass_points W g P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
      (((congrArg _ (map_zero (galois_action_on_weierstrass_points W g))).trans (map_zero _)).symm))
  · obtain ⟨h₁, e₁⟩ := nonsingular_preserved_under_curve_map ι hι hxy
    obtain ⟨h₂, e₂⟩ := nonsingular_preserved_under_curve_map τ hτ h₁
    obtain ⟨h₃, hg⟩ : ∃ h₃, galois_action_on_weierstrass_points W g (.some x y hxy) = .some (g x) (g y) h₃ := ⟨_, rfl⟩
    obtain ⟨h₄, e₄⟩ := nonsingular_preserved_under_curve_map ι hι h₃
    rw [e₁, e₂, hg, e₄]
    simp only [Point.some.injEq]
    exact ⟨tau_embedding_eq x, tau_embedding_eq y⟩

theorem weierstrass_curve_torsion_SL2_action (hU : existence_of_period_pair_valuation_height_bounds_5_2) (hF : weierstrass_p_surjectivity_and_fiber_structure) {F : Type}
    [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) {p : ℕ}
    (hp : p.Prime) (h : galois_equivariant_torsion_embedding W p) :
    ∃ e : (Fin 2 → ZMod p) →+ (W.map σ).toAffine.Point, is_full_p_torsion_embedding (W.map σ) p e ∧
      ∀ g : SL(2, ZMod p), ∃ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ),
        (τ : ℂ →+* ℂ).comp σ = σ ∧ ∀ v,
          point_map_of_curve_eq (τ : ℂ →+* ℂ) h (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v) := by
  classical
  let K := AlgebraicClosure F
  let _ : Algebra F ℂ := σ.toAlgebra
  let ι : K →+* ℂ := (IsAlgClosed.lift (R := F) (S := K) (M := ℂ)).toRingHom
  have comp_algebra_map : ι.comp (algebraMap F K) = σ := by
    ext a
    exact (IsAlgClosed.lift (R := F) (S := K) (M := ℂ)).commutes a
  have hρ : (W.baseChange K).map ι = W.map σ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, comp_algebra_map]
  have : CharZero K := ι.charZero
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  obtain ⟨e₀, ⟨he₀, hr₀⟩, hg₀⟩ := h
  refine ⟨(point_map_of_curve_eq ι hρ).comp e₀, ⟨(point_map_injective_valuation_height_bounds_5_3 ι hρ).comp he₀, ?_⟩, ?_⟩
  · rintro (_ | ⟨x, y, hxy⟩) hT
    · exact ⟨0, map_zero _⟩
    · obtain ⟨hx, hy⟩ := torsion_points_are_algebraic_over_Q hU hF W σ hΔ hp.pos hxy hT
      obtain ⟨P, hP⟩ := surjectivity_of_point_lifting ι hρ hxy hx hy
      have hpP : p • P = 0 :=
        point_map_injective_valuation_height_bounds_5_3 ι hρ (by rw [map_nsmul, hP, map_zero]; exact hT)
      obtain ⟨v, boolean_component_weight⟩ := hr₀ P hpP
      exact ⟨v, by simp [boolean_component_weight, hP]⟩
  · intro g
    obtain ⟨g', hg'⟩ := hg₀ g
    obtain ⟨τ, hτ⟩ := exists_ring_equiv_conjugating_embeddings ι (ι.comp (g' : K →+* K))
    have h_tau_fixes_map : (τ : ℂ →+* ℂ).comp σ = σ := by
      ext a
      rw [← comp_algebra_map]
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, hτ]
      exact congrArg ι (g'.commutes a)
    have hW : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
      rw [WeierstrassCurve.map_map, h_tau_fixes_map]
    refine ⟨τ, hW, h_tau_fixes_map, fun v => ?_⟩
    simp only [AddMonoidHom.comp_apply]
    rw [galois_equivariance_of_point_lifting W ι hρ g' (τ : ℂ →+* ℂ) hW (fun x => hτ x), hg' v]

end valuation_height_bounds_4
