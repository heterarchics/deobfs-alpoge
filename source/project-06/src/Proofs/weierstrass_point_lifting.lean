module
public import Proofs.torsion_embedding_lattice
public import Proofs.alg_closed_field_iso
public import Proofs.torsion_algebraicity
public import Proofs.alg_closed_ring_hom_surj
public import Proofs.curve_point_map

@[expose] public section

namespace valuation_height_bounds_3

open WeierstrassCurve WeierstrassCurve.Affine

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

theorem reduction_mod_p_surjectivity (hU : existence_of_period_pair_valuation_height_bounds_5_2) (hF : weierstrass_p_surjectivity_and_fiber_structure) {F : Type}
    [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) {K : Type}
    [Field K] [NumberField K] (κ : K →+* ℂ) (f : F →+* K) (hf : κ.comp f = σ) {p : ℕ}
    (hp : p.Prime) {e : (Fin 2 → ZMod p) →+ (W.map σ).toAffine.Point}
    (he : is_full_p_torsion_embedding (W.map σ) p e)
    (ball_nonzero : ∀ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ),
      (∀ x, τ (κ x) = κ x) → ∃ c : ZMod p, ∀ v, point_map_of_curve_eq (τ : ℂ →+* ℂ) h (e v) = e (c • v)) :
    galois_scalar_action_on_weil_pairing (W.map f) p := by
  classical
  let L := AlgebraicClosure K
  let _ : Algebra K ℂ := κ.toAlgebra
  let ι : L →+* ℂ := (IsAlgClosed.lift (R := K) (S := L) (M := ℂ)).toRingHom
  have comp_algebra_map_2 : ι.comp (algebraMap K L) = κ := by
    ext a
    exact (IsAlgClosed.lift (R := K) (S := L) (M := ℂ)).commutes a
  have hρ : ((W.map f).baseChange L).map ι = W.map σ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, comp_algebra_map_2, WeierstrassCurve.map_map, hf]
  have : CharZero L := ι.charZero
  have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.trans ℚ K L
  have hex : ∀ T : (W.map σ).toAffine.Point, p • T = 0 → ∃ P, point_map_of_curve_eq ι hρ P = T := by
    rintro (_ | ⟨x, y, hxy⟩) hT
    · exact ⟨0, map_zero _⟩
    · obtain ⟨hx, hy⟩ := torsion_points_are_algebraic_over_Q hU hF W σ hΔ hp.pos hxy hT
      exact surjectivity_of_point_lifting ι hρ hxy hx hy
  have h_selector_def : ∀ v : Fin 2 → ZMod p, p • e v = 0 := fun v => by
    rw [← map_nsmul]
    convert map_zero e
    ext i
    simp
  choose g₀ hg₀ using fun v => hex (e v) (h_selector_def v)
  let e₀ : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure (W.map f) :=
    AddMonoidHom.mk' g₀ fun a b =>
      point_map_injective_valuation_height_bounds_5_3 ι hρ (by rw [map_add, hg₀, hg₀, hg₀, map_add])
  have he₀ : ∀ v, point_map_of_curve_eq ι hρ (e₀ v) = e v := hg₀
  refine ⟨e₀, ⟨fun a b hab => he.1 (by rw [← he₀, ← he₀, hab]), fun T hT => ?_⟩, fun g => ?_⟩
  · obtain ⟨v, boolean_component_weight⟩ := he.2 (point_map_of_curve_eq ι hρ T) (by rw [← map_nsmul, hT, map_zero])
    exact ⟨v, point_map_injective_valuation_height_bounds_5_3 ι hρ (by rw [he₀, boolean_component_weight])⟩
  · obtain ⟨τ, hτ⟩ := exists_ring_equiv_conjugating_embeddings ι (ι.comp (g : L →+* L))
    have h_norm_one : ∀ x, τ (κ x) = κ x := fun x => by
      rw [← comp_algebra_map_2]
      simp only [RingHom.comp_apply, hτ]
      exact congrArg ι (g.commutes x)
    have hW : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
      rw [WeierstrassCurve.map_map, ← hf, ← RingHom.comp_assoc]
      congr 1
      ext x
      exact h_norm_one (f x)
    obtain ⟨c, hc⟩ := ball_nonzero τ hW h_norm_one
    refine ⟨c, fun v => point_map_injective_valuation_height_bounds_5_3 ι hρ ?_⟩
    rw [← galois_equivariance_of_point_lifting (W.map f) ι hρ g (τ : ℂ →+* ℂ) hW (fun x => hτ x), he₀, he₀, hc]

end valuation_height_bounds_3
