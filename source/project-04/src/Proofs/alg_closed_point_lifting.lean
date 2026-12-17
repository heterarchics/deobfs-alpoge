module
public import Proofs.det_over_linear_form
public import Proofs.alg_closed_field_iso
public import Proofs.torsion_algebraicity
public import Proofs.alg_closed_ring_hom_surj
public import Proofs.zeta_eisenstein_identities
public import Proofs.weierstrass_p_differential

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] {W : WeierstrassCurve F}

private theorem alg_closed_point_lift {L : Type} [Field L] [IsAlgClosed L] (ι : L →+* ℂ)
    {W₀ : WeierstrassCurve L} {W' : WeierstrassCurve ℂ} (hW : W₀.map ι = W')
    {x y : ℂ} (hxy : W'.toAffine.Nonsingular x y) (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    ∃ P, point_map_of_curve_eq ι hW P = .some x y hxy := by
  subst hW
  obtain ⟨x', rfl⟩ := alg_closed_ring_hom_surjective_on_algebraic ι hx
  obtain ⟨y', rfl⟩ := alg_closed_ring_hom_surjective_on_algebraic ι hy
  exact ⟨.some x' y' ((W₀.toAffine.map_nonsingular ι.injective x' y').1 hxy), rfl⟩

private theorem galois_torsor_commutes {E : Type} [Field E] (W₁ : WeierstrassCurve E)
    {W' : WeierstrassCurve ℂ} (ι : AlgebraicClosure E →+* ℂ)
    (hι : (W₁.baseChange (AlgebraicClosure E)).map ι = W')
    (g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (τ : ℂ →+* ℂ) (hτ : W'.map τ = W')
    (tau_embedding_eq : ∀ x, τ (ι x) = ι (g x)) (P : weierstrass_points_algebraic_closure W₁) :
    point_map_of_curve_eq τ hτ (point_map_of_curve_eq ι hι P) = point_map_of_curve_eq ι hι (galois_action_morphism_group W₁ g P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
      (((congrArg _ (map_zero (galois_action_morphism_group W₁ g))).trans (map_zero _)).symm))
  · obtain ⟨h₁, e₁⟩ := nonsingular_preserved_under_curve_map ι hι hxy
    obtain ⟨h₂, e₂⟩ := nonsingular_preserved_under_curve_map τ hτ h₁
    obtain ⟨h₃, hg⟩ : ∃ h₃, galois_action_morphism_group W₁ g (.some x y hxy) = .some (g x) (g y) h₃ := ⟨_, rfl⟩
    obtain ⟨h₄, e₄⟩ := nonsingular_preserved_under_curve_map ι hι h₃
    rw [e₁, e₂, hg, e₄]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨tau_embedding_eq x, tau_embedding_eq y⟩

theorem exists_lifting_point_same_order (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) (f : F →+* K) (κ : K →+* ℂ)
    (hf : κ.comp f = σ) (P : (W.map σ).toAffine.Point) (hP : 0 < addOrderOf P)
    (hstab : ∀ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ), (∀ x, τ (κ x) = κ x) →
      point_map_of_curve_eq (τ : ℂ →+* ℂ) h P ∈ AddSubgroup.zmultiples P) :
    ∃ T : weierstrass_points_algebraic_closure (W.map f), addOrderOf T = addOrderOf P ∧
      ∀ g, galois_action_morphism_group (W.map f) g T ∈ AddSubgroup.zmultiples T := by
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
  obtain ⟨T, hT⟩ : ∃ T, point_map_of_curve_eq ι hρ T = P := by
    rcases P with _ | ⟨x, y, hxy⟩
    · exact ⟨0, map_zero _⟩
    · obtain ⟨hx, hy⟩ := torsion_points_are_algebraic_over_Q existence_of_period_pair_valuation_height_bounds_5_3 weierstrass_p_main_result
        W σ hΔ hP hxy (addOrderOf_nsmul_eq_zero _)
      exact alg_closed_point_lift ι hρ hxy hx hy
  subst hT
  refine ⟨T, addOrderOf_injective _ (point_map_injective_valuation_height_bounds_5_3 ι hρ) T |>.symm, fun g => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_ring_equiv_conjugating_embeddings ι (ι.comp (g : L →+* L))
  have h_norm_one : ∀ x, τ (κ x) = κ x := fun x => by
    rw [← comp_algebra_map_2]
    simp only [RingHom.comp_apply, hτ]
    exact congrArg ι (g.commutes x)
  have hW : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
    rw [WeierstrassCurve.map_map, ← hf, ← RingHom.comp_assoc]
    congr 1
    ext x
    exact h_norm_one (f x)
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hstab τ hW h_norm_one)
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, point_map_injective_valuation_height_bounds_5_3 ι hρ ?_⟩
  rw [map_zsmul, hk, galois_torsor_commutes (W.map f) ι hρ g (τ : ℂ →+* ℂ) hW
    (fun x => hτ x)]

theorem addOrder_bounded_by_function {B : ℕ → ℕ} (hB : add_order_bound_j_invariant_torsion B) (hΔ : W.Δ ≠ 0) (preservation : cm_by_integer_multiplication W)
    (σ : F →+* ℂ) (f : F →+* K) (κ : K →+* ℂ) (hf : κ.comp f = σ) {m : ℕ} (hm : finrank ℚ K ≤ m)
    (P : (W.map σ).toAffine.Point) (hP : 0 < addOrderOf P)
    (hstab : ∀ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ), (∀ x, τ (κ x) = κ x) →
      point_map_of_curve_eq (τ : ℂ →+* ℂ) h P ∈ AddSubgroup.zmultiples P) :
    addOrderOf P ≤ B m := by
  obtain ⟨T, hT, hTs⟩ := exists_lifting_point_same_order hΔ σ f κ hf P hP hstab
  have flat_section : (W.map f).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero f).2 hΔ
  have h_int_mul_property : cm_by_integer_multiplication (W.map f) := fun σ' L hL α hα =>
    preservation (σ'.comp f) L (by rwa [WeierstrassCurve.map_map] at hL) α hα
  exact hT ▸ hB K (W.map f) T m flat_section h_int_mul_property hm hTs

end valuation_height_bounds_4.entropy_structure
