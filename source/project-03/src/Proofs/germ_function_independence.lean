module
public import Proofs.germ_linear_independence

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open CategoryTheory AlgebraicGeometry

private lemma restriction_compatibility_of_sections {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {W U : Y.Opens} (hWU : W ≤ U) (hP : ⊤ ≤ P ⁻¹ᵁ W) (s : Γ(Y, U)) :
    geometrically_integral_proper_over_spec.evaluate_section P W (Y.presheaf.map (homOfLE hWU).op s) =
      geometrically_integral_proper_over_spec.evaluate_section P U s := by
  have h_product_bound_6 : ⊤ ≤ P ⁻¹ᵁ U := fun y hy => hWU (hP hy)
  unfold geometrically_integral_proper_over_spec.evaluate_section
  simp only [hP, h_product_bound_6, ↓reduceDIte]
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private lemma germ_to_function_field_compat {Y : Scheme} [IrreducibleSpace Y] {W U : Y.Opens}
    [Nonempty W] [Nonempty U] (hWU : W ≤ U) (s : Γ(Y, U)) :
    (Y.germToFunctionField W).hom (Y.presheaf.map (homOfLE hWU).op s) =
      (Y.germToFunctionField U).hom s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ _

theorem linear_independence_implies_function_independence : implies_main_result_gaussian_theta_transformations := by
  intro construction_bound F _ A σ U t u N M hM hu hN n c f h V hV h_cover_6 hf complex_sign_to_zmod2 hsum
  choose bounded_vanishing_limit h_upper_bound_6 s hs integrality_under_hasse_derivative_property using complex_sign_to_zmod2
  obtain ⟨z0, norm_nonneg_z⟩ := h_cover_6
  let pt : Spec (.of ℂ) := default
  let x0 : A.toOver.left := (Additive.toMul (A.scaled_period_map u N M z0)).left.base pt
  have hx0 : ∀ k, x0 ∈ bounded_vanishing_limit k := fun k =>
    (integrality_under_hasse_derivative_property k z0 norm_nonneg_z).1 (show pt ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)
  let S : A.toOver.left.Opens :=
    ⟨⋂ k, (bounded_vanishing_limit k : Set A.toOver.left), isOpen_iInter_of_finite fun k => (bounded_vanishing_limit k).isOpen⟩
  obtain ⟨W, applied, affine_open_mem, h_tau_3⟩ := exists_isAffineOpen_mem_and_subset (U := S) (Set.mem_iInter.2 hx0)
  have hWU : ∀ k, W ≤ bounded_vanishing_limit k := fun k x hx => Set.mem_iInter.1 (h_tau_3 hx) k
  have term_unhnmm : Nonempty W := ⟨⟨x0, affine_open_mem⟩⟩
  let s' : Fin n → Γ(A.toOver.left, W) := fun k =>
    A.toOver.left.presheaf.map (homOfLE (hWU k)).op (s k)
  let V' := V ∩ {z | ⊤ ≤ (Additive.toMul (A.scaled_period_map u N M z)).left ⁻¹ᵁ W}
  have hcont : Continuous fun z : Fin A.dim → ℂ => N.mulVec (((M : ℂ)⁻¹) • z) :=
    Continuous.matrix_mulVec continuous_const (continuous_const_smul _)
  have h_is_open_v_prime : IsOpen V' := hV.inter ((hu.complex_analytic_subalgebra_discriminant_fiber_algebra W 0).1.preimage hcont)
  have h_z_ne_zero : z0 ∈ V' := by
    refine ⟨norm_nonneg_z, ?_⟩
    intro y _
    obtain rfl : y = pt := Subsingleton.elim (α := ↥(Spec (CommRingCat.of ℂ))) y pt
    exact affine_open_mem
  refine construction_bound F A σ U t u N M hM hu hN W term_unhnmm applied V' h_is_open_v_prime ⟨z0, h_z_ne_zero⟩ (fun z hz => hz.2) n c s'
    ?_ ?_
  · have germ_eq_f : (fun k => (A.toOver.left.germToFunctionField W).hom (s' k)) = f :=
      funext fun k => (germ_to_function_field_compat (hWU k) (s k)).trans (hs k)
    rw [germ_eq_f]
    exact hf
  · intro z hz
    calc ∑ k, c k * geometrically_integral_proper_over_spec.evaluate_section (Additive.toMul (A.scaled_period_map u N M z)).left W (s' k)
        = ∑ k, c k * h k z := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [(integrality_under_hasse_derivative_property k z hz.1).2]
          exact congrArg (c k * ·) (restriction_compatibility_of_sections _ (hWU k) hz.2 (s k))
      _ = 0 := hsum z hz.1

end bounded_height_framework.gaussian_theta_transformations
