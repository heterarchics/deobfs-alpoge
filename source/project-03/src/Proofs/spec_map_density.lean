module

public import Proofs.density_approximation_uniqueness

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open CategoryTheory AlgebraicGeometry Opposite

namespace geometrically_integral_proper_over_spec

private theorem spec_map_top_open_monotone {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U V : Y.Opens} (hVU : V ≤ U) (hV : ⊤ ≤ P ⁻¹ᵁ V) : ⊤ ≤ P ⁻¹ᵁ U :=
  hV.trans ((TopologicalSpace.Opens.map P.base).map (homOfLE hVU)).le

private theorem spec_map_section_restriction_compat {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U V : Y.Opens} (hVU : V ≤ U) (s : Γ(Y, U)) (hV : ⊤ ≤ P ⁻¹ᵁ V) :
    evaluate_section P V (Y.presheaf.map (homOfLE hVU).op s) = evaluate_section P U s := by
  simp only [evaluate_section, hV, spec_map_top_open_monotone P hVU hV, ↓reduceDIte]
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private theorem spec_map_section_subtractive {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U : Y.Opens} (hU : ⊤ ≤ P ⁻¹ᵁ U) (a b : Γ(Y, U)) :
    evaluate_section P U (a - b) = evaluate_section P U a - evaluate_section P U b := by
  simp only [evaluate_section, hU, ↓reduceDIte, map_sub]

private theorem spec_map_nonvanishing_on_basic_open {Y : Scheme} (P : Spec (.of ℂ) ⟶ Y) {U : Y.Opens}
    (s : Γ(Y, U)) (hs : ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s) : evaluate_section P U s ≠ 0 := by
  rw [← spec_map_section_restriction_compat P (Y.basicOpen_le s) s hs]
  simp only [evaluate_section, hs, ↓reduceDIte]
  exact (((Y.toRingedSpace.isUnit_res_basicOpen s).map (P.appLE _ ⊤ hs).hom).map
    (Scheme.ΓSpecIso (.of ℂ)).hom.hom).ne_zero

end geometrically_integral_proper_over_spec

open geometrically_integral_proper_over_spec in
public theorem density_implies_uniqueness_instance : density_implies_uniqueness := by
  intro hD F _ A σ U t u N M hM exp_nilpotent_intertiner hN f f' h V hV h_cover_6 hf hf'
  obtain ⟨U₁, hU₁, s₁, rfl, hs₁⟩ := hf
  obtain ⟨U₂, hU₂, s₂, rfl, hs₂⟩ := hf'
  have hx₀ := nonempty_preirreducible_inter U₁.isOpen U₂.isOpen ⟨_, hU₁.some.2⟩
    ⟨_, hU₂.some.2⟩
  have hg : genericPoint A.toOver.left ∈ U₁ ⊓ U₂ :=
    ((genericPoint_spec A.toOver.left).mem_open_set_iff (U₁ ⊓ U₂).isOpen).mpr
      (by simpa using hx₀)
  have e₁ := A.toOver.left.presheaf.germ_res_apply (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
    (genericPoint A.toOver.left) hg s₁
  have e₂ := A.toOver.left.presheaf.germ_res_apply (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂))
    (genericPoint A.toOver.left) hg s₂
  by_contra kernel_nonzero
  set r := A.toOver.left.presheaf.map (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).op s₁ -
    A.toOver.left.presheaf.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op s₂ with h_r_def
  have hr : r ≠ 0 := by
    intro h0
    apply kernel_nonzero
    change A.toOver.left.presheaf.germ _ _ _ s₁ = A.toOver.left.presheaf.germ _ _ _ s₂
    rw [← e₁, ← e₂, sub_eq_zero.mp h0]
  obtain ⟨x, hx⟩ := TopologicalSpace.Opens.ne_bot_iff_nonempty _ |>.mp
    ((basicOpen_eq_bot_iff r).not.mpr hr)
  obtain ⟨z, hzV, hz⟩ := hD F A σ U t u N M hM exp_nilpotent_intertiner hN _ ⟨⟨x, hx⟩⟩ V hV h_cover_6
  have h_final_4 := spec_map_top_open_monotone _ (A.toOver.left.basicOpen_le r) hz
  apply spec_map_nonvanishing_on_basic_open _ r hz
  rw [h_r_def, spec_map_section_subtractive _ h_final_4, spec_map_section_restriction_compat _ _ _ h_final_4, spec_map_section_restriction_compat _ _ _ h_final_4,
    ← (hs₁ z hzV).2, ← (hs₂ z hzV).2, sub_self]

end bounded_height_framework.gaussian_theta_transformations
