module
public import Proofs.newform_cusp_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma cusp_gamma0_of_cusp_subgroup {M : ℕ} (hM : 1 ≤ M) {Γ : Subgroup SL(2, ℤ)}
    {c : OnePoint ℝ} (hc : IsCusp c Γ) : IsCusp c (Gamma0 M) := by
  have : NeZero M := ⟨by omega⟩
  have sl_condition : IsCusp c 𝒮ℒ := hc.mono (by
    rintro _ ⟨g, -, rfl⟩
    exact ⟨g, rfl⟩)
  exact sl_condition.of_isFiniteRelIndex

private noncomputable def cusp_form_restrict_level {M N : ℕ} (hM : 1 ≤ M)
    (f : CuspForm (Gamma0 M) 2)
    (hinv : ∀ γ ∈ Gamma0 N, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f) : CuspForm (Gamma0 N) 2 where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨g, hg, rfl⟩
    have h := hinv g hg
    rw [ModularForm.SL_slash] at h
    exact h
  holo' := f.holo'
  zero_at_cusps' hc := f.zero_at_cusps' (cusp_gamma0_of_cusp_subgroup hM hc)

theorem eigenform_implies_newform_level_holds : eigenform_implies_newform_level := by
  intro M N f a hM _ hf hinv
  exact ⟨cusp_form_restrict_level hM f hinv, hf⟩

end valuation_height_bounds_4
