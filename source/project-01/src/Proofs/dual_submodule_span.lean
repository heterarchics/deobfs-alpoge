module
public import Proofs.dual_property_symmetry
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.RingTheory.Finiteness.Subalgebra

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
namespace dual_valuation_properties
namespace dual_submodule_span
open Module

section
variable {K F₁ F₂ F : Type} [Field K] [Field F₁] [Field F₂] [Field F] [Algebra K F₁] [Algebra K F₂] [Algebra K F]

def dual_span_set (i₁ : F₁ →ₐ[K] F) (i₂ : F₂ →ₐ[K] F) (K₀ : IntermediateField K F₂) (W : Submodule K F₁) : Set F :=
  {z | ∃ a ∈ W, ∃ k : K₀, z = i₁ a * i₂ k}

def dual_submodule_dual_submodule_span (i₁ : F₁ →ₐ[K] F) (i₂ : F₂ →ₐ[K] F) (K₀ : IntermediateField K F₂) (W : Submodule K F₁) :
    Submodule K F :=
  Submodule.span K (dual_span_set i₁ i₂ K₀ W)

variable (i₁ : F₁ →ₐ[K] F) (i₂ : F₂ →ₐ[K] F) (K₀ : IntermediateField K F₂)

theorem dual_submodule_monotone_dual_submodule_span {W W' : Submodule K F₁} (h : W ≤ W') : dual_submodule_dual_submodule_span i₁ i₂ K₀ W ≤ dual_submodule_dual_submodule_span i₁ i₂ K₀ W' :=
  Submodule.span_mono fun _ ⟨a, ha, k, hz⟩ => ⟨a, h ha, k, hz⟩

theorem dual_submodule_mul {W W' : Submodule K F₁} {y y' : F} (hy : y ∈ dual_submodule_dual_submodule_span i₁ i₂ K₀ W)
    (hy' : y' ∈ dual_submodule_dual_submodule_span i₁ i₂ K₀ W') : y * y' ∈ dual_submodule_dual_submodule_span i₁ i₂ K₀ (W * W') := by
  have h := Submodule.mul_mem_mul hy hy'
  rw [dual_submodule_dual_submodule_span, dual_submodule_dual_submodule_span, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨z, ⟨a, ha, k, rfl⟩, z', ⟨a', ha', k', rfl⟩, rfl⟩
  refine ⟨a * a', Submodule.mul_mem_mul ha ha', k * k', ?_⟩
  rw [show ((k * k' : K₀) : F₂) = k * k' from rfl]
  simp only [map_mul]
  ring

theorem adjoin_element_in_dual {y : F} (hy : y ∈ Algebra.adjoin K (Set.range i₁ ∪ i₂ '' (K₀ : Set F₂))) :
    ∃ W : Submodule K F₁, W.FG ∧ y ∈ dual_submodule_dual_submodule_span i₁ i₂ K₀ W := by
  have one_mem : i₁ 1 * i₂ ((1 : K₀) : F₂) ∈ dual_submodule_dual_submodule_span i₁ i₂ K₀ (K ∙ 1) :=
    Submodule.subset_span ⟨1, Submodule.mem_span_singleton_self 1, 1, rfl⟩
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨k, hk, rfl⟩
    · refine ⟨K ∙ a, Submodule.fg_span_singleton a,
        Submodule.subset_span ⟨a, Submodule.mem_span_singleton_self a, 1, by simp⟩⟩
    · refine ⟨K ∙ 1, Submodule.fg_span_singleton 1,
        Submodule.subset_span ⟨1, Submodule.mem_span_singleton_self 1, ⟨k, hk⟩, by simp⟩⟩
  | algebraMap c =>
    refine ⟨K ∙ 1, Submodule.fg_span_singleton 1, ?_⟩
    have h := Submodule.smul_mem _ c one_mem
    simpa [Algebra.algebraMap_eq_smul_one] using h
  | add x y _ _ hx hy =>
    obtain ⟨W, hW, hx⟩ := hx
    obtain ⟨W', hW', hy⟩ := hy
    exact ⟨W ⊔ W', hW.sup hW', add_mem (dual_submodule_monotone_dual_submodule_span i₁ i₂ K₀ le_sup_left hx)
      (dual_submodule_monotone_dual_submodule_span i₁ i₂ K₀ le_sup_right hy)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨W, hW, hx⟩ := hx
    obtain ⟨W', hW', hy⟩ := hy
    exact ⟨W * W', hW.mul hW', dual_submodule_mul i₁ i₂ K₀ hx hy⟩

theorem dual_element_basis_expansion {W : Submodule K F₁} {ι : Type} [Fintype ι] (β : Basis ι K W) {y : F}
    (hy : y ∈ dual_submodule_dual_submodule_span i₁ i₂ K₀ W) : ∃ ρ : ι → K₀, y = ∑ l, i₁ (β l) * i₂ (ρ l) := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, k, rfl⟩ := hz
    refine ⟨fun l => β.repr ⟨a, ha⟩ l • k, ?_⟩
    have ha' : a = ∑ l, β.repr ⟨a, ha⟩ l • (β l : F₁) := by
      have h := congrArg Subtype.val (β.sum_repr ⟨a, ha⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      exact h.symm
    conv_lhs => rw [ha']
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show ((β.repr ⟨a, ha⟩ l • k : K₀) : F₂) = β.repr ⟨a, ha⟩ l • (k : F₂) from rfl, map_smul, map_smul,
      Algebra.smul_def, Algebra.smul_def]
    ring
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨ρ, rfl⟩ := hx
    obtain ⟨ρ', rfl⟩ := hy
    refine ⟨ρ + ρ', ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show ((ρ + ρ') l : F₂) = ρ l + ρ' l from rfl, map_add, mul_add]
  | smul c x _ hx =>
    obtain ⟨ρ, rfl⟩ := hx
    refine ⟨c • ρ, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show ((c • ρ) l : F₂) = c • (ρ l : F₂) from rfl, map_smul, mul_smul_comm]

theorem linear_independence_dual (hC : commuting_square_compatible (algebraMap K F₂) (algebraMap K F₁) (i₂ : F₂ →+* F) (i₁ : F₁ →+* F))
    {d : ℕ} {β : Fin d → F₁} (hβ : LinearIndependent K β) {w : Fin d → F₂}
    (hw : ∑ l, i₂ (w l) * i₁ (β l) = 0) : w = 0 := by
  unfold commuting_square_compatible at hC
  have e : (algebraMap K F₁).toAlgebra = ‹Algebra K F₁› := Algebra.algebra_ext _ _ fun _ => rfl
  have h := hC.2.1 d β
  rw [e] at h
  letI : Algebra F₂ F := (i₂ : F₂ →+* F).toAlgebra
  have h' := h hβ
  funext l
  exact Fintype.linearIndependent_iff.1 h' w hw l

end
end dual_submodule_span

open dual_submodule_span in
public theorem dual_is_proper : dual_submodule_span := by
  intro K F₁ F₂ F _ _ _ _ _ _ _ i₁ i₂ K₀ hC n x hx hind f hf
  classical
  set S := Set.range i₁ ∪ i₂ '' (K₀ : Set F₂)
  have fraction_surj : ∀ j, ∃ r ∈ Algebra.adjoin K S, ∃ s ∈ Algebra.adjoin K S, s ≠ 0 ∧ x j = r / s := by
    intro j
    obtain ⟨r, hr, s, hs, h⟩ := IntermediateField.mem_adjoin_iff_div.1 (hx j)
    by_cases hs0 : s = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by rw [h, hs0, div_zero, div_one]⟩
    · exact ⟨r, hr, s, hs, hs0, h⟩
  choose r hr s hs hs0 hrs using fraction_surj
  have zero_character_bounded_denominator : ∏ j, s j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hs0 j
  have q_pair : ∀ j, (∏ j, s j) * x j ∈ Algebra.adjoin K S := by
    intro j
    rw [hrs j, ← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ j)]
    have h : s j * (∏ k ∈ Finset.univ.erase j, s k) * (r j / s j) = (∏ k ∈ Finset.univ.erase j, s k) * r j := by
      field_simp [hs0 j]
    rw [h]
    exact mul_mem (prod_mem fun k _ => hs k) (hr j)
  choose W h_fg hWx using fun j => adjoin_element_in_dual i₁ i₂ K₀ (q_pair j)
  haveI : Module.Finite K (⨆ j, W j : Submodule K F₁) :=
    Module.Finite.iff_fg.2 (Submodule.fg_iSup _ h_fg)
  set β := Module.finBasis K (⨆ j, W j : Submodule K F₁)
  choose ρ hρ using fun j => dual_element_basis_expansion i₁ i₂ K₀ β (dual_submodule_monotone_dual_submodule_span i₁ i₂ K₀ (le_iSup W j) (hWx j))
  have hβ : LinearIndependent K fun l => ((β l : (⨆ j, W j : Submodule K F₁)) : F₁) :=
    β.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hsum : ∀ w : Fin n → F₂, (∏ j, s j) * ∑ j, i₂ (w j) * x j =
      ∑ l, i₂ (∑ j, w j * (ρ j l : F₂)) * i₁ (β l) := by
    intro w
    rw [Finset.mul_sum]
    simp_rw [mul_left_comm (∏ j, s j), hρ, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have hrel : ∀ w : Fin n → F₂, ∑ j, i₂ (w j) * x j = 0 → ∀ l, ∑ j, w j * (ρ j l : F₂) = 0 := by
    intro w hw l
    have h := linear_independence_dual i₁ i₂ hC hβ (w := fun l => ∑ j, w j * (ρ j l : F₂))
      (by rw [← hsum, hw, mul_zero])
    exact congrFun h l
  have hrows : LinearIndependent K₀ fun j l => ρ j l := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ l, ∑ j, (c j : F₂) * (ρ j l : F₂) = 0 := by
      intro l
      have h := congrArg (fun v => ((v l : K₀) : F₂)) hc
      simpa [Finset.sum_apply] using h
    have h0 : ∑ j, i₂ (c j : F₂) * x j = 0 := by
      have h := hsum fun j => (c j : F₂)
      simp only [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, map_zero, zero_mul, Finset.sum_const_zero] at h
      exact (mul_eq_zero.1 h).resolve_left zero_character_bounded_denominator
    exact congrFun (hind c h0)
  have h_sum_equiv_galois : LinearIndependent F₂ fun j => algebraMap K₀ F₂ ∘ fun l => ρ j l :=
    linearIndependent_algebraMap_comp_iff.2 hrows
  funext j
  refine Fintype.linearIndependent_iff.1 h_sum_equiv_galois f ?_ j
  funext l
  simpa [Finset.sum_apply] using hrel f hf l

end dual_valuation_properties
end bounded_height_framework_2.gaussian_theta_transformations.Dual
