import Proofs.bounded_submodule_norm
import Proofs.height_divisor_axioms

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace valuation_extension_existence

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]

theorem exists_valuation_strict_on_ideal (hl : height_and_divisor_axioms) : Nonempty (valuation_subring_data_reduced_basis_valuation Ω F) := by
  obtain ⟨x, hx, -⟩ := (inferInstance : alg_closed_char_zero_with_transcendental_ext Ω F).finite_type_integral_finitely_generated
  have hm : list_not_in_image Ω [x] := by
    intro u hu c e
    simp only [List.mem_singleton] at hu
    subst hu
    exact hx (e ▸ isAlgebraic_algebraMap c)
  have hd := ((hl Ω F).2.2 x hm).2
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : monomial_weight Ω ({1, x} : Finset F) = 0 := Finsupp.ext fun P => (IsEmpty.false P).elim
  rw [h0] at hd
  simp [divisor_data.degree_2] at hd

theorem finite_span_decomposition (hb : Base) (hl : height_and_divisor_axioms) (E : divisor_data Ω F)
    (hE : 2 * (genus_2 Ω F : ℤ) ≤ E.degree_2) :
    ∃ S₀ : Finset F, finset_nontrivial S₀ ∧ Submodule.span Ω (S₀ : Set F) = bounded_element_submodule Ω E ∧
      monomial_weight Ω S₀ = E := by
  have := hb.1.h_finite_dim_7 Ω F E
  have hiff := hb.1.valuation_ring_membership Ω F
  obtain ⟨P₀⟩ := exists_valuation_strict_on_ideal (Ω := Ω) (F := F) hl
  set b := Module.finBasis Ω (bounded_element_submodule Ω E)
  set S₀ : Finset F := Finset.univ.image fun i => ((b i : bounded_element_submodule Ω E) : F) with h_regulator_bound
  have hmem : ∀ s ∈ S₀, s ∈ bounded_element_submodule Ω E := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    exact (b i).2
  have h_deformation : Submodule.span Ω (S₀ : Set F) = bounded_element_submodule Ω E := by
    apply le_antisymm (Submodule.span_le.2 hmem)
    intro f hf
    have h1 : (⟨f, hf⟩ : bounded_element_submodule Ω E) ∈ Submodule.span Ω (Set.range b) := by
      rw [b.span_eq]; trivial
    have h2 := Submodule.mem_map_of_mem (f := (bounded_element_submodule Ω E).subtype) h1
    rw [← Submodule.span_image] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hrank := (hb.1.rank_decrease Ω F E P₀ hE)
  have hnz : finset_nontrivial S₀ := by
    have hpos : 0 < Module.finrank Ω (bounded_element_submodule Ω E) := by omega
    let i : Fin (Module.finrank Ω (bounded_element_submodule Ω E)) := ⟨0, hpos⟩
    refine ⟨(b i : F), Finset.mem_image_of_mem _ (Finset.mem_univ i), fun h => b.ne_zero i ?_⟩
    exact Subtype.ext h
  refine ⟨S₀, hnz, h_deformation, ?_⟩
  obtain ⟨h_reg_cond, -, ideal_restriction_norm_bound⟩ := (hl Ω F).1 S₀ hnz
  ext P
  apply le_antisymm
  · obtain ⟨s, hs, hs0, add_order_eq_n⟩ := (ideal_restriction_norm_bound P).2
    rcases (hiff E s).1 (hmem s hs) P with h | h
    · exact absurd h hs0
    · omega
  · by_contra hlt
    rw [not_le] at hlt
    have hsub : ∀ s ∈ S₀, s ∈ bounded_element_submodule Ω (E - Finsupp.single P 1) := by
      intro s hs
      refine (hiff _ s).2 fun P' => ?_
      rcases eq_or_ne P' P with rfl | kernel_nonzero
      · rcases (hiff _ s).1 (h_reg_cond s hs) P' with h | h
        · exact Or.inl h
        · right
          simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]
          omega
      · rcases (hiff E s).1 (hmem s hs) P' with h | h
        · exact Or.inl h
        · right
          simpa [Finsupp.single_apply, kernel_nonzero.symm] using h
    have := hb.1.h_finite_dim_7 Ω F (E - Finsupp.single P 1)
    have hle : bounded_element_submodule Ω E ≤ bounded_element_submodule Ω (E - Finsupp.single P 1) := h_deformation ▸ Submodule.span_le.2 hsub
    have h1 := Submodule.finrank_mono hle
    have h2 := hb.1.rank_decrease Ω F E P hE
    omega

end valuation_extension_existence

theorem valuation_extension_existence : prop_implication_chain_d_valuation_module_main_theorems := by
  intro hb hl Ω F _ _ _ _ J _ S hS
  obtain ⟨P⟩ := valuation_extension_existence.exists_valuation_strict_on_ideal (Ω := Ω) (F := F) hl
  have hsum : 0 ≤ ∑ j, (monomial_weight Ω (S j)).degree_2 := Finset.sum_nonneg fun j _ => (hS j).2.le
  have hE : divisor_data.degree_2 (Finsupp.single P (2 * (genus_2 Ω F : ℤ) + ∑ j, (monomial_weight Ω (S j)).degree_2) :
      divisor_data Ω F) = 2 * (genus_2 Ω F : ℤ) + ∑ j, (monomial_weight Ω (S j)).degree_2 := witt_vector_single_valuation _ _
  obtain ⟨S₀, hnz, h_deformation, h_forall_k_j⟩ := valuation_extension_existence.finite_span_decomposition hb hl _ (by rw [hE]; omega)
  refine ⟨S₀, fun j => ⟨hnz, (hS j).1, by rw [h_forall_k_j, h_deformation], (hS j).2, ?_⟩⟩
  rw [h_forall_k_j, hE]
  have := Finset.single_le_sum (f := fun j => (monomial_weight Ω (S j)).degree_2)
    (fun j _ => (hS j).2.le) (Finset.mem_univ j)
  omega

end bounded_height_framework.scheme_height_bounds.integral_element_structure
