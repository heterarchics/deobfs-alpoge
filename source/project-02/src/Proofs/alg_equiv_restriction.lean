import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace single_hypothesis_implication_result

theorem alg_equiv_fixes_intermediate_field {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {B : IntermediateField K Ω}
    (γ : Ω ≃ₐ[B] Ω) {a : Ω} (ha : a ∈ B) : γ a = a :=
  γ.commutes ⟨a, ha⟩

def finsupp_comap_index {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {A B : IntermediateField K Ω}
    (h : A ≤ B) : (Ω ≃ₐ[B] Ω) →* (Ω ≃ₐ[A] Ω) where
  toFun γ := AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun a => alg_equiv_fixes_intermediate_field γ (h a.2)
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

theorem derivation_restrict_coe {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {A B : IntermediateField K Ω}
    (h : A ≤ B) (γ : Ω ≃ₐ[B] Ω) (a : Ω) : finsupp_comap_index h γ a = γ a := rfl

theorem transcendence_preservation {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsAlgClosed Ω] (z : F)
    (hz : ∀ c : Ω, z ≠ algebraMap Ω F c) : Transcendental Ω z := by
  intro ha
  have hi := ha.isIntegral
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one Ω z
    (IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible hi))
  exact hz c hc.symm

theorem finite_dimensional_sup_of_valuations {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {ι : Type} [Finite ι]
    (N : ι → finite_intermediate_fields L t) :
    FiniteDimensional L⟮t⟯ (⨆ i, (N i).1 : IntermediateField L⟮t⟯ Ω) := by
  have : ∀ i, FiniteDimensional L⟮t⟯ (N i).1 := fun i => (N i).2
  exact IntermediateField.finiteDimensional_iSup_of_finite

end single_hypothesis_implication_result

theorem single_hypothesis_implication_result : scheme_structure_implies_restricted_galois_action := by
  intro k L Ω F _ _ _ _ _ _ t ht C Φ
  have := ht.closed
  choose tag_of h_pos_zero_two using C.cont
  refine ⟨?_, ?_⟩
  ·
    let valuation_bound_submodule : IntermediateField L⟮t⟯ Ω := ⨆ u : Φ, (tag_of u.1).1
    have h0 : FiniteDimensional L⟮t⟯ valuation_bound_submodule := single_hypothesis_implication_result.finite_dimensional_sup_of_valuations fun u : Φ => tag_of u.1
    have := C.N.2
    let N' : finite_intermediate_fields L t := ⟨C.N.1 ⊔ valuation_bound_submodule, IntermediateField.finiteDimensional_sup _ _⟩
    have hle : C.N.1 ≤ N'.1 := le_sup_left
    refine ⟨⟨N', C.X, C.ρ.comp (single_hypothesis_implication_result.finsupp_comap_index hle), fun γ c => C.aeval_intertwining _ c, fun γ => C.fix _,
      fun f => ⟨tag_of f, fun γ hγ => h_pos_zero_two f _ hγ⟩⟩, rfl, hle, fun γ u hu => ?_⟩
    show C.ρ (single_hypothesis_implication_result.finsupp_comap_index hle γ) u = u
    refine h_pos_zero_two u _ fun a ha => ?_
    rw [single_hypothesis_implication_result.derivation_restrict_coe]
    refine single_hypothesis_implication_result.alg_equiv_fixes_intermediate_field γ ?_
    exact le_sup_right (a := C.N.1) ((le_iSup (fun u : Φ => (tag_of u.1).1) ⟨u, hu⟩) ha)
  · intro b w z hw
    have hnc : ∀ c : Ω, z ≠ algebraMap Ω F c := by
      intro c hc
      have := (hw c).2
      rw [hc, sub_self, map_zero] at this
      exact absurd this (ne_of_lt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    have pred_trace := single_hypothesis_implication_result.transcendence_preservation z hnc
    have hfin : FiniteDimensional Ω⟮z⟯ F := (k.def_X.derivation_negativity_degree Ω F z hnc).1
    obtain ⟨n, v, hinj, hlist⟩ := k.transc_val_prop L Ω F b.1 (k.implies_scheme_height_bounds_3 ht b) z pred_trace hfin
    have hs : ∀ i j : Fin (n + 1), ∃ f : F, i ≠ j → v i f ≠ v j f := by
      intro i j
      by_cases hij : i = j
      · exact ⟨0, fun h => absurd hij h⟩
      · by_contra hc
        push Not at hc
        exact hij (hinj (Valuation.ext fun f => (hc f).2))
    choose sep hsep using hs
    let S : Finset F :=
      insert z (Finset.univ.image fun p : Fin (n + 1) × Fin (n + 1) => sep p.1 p.2)
    refine ⟨⟨⨆ f : S, (tag_of f.1).1, single_hypothesis_implication_result.finite_dimensional_sup_of_valuations fun f : S => tag_of f.1⟩,
      fun γ hγ alg_hom_result => ?_⟩
    have hfix : ∀ f ∈ S, C.ρ γ f = f := fun f hf =>
      h_pos_zero_two f γ fun a ha => hγ a ((le_iSup (fun f : S => (tag_of f.1).1) ⟨f, hf⟩) ha)
    let w' : Valuation F ℝ≥0 := w.comap (C.ρ γ : F →+* F)
    have hg : valuation_subring_condition_Frame b.1 w' z := by
      intro c
      have hz : C.ρ γ z = z := hfix z (Finset.mem_insert_self _ _)
      have hb : b.1 (γ c) = b.1 c := (alg_hom_result c).symm
      refine ⟨?_, ?_⟩
      · simp only [w', Valuation.comap_apply, RingEquiv.coe_toRingHom]
        rw [C.aeval_intertwining, (hw _).1, hb]
      · simp only [w', Valuation.comap_apply, RingEquiv.coe_toRingHom]
        rw [map_sub, C.aeval_intertwining, hz, (hw _).2, hb]
    obtain ⟨i, hi⟩ := (hlist w').1 hg
    obtain ⟨j, hj⟩ := (hlist w).1 hw
    have hij : i = j := by
      by_contra kernel_nonzero
      apply hsep i j kernel_nonzero
      rw [hi, hj]
      simp only [w', Valuation.comap_apply, RingEquiv.coe_toRingHom]
      rw [hfix]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
    intro f
    have := congrArg (fun v : Valuation F ℝ≥0 => v f) (hi.symm.trans (hij ▸ hj))
    simpa [w', Valuation.comap_apply, RingEquiv.coe_toRingHom] using this

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
