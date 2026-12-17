import Mathlib

namespace ideal_sheaf_smooth_resolution

open Set TopologicalSpace

theorem irreducible_component_membership {X : Type*} [TopologicalSpace X]
    {T V : Set X} (hT : IsIrreducible T) (h_irred_component_closed : IsClosed T) (hV : IsOpen V)
    (h_cover_17 : V.Nonempty) (mem_v : V ⊆ T) : T ∈ irreducibleComponents X := by
  refine ⟨hT, ?_⟩
  intro S hS hTS
  show S ⊆ T
  intro s hs
  have h_moment_condition : (S ∩ V).Nonempty := by
    obtain ⟨w, hw⟩ := h_cover_17
    exact ⟨w, hTS (mem_v hw), hw⟩
  have eval2_homogeneous_scaling_compatible_embedding_lifting : s ∈ closure V := by
    rw [mem_closure_iff]
    intro o ho hso
    obtain ⟨z, _, hz⟩ := hS.2 o V ho hV ⟨s, hs, hso⟩ h_moment_condition
    exact ⟨z, hz⟩
  have hsub : closure V ⊆ T := by
    rw [← h_irred_component_closed.closure_eq]
    exact closure_mono mem_v
  exact hsub eval2_homogeneous_scaling_compatible_embedding_lifting

theorem preimage_irreducible_under_inducing {X W : Type*} [TopologicalSpace X]
    [TopologicalSpace W] {f : X → W} (hf : Topology.IsInducing f) {T : Set W}
    (hT : IsIrreducible T) (h_symplectic_invariance : T ⊆ Set.range f) : IsIrreducible (f ⁻¹' T) := by
  obtain ⟨t, ht⟩ := hT.nonempty
  obtain ⟨x0, hx0⟩ := h_symplectic_invariance ht
  subst hx0
  refine ⟨⟨x0, ht⟩, ?_⟩
  intro u v hu frame_derivative_formula hu' hv'
  obtain ⟨U, hU, rfl⟩ := hf.isOpen_iff.mp hu
  obtain ⟨V, hV, rfl⟩ := hf.isOpen_iff.mp frame_derivative_formula
  obtain ⟨a, imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := hu'
  obtain ⟨b, hb1, hb2⟩ := hv'
  obtain ⟨w, hw1, exists_lift_with_decomposition⟩ := hT.2 U V hU hV ⟨f a, imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ ⟨f b, hb1, hb2⟩
  obtain ⟨y, rfl⟩ := h_symplectic_invariance hw1
  exact ⟨y, hw1, exists_lift_with_decomposition⟩

theorem union_of_irreducible_components_closed {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] {𝒜 : Set (Set X)} (h𝒜 : ∀ C ∈ 𝒜, C ∈ irreducibleComponents X) :
    IsClosed (⋃₀ 𝒜) := by
  have hfin : (irreducibleComponents X).Finite := NoetherianSpace.finite_irreducibleComponents ..
  have hsub : 𝒜 ⊆ irreducibleComponents X := fun C hC => h𝒜 C hC
  rw [Set.sUnion_eq_biUnion]
  exact (hfin.subset hsub).isClosed_biUnion
    (fun C hC => isClosed_of_mem_irreducibleComponents _ (h𝒜 C hC))

theorem union_of_irreducible_components_open {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X]
    (hsep : ∀ C₁ ∈ irreducibleComponents X, ∀ C₂ ∈ irreducibleComponents X,
      (C₁ ∩ C₂).Nonempty → C₁ = C₂)
    {𝒜 : Set (Set X)} (h𝒜 : ∀ C ∈ 𝒜, C ∈ irreducibleComponents X) :
    IsOpen (⋃₀ 𝒜) := by
  have key : (⋃₀ 𝒜)ᶜ = ⋃₀ (irreducibleComponents X \ 𝒜) := by
    apply Set.Subset.antisymm
    · intro y hy
      refine ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents .., ?_⟩,
        mem_irreducibleComponent ..⟩
      intro hmem
      exact hy ⟨irreducibleComponent y, hmem, mem_irreducibleComponent ..⟩
    · intro y hyc
      obtain ⟨C, ⟨hC, hCA⟩, h_c_exists_3⟩ := hyc
      show y ∉ ⋃₀ 𝒜
      intro hy
      obtain ⟨D, hD, h_approx_growth⟩ := hy
      have heq : C = D := hsep C hC D (h𝒜 D hD) ⟨y, h_c_exists_3, h_approx_growth⟩
      rw [heq] at hCA
      exact hCA hD
  rw [← isClosed_compl_iff, key]
  exact union_of_irreducible_components_closed (fun C hC => hC.1)

theorem irreducible_components_meet_is_equal (X : AlgebraicGeometry.Scheme)
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x)) {C₁ C₂ : Set X}
    (h₁ : C₁ ∈ irreducibleComponents X) (h₂ : C₂ ∈ irreducibleComponents X)
    {x : X} (hx₁ : x ∈ C₁) (hx₂ : x ∈ C₂) : C₁ = C₂ := by
  have := hX x
  obtain ⟨ξ₁, hg₁⟩ := QuasiSober.sober h₁.1 (isClosed_of_mem_irreducibleComponents _ h₁)
  obtain ⟨ξ₂, hg₂⟩ := QuasiSober.sober h₂.1 (isClosed_of_mem_irreducibleComponents _ h₂)
  have h_sober_point_2 : closure {ξ₁} = C₁ := hg₁
  have term_psobfq : closure {ξ₂} = C₂ := hg₂
  have hrange : Set.range (X.fromSpecStalk x).base = {y | y ⤳ x} :=
    AlgebraicGeometry.Scheme.range_fromSpecStalk ..
  have hm₁ : ξ₁ ∈ Set.range (X.fromSpecStalk x).base := by
    rw [hrange]
    exact specializes_iff_mem_closure.mpr (by rw [h_sober_point_2]; exact hx₁)
  have hm₂ : ξ₂ ∈ Set.range (X.fromSpecStalk x).base := by
    rw [hrange]
    exact specializes_iff_mem_closure.mpr (by rw [term_psobfq]; exact hx₂)
  have hcont : Continuous (X.fromSpecStalk x).base := (X.fromSpecStalk x).continuous
  have stalk_irreducible : IsIrreducible (Set.univ : Set (PrimeSpectrum (X.presheaf.stalk x))) :=
    IrreducibleSpace.isIrreducible_univ ..
  have h_zero_locus_prop : IsIrreducible (Set.range (X.fromSpecStalk x).base) := by
    rw [← Set.image_univ]
    exact stalk_irreducible.image _ hcont.continuousOn
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsIrreducible (closure (Set.range (X.fromSpecStalk x).base)) := h_zero_locus_prop.closure
  have hs₁ : C₁ ⊆ closure (Set.range (X.fromSpecStalk x).base) := by
    rw [← h_sober_point_2]
    exact closure_mono (Set.singleton_subset_iff.mpr hm₁)
  have hs₂ : C₂ ⊆ closure (Set.range (X.fromSpecStalk x).base) := by
    rw [← term_psobfq]
    exact closure_mono (Set.singleton_subset_iff.mpr hm₂)
  have e₁ : closure (Set.range (X.fromSpecStalk x).base) ⊆ C₁ := h₁.2 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hs₁
  have e₂ : closure (Set.range (X.fromSpecStalk x).base) ⊆ C₂ := h₂.2 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hs₂
  exact Set.Subset.antisymm (hs₁.trans e₂) (hs₂.trans e₁)

theorem irreducible_components_distinct_are_disjoint (X : AlgebraicGeometry.Scheme)
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x)) {C₁ C₂ : Set X}
    (h₁ : C₁ ∈ irreducibleComponents X) (h₂ : C₂ ∈ irreducibleComponents X)
    (kernel_nonzero : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact kernel_nonzero (irreducible_components_meet_is_equal X hX h₁ h₂ hx₁ hx₂)

end ideal_sheaf_smooth_resolution
