import Proofs.section_divisibility

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace bounded_height_framework.main_multivariable_approximation.open_immersion_and_ideal_sheaf_lifting

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}}

theorem null_stellate_factorization {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : ideal_sheaf_smooth_resolution.normalized_blowup π J)
    {A A' : Subalgebra k K} (h_le_a : A ≤ A') {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (left_kernel_of_one_minus_eps : ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_a).toRingHom) ≫ ι)
    {W : X'.Opens} (applied_2 : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤))
    (hC : divisibility_condition_on_sections π ι am l W hW) :
    ∃ ρ : Spec Γ(X', W) ⟶ Spec (CommRingCat.of A'), ρ ≫ ι' = applied_2.fromSpec := by
  classical
  set θ : A →+* Γ(X', W) := (section_map_from_spec_open π ι W hW).hom with h_theta_def
  obtain ⟨hnz, log_height_division_bound⟩ := hC
  have hmem : ∀ m, u m * (am l : K) ∈ A := fun m => by rw [hua m]; exact (am m).2
  have hs : ∀ m, ∃ s : Γ(X', W), θ (am m) = θ (am l) * s := fun m => log_height_division_bound m
  choose s hs using hs
  obtain ⟨ψ, hψ⟩ := extend_ring_hom_from_subalgebra h_le_a u hu (am l) (by exact_mod_cast ha) hmem hgen θ
    hnz s (fun m => by
      have : (⟨u m * (am l : K), hmem m⟩ : A) = am m := Subtype.ext (hua m)
      rw [this, hs m, mul_comm])
  refine ⟨Spec.map (CommRingCat.ofHom ψ), ?_⟩
  have hg : ideal_sheaf_smooth_resolution.locally_principal_ideal (J.comap (applied_2.fromSpec ≫ π)) := by
    rw [← spec_map_section_composes_with π ι W applied_2 hW]
    refine principal_ideal_implies_jacobian_condition J _ (θ (am l)) hnz ?_
    rw [show section_map_from_spec_open π ι W hW = CommRingCat.ofHom θ from rfl, ideal_sheaf_pullback_naturality, left_kernel_of_one_minus_eps,
      Ideal.map_span, ← Set.range_comp]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨m, rfl⟩
      exact Ideal.mem_span_singleton.mpr (log_height_division_bound m)
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨l, rfl⟩
  refine lifting_uniqueness_open_immersion_and_ideal_sheaf_lifting hπ hg ?_ rfl
  rw [Category.assoc, hι', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]
  exact spec_map_section_composes_with π ι W applied_2 hW

theorem point_lifts_through_spec_map {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : ideal_sheaf_smooth_resolution.normalized_blowup π J)
    {A A' : Subalgebra k K} (h_le_a : A ≤ A') {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (left_kernel_of_one_minus_eps : ideal_sheaf_pullback_open_immersion_and_ideal_sheaf_lifting J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_a).toRingHom) ≫ ι)
    {W : X'.Opens} (applied_2 : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤))
    (hC : divisibility_condition_on_sections π ι am l W hW) {x' : X'} (hx : x' ∈ W) : ∃ q, ι'.base q = x' := by
  obtain ⟨ρ, hρ⟩ := null_stellate_factorization hπ h_le_a left_kernel_of_one_minus_eps u hu l hua hgen ha hι' applied_2 hW hC
  have hx' : x' ∈ Set.range applied_2.fromSpec.base := by rw [applied_2.range_fromSpec]; exact hx
  obtain ⟨y, rfl⟩ := hx'
  exact ⟨ρ.base y, by rw [← hρ]; rfl⟩

end bounded_height_framework.main_multivariable_approximation.open_immersion_and_ideal_sheaf_lifting
