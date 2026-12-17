import Proofs.transcendental_degree_conjectures

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable

open Module IntermediateField derivation_extension_lattice_reduction

namespace galois_invariant_subfield_characterizations

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

theorem fixed_points_in_base_field {μ : Ω} : μ ∈ finite_set_of_pullbacks Ω F ↔ ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω']
    [Algebra Ω' F'] [IsAlgClosed Ω'] (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F'), compatible_field_extension i.toRingHom j →
      compatible_field_extension e.toRingHom j' → i μ = e μ := Iff.rfl

theorem mem_characterization_galois_invariant_subfield_characterizations_3 {f : F} : f ∈ galois_invariant_subfield Ω F ↔ ∀ (j : F ≃+* F) (σ : Ω ≃ₐ[ℂ] Ω),
    (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) → j f = f := Iff.rfl

theorem compatible_pair_from_automorphism [alg_closed_char_zero_with_transcendental_ext Ω F] (τ : Ω ≃ₐ[ℂ] Ω) (j : F ≃+* F)
    (h : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (τ c)) :
    compatible_field_extension (τ : Ω →ₐ[ℂ] Ω).toRingHom (j : F →+* F) where
  comm := h
  gen := eq_top_iff.2 fun x _ => subset_adjoin _ _ ⟨j.symm x, by simp⟩
  free := by
    obtain ⟨x, hx, -⟩ := ‹alg_closed_char_zero_with_transcendental_ext Ω F›.finite_type_integral_finitely_generated
    exact ⟨j.symm x, by simpa using hx⟩

theorem fixed_by_compatible_automorphism_galois_invariant_subfield_characterizations_2 [alg_closed_char_zero_with_transcendental_ext Ω F] {μ : Ω} (hμ : μ ∈ finite_set_of_pullbacks Ω F) (τ : Ω ≃ₐ[ℂ] Ω) (j : F ≃+* F)
    (h : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (τ c)) : τ μ = μ := by
  have := ‹alg_closed_char_zero_with_transcendental_ext Ω F›.h_alg_closed
  exact (fixed_points_in_base_field.1 hμ Ω F (AlgEquiv.refl : Ω ≃ₐ[ℂ] Ω) τ (RingEquiv.refl F) j
    (compatible_pair_from_automorphism _ _ fun _ => rfl) (compatible_pair_from_automorphism τ j h)).symm

theorem extend_automorphism_to_F (hd : ramification_height) {g : ℕ} (hG : good_hypothesis Ω F g) (hg : 3 ≤ g)
    (σ : Ω ≃ₐ[finite_set_of_pullbacks Ω F] Ω) : ∃ j : F ≃+* F, ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c) :=
  hd g Ω F hG (by omega) σ.toRingEquiv fun μ hμ => σ.commutes ⟨μ, hμ⟩

theorem fixed_by_compatible_automorphism_galois_invariant_subfield_characterizations_3 {f : F} (hf : f ∈ galois_invariant_subfield Ω F) (σ : Ω ≃ₐ[finite_set_of_pullbacks Ω F] Ω) (j : F ≃+* F)
    (h : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) : j f = f :=
  mem_characterization_galois_invariant_subfield_characterizations_3.1 hf j (σ.restrictScalars ℂ) h

theorem unique_extension_of_automorphism (trivial_aut_cond : ∀ j : F ≃ₐ[Ω] F, j = 1) (σ : Ω ≃ₐ[finite_set_of_pullbacks Ω F] Ω) (j₁ j₂ : F ≃+* F)
    (h₁ : ∀ c, j₁ (algebraMap Ω F c) = algebraMap Ω F (σ c))
    (h₂ : ∀ c, j₂ (algebraMap Ω F c) = algebraMap Ω F (σ c)) (x : F) : j₁ x = j₂ x := by
  have e : ∀ c, (j₁.symm.trans j₂) (algebraMap Ω F c) = algebraMap Ω F c := by
    intro c
    have : j₁.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := by
      rw [RingEquiv.symm_apply_eq, h₁, AlgEquiv.apply_symm_apply]
    rw [RingEquiv.trans_apply, this, h₂, AlgEquiv.apply_symm_apply]
  have := congrArg (fun φ : F ≃ₐ[Ω] F => φ (j₁ x)) (trivial_aut_cond (AlgEquiv.ofRingEquiv (f := j₁.symm.trans j₂) e))
  simp only [AlgEquiv.ofRingEquiv_apply, RingEquiv.trans_apply, RingEquiv.symm_apply_apply,
    AlgEquiv.one_apply] at this
  exact this.symm

theorem algebraMap_mem_iff_x (hk : main_prop_structure) {g : ℕ} (hg : 3 ≤ g) (hG : good_hypothesis Ω F g) (c : Ω) :
    algebraMap Ω F c ∈ galois_invariant_subfield Ω F ↔ c ∈ finite_set_of_pullbacks Ω F := by
  have := hG.def_X
  have := hG.def_X.h_alg_closed
  refine ⟨fun h => (hk.intermediate_field_fixed_point ℂ Ω ⊥ (finite_set_of_pullbacks Ω F)).2 inferInstance c fun σ => ?_, fun hc =>
    mem_characterization_galois_invariant_subfield_characterizations_3.2 fun j τ h => by rw [h, fixed_by_compatible_automorphism_galois_invariant_subfield_characterizations_2 hc τ j h]⟩
  obtain ⟨j, hj⟩ := extend_automorphism_to_F hk.descend hG hg σ
  have := fixed_by_compatible_automorphism_galois_invariant_subfield_characterizations_3 h σ j hj
  rw [hj] at this
  exact (algebraMap Ω F).injective this

theorem linear_independent_of_coefficient_independence (hk : main_prop_structure) {g : ℕ} (hg : 3 ≤ g) (hG : good_hypothesis Ω F g) (ι : Type) [Fintype ι] (f : ι → F)
    (hf : ∀ l, f l ∈ galois_invariant_subfield Ω F)
    (hM : ∀ c : ι → Ω, (∀ l, c l ∈ finite_set_of_pullbacks Ω F) → ∑ l, c l • f l = 0 → c = 0) : LinearIndependent Ω f := by
  classical
  have := hG.def_X
  have := hG.def_X.h_alg_closed
  rw [Fintype.linearIndependent_iff]
  suffices H : ∀ n, ∀ c : ι → Ω, (Finset.univ.filter fun l => c l ≠ 0).card ≤ n →
      ∑ l, c l • f l = 0 → c = 0 by
    intro c hc
    exact congrFun (H _ c le_rfl hc)
  intro n
  induction n with
  | zero =>
    intro c hn _
    ext l
    by_contra h
    have : l ∈ Finset.univ.filter fun l => c l ≠ 0 := by simpa using h
    simp_all
  | succ n ih =>
    intro c hn hc
    by_contra kernel_nonzero
    obtain ⟨l₀, hl₀⟩ := Function.ne_iff.1 kernel_nonzero
    let c' : ι → Ω := fun l => (c l₀)⁻¹ * c l
    have h_ratio_bound_7 : ∑ l, c' l • f l = 0 := by
      simp only [c', mul_smul, ← Finset.smul_sum, hc, smul_zero]
    have h1 : c' l₀ = 1 := inv_mul_cancel₀ hl₀
    have hfix : ∀ l, c' l ∈ finite_set_of_pullbacks Ω F := by
      have hd : ∀ σ : Ω ≃ₐ[finite_set_of_pullbacks Ω F] Ω, (fun l => σ (c' l) - c' l) = 0 := by
        intro σ
        obtain ⟨j, hj⟩ := extend_automorphism_to_F hk.descend hG hg σ
        refine ih _ ?_ ?_
        · calc _ ≤ ((Finset.univ.filter fun l => c l ≠ 0).erase l₀).card := by
                apply Finset.card_le_card
                intro l hl
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hl ⊢
                refine ⟨fun h => hl (by subst h; simp [h1]), fun h => hl ?_⟩
                simp [c', h]
            _ ≤ n := by
                rw [Finset.card_erase_of_mem (by simpa using hl₀)]
                omega
        · have e1 : ∑ l, σ (c' l) • f l = 0 := by
            have := congrArg j h_ratio_bound_7
            rw [map_sum, map_zero] at this
            rw [← this]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Algebra.smul_def, Algebra.smul_def, map_mul j, hj, fixed_by_compatible_automorphism_galois_invariant_subfield_characterizations_3 (hf l) σ j hj]
          simp only [sub_smul, Finset.sum_sub_distrib, e1, h_ratio_bound_7, sub_zero]
      intro l
      exact (hk.intermediate_field_fixed_point ℂ Ω ⊥ _).2 inferInstance _ fun σ => sub_eq_zero.1 (congrFun (hd σ) l)
    have := congrFun (hM c' hfix h_ratio_bound_7) l₀
    rw [h1] at this
    exact one_ne_zero this

theorem span_G_is_top (hk : main_prop_structure) (frame_derivative_formula : frame_transfer_conjecture) {g : ℕ} (hg : 3 ≤ g) (hG : good_hypothesis Ω F g) :
    Submodule.span Ω (galois_invariant_subfield Ω F : Set F) = ⊤ := by
  classical
  have := hG.def_X
  have := hG.def_X.h_alg_closed
  have := hG.alg
  have trivial_aut_cond : ∀ j : F ≃ₐ[Ω] F, j = 1 := by
    obtain ⟨x, hx, -⟩ := ‹alg_closed_char_zero_with_transcendental_ext Ω F›.finite_type_integral_finitely_generated
    obtain ⟨D, hD⟩ := hk.def_X.exists_derivation_unit Ω F x fun c h => hx (by rw [h]; exact isAlgebraic_algebraMap c)
    exact hk.trivial_aut_cond Ω F ⟨x, D, hD⟩ (hG.v_rank_eq_g ▸ hg)
      (frame_derivative_formula g hg Ω F hG Ω F (AlgEquiv.refl : Ω ≃ₐ[ℂ] Ω) (RingEquiv.refl F)
        (compatible_pair_from_automorphism _ _ fun _ => rfl) _)
  choose ρ hρ using fun σ : Ω ≃ₐ[finite_set_of_pullbacks Ω F] Ω => extend_automorphism_to_F hk.descend hG hg σ
  have hmul : ∀ σ τ x, ρ (σ * τ) x = ρ σ (ρ τ x) := fun σ τ x =>
    unique_extension_of_automorphism trivial_aut_cond (σ * τ) (ρ (σ * τ)) ((ρ τ).trans (ρ σ)) (hρ _) (fun c => by
      rw [RingEquiv.trans_apply, hρ, hρ, AlgEquiv.mul_apply]) x
  have huniv : ∀ u : F, (∀ σ, ρ σ u = u) → u ∈ galois_invariant_subfield Ω F := by
    intro u hu
    refine mem_characterization_galois_invariant_subfield_characterizations_3.2 fun j τ h => ?_
    let τ' : Ω ≃ₐ[finite_set_of_pullbacks Ω F] Ω := AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) fun μ => fixed_by_compatible_automorphism_galois_invariant_subfield_characterizations_2 μ.2 τ j h
    rw [unique_extension_of_automorphism trivial_aut_cond τ' j (ρ τ') h (hρ τ') u, hu]
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨s, hs⟩ := hk.basis_decomposition_implies_property Ω F f
  have hfix : ∀ σ : Ω ≃ₐ[finite_set_of_pullbacks Ω F] Ω, (∀ c ∈ s, σ c = c) → ρ σ f = f := by
    intro σ hσ
    obtain ⟨j, hj, differentiability_of_specific_matrix_map⟩ := hs σ.toRingEquiv hσ
    rw [← unique_extension_of_automorphism trivial_aut_cond σ j (ρ σ) hj (hρ σ) f, differentiability_of_specific_matrix_map]
  let K : IntermediateField (finite_set_of_pullbacks Ω F) Ω := adjoin (finite_set_of_pullbacks Ω F) (s : Set Ω)
  have : FiniteDimensional (finite_set_of_pullbacks Ω F) K :=
    finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let E := K →ₐ[finite_set_of_pullbacks Ω F] Ω
  let _ : Fintype E := Fintype.ofFinite E
  have : IsAlgClosure (finite_set_of_pullbacks Ω F) Ω := ⟨inferInstance, inferInstance⟩
  let ext : E → Ω ≃ₐ[finite_set_of_pullbacks Ω F] Ω := fun e =>
    AlgEquiv.ofBijective (e.liftNormal Ω) (Algebra.IsAlgebraic.algHom_bijective _)
  have group_morphism_eq_of_hom_eq : ∀ (e : E) (x : K), ext e x = e x := fun e x => by
    have := e.liftNormal_commutes Ω x
    simp only [IntermediateField.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
    exact this
  have not_indep_x : ∀ σ₁ σ₂ : Ω ≃ₐ[finite_set_of_pullbacks Ω F] Ω, (∀ x ∈ K, σ₁ x = σ₂ x) → ∀ x ∈ K,
      ρ σ₁ (algebraMap Ω F x * f) = ρ σ₂ (algebraMap Ω F x * f) := by
    intro σ₁ σ₂ h x hx
    have e : σ₁ = σ₂ * (σ₂⁻¹ * σ₁) := by rw [mul_inv_cancel_left]
    have hK : ∀ y ∈ K, (σ₂⁻¹ * σ₁) y = y := fun y hy => by
      rw [AlgEquiv.mul_apply, h y hy, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    rw [e, hmul, map_mul, hρ, hK x hx, hfix _ fun c hc => hK c (subset_adjoin _ _ hc)]
  have hT : ∀ c : K, (∑ e : E, ρ (ext e) (algebraMap Ω F c * f)) ∈ galois_invariant_subfield Ω F := by
    intro c
    refine huniv _ fun τ => ?_
    rw [map_sum]
    simp_rw [← hmul]
    let π : E ≃ E :=
      { toFun := fun e => (τ : Ω →ₐ[finite_set_of_pullbacks Ω F] Ω).comp e
        invFun := fun e => (τ.symm : Ω →ₐ[finite_set_of_pullbacks Ω F] Ω).comp e
        left_inv := fun e => AlgHom.ext fun x => by simp
        right_inv := fun e => AlgHom.ext fun x => by simp }
    refine Fintype.sum_equiv π _ _ fun e => not_indep_x _ _ (fun x hx => ?_) c c.2
    rw [AlgEquiv.mul_apply]
    exact (congrArg τ (group_morphism_eq_of_hom_eq e ⟨x, hx⟩)).trans (group_morphism_eq_of_hom_eq (π e) ⟨x, hx⟩).symm
  let v : K → E → Ω := fun c e => e c
  have hV : Submodule.span Ω (Set.range v) = ⊤ := by
    by_contra kernel_nonzero
    obtain ⟨φ, phi_bound, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 kernel_nonzero)
    apply phi_bound
    have hli := (linearIndependent_monoidHom K Ω).comp (fun e : E => e.toRingHom.toMonoidHom)
      fun e₁ e₂ h => AlgHom.ext fun x => DFunLike.congr_fun h x
    rw [Fintype.linearIndependent_iff] at hli
    have ha := hli (fun e => φ fun e' => if e = e' then 1 else 0) (by
      funext c
      have := hφ (Submodule.subset_span ⟨c, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
      simpa [v, mul_comm] using this)
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [ha]
  let Λ : (E → Ω) →ₗ[Ω] F := ∑ e : E, (LinearMap.proj e : (E → Ω) →ₗ[Ω] Ω).smulRight (ρ (ext e) f)
  have hΛ : ∀ a : E → Ω, Λ a = ∑ e : E, a e • ρ (ext e) f := fun a => by simp [Λ]
  have hle : Submodule.span Ω (Set.range v) ≤ (Submodule.span Ω (galois_invariant_subfield Ω F : Set F)).comap Λ := by
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine Submodule.subset_span ?_
    have e : Λ (v c) = ∑ e : E, ρ (ext e) (algebraMap Ω F c * f) := by
      rw [hΛ]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_mul, hρ, group_morphism_eq_of_hom_eq, Algebra.smul_def]
    rw [e]
    exact hT c
  have := hle (hV ▸ Submodule.mem_top : Pi.single K.val 1 ∈ Submodule.span Ω (Set.range v))
  rw [Submodule.mem_comap, hΛ] at this
  simpa [Pi.single_apply, hfix (ext K.val) fun c hc => (group_morphism_eq_of_hom_eq K.val ⟨c, subset_adjoin _ _ hc⟩)] using this

end galois_invariant_subfield_characterizations

theorem dual_basis_from_derivations : phi_property := by
  intro hk frame_derivative_formula g hg Ω F _ _ _ _ hG
  exact ⟨galois_invariant_subfield_characterizations.algebraMap_mem_iff_x hk hg hG, galois_invariant_subfield_characterizations.span_G_is_top hk frame_derivative_formula hg hG,
    fun ι _ f hf hM => galois_invariant_subfield_characterizations.linear_independent_of_coefficient_independence hk hg hG ι f hf hM⟩

end bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable
