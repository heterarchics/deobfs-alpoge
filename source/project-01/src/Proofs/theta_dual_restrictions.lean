module
public import Proofs.dual_valuation_props

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
namespace dual_map_restrictions

section Group
variable {E H : Type} [Field E] [Algebra dual_algebraic_closure_Q E] [AddCommGroup H] (Θ : galois_module_structure_dual_space_heights E H)

theorem theta_t_zero_eq_one (x : E) : Θ.t 0 x = x := by
  have h := Θ.moderate_growth_add 0 0 x
  rw [add_zero] at h
  exact ((Θ.t 0).injective h).symm

theorem theta_r_zero_in_base_field : ∃ c : dual_algebraic_closure_Q, algebraMap dual_algebraic_closure_Q E c = Θ.r 0 :=
  Θ.const 0 (zero_mem _)

theorem theta_dual_inequality {G₀ G₁ G₀' galois_group_eq : AddSubgroup H} (h₀ : Θ.galois_descent_fixed_subgroup G₀ G₀') (h₁ : Θ.galois_descent_fixed_subgroup G₁ galois_group_eq)
    (hle : G₀ ≤ G₁) : galois_group_eq ≤ G₀' := fun m hm =>
  (h₀.2 m).2 fun l hl => (h₁.2 m).1 hm l (hle hl)

end Group

section Restrict
variable {Φ A : Type} [Field Φ] [Algebra dual_algebraic_closure_Q Φ] [Field A] [Algebra dual_algebraic_closure_Q A]

def restrict_algebra_map_to_intermediate_field (F : IntermediateField dual_algebraic_closure_Q Φ) (f : A →ₐ[dual_algebraic_closure_Q] Φ) (h : ∀ x, f x ∈ F) : A →ₐ[dual_algebraic_closure_Q] F where
  toFun x := ⟨f x, h x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)
  commutes' c := Subtype.ext (by simp)

end Restrict

theorem linear_independent_coefficient_criterion {K A : Type} [Field K] [Field A] (f : K →+* A) {n : ℕ}
    (x : Fin n → A) :
    (letI := f.toAlgebra; LinearIndependent K x) ↔ ∀ g : Fin n → K, ∑ i, f (g i) * x i = 0 → ∀ i, g i = 0 := by
  letI := f.toAlgebra
  rw [Fintype.linearIndependent_iff]
  simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra]

theorem equivalence_preserved_under_restriction {E Φ F₁ F₂ : Type} [Field E] [Algebra dual_algebraic_closure_Q E] [Field Φ] [Algebra dual_algebraic_closure_Q Φ] [Field F₁]
    [Algebra dual_algebraic_closure_Q F₁] [Field F₂] [Algebra dual_algebraic_closure_Q F₂] (i₁ i₂ : E →ₐ[dual_algebraic_closure_Q] Φ) (j₁ : F₁ →ₐ[dual_algebraic_closure_Q] E)
    (j₂ : F₂ →ₐ[dual_algebraic_closure_Q] E) (H_product_rule : dual_algebra_compatibility i₁ i₂) (F : IntermediateField dual_algebraic_closure_Q Φ)
    (hF : F = IntermediateField.adjoin dual_algebraic_closure_Q (Set.range (i₁.comp j₁) ∪ Set.range (i₂.comp j₂)))
    (h₁ : ∀ x, i₁.comp j₁ x ∈ F) (h₂ : ∀ x, i₂.comp j₂ x ∈ F) :
    dual_algebra_compatibility (restrict_algebra_map_to_intermediate_field F (i₁.comp j₁) h₁) (restrict_algebra_map_to_intermediate_field F (i₂.comp j₂) h₂) := by
  subst hF
  obtain ⟨-, hind, -⟩ := H_product_rule
  refine ⟨RingHom.ext fun c => by
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.coe_toRingHom, AlgHom.commutes,
      AlgHom.commutes], ?_, ?_⟩
  · intro n x hx
    have hx₁ := (linear_independent_coefficient_criterion _ x).1 hx
    have hE : ∀ g : Fin n → dual_algebraic_closure_Q, ∑ i, algebraMap dual_algebraic_closure_Q E (g i) * j₁ (x i) = 0 → ∀ i, g i = 0 := by
      intro g hg
      refine hx₁ g (j₁.toRingHom.injective ?_)
      simpa [map_sum] using hg
    have h := (linear_independent_coefficient_criterion _ _).1
      (hind n (j₁ ∘ x) ((linear_independent_coefficient_criterion _ _).2 hE))
    refine (linear_independent_coefficient_criterion _ _).2 fun g hg i => ?_
    have hg' := congrArg Subtype.val hg
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_zero] at hg'
    have := h (j₂ ∘ g) hg'
    simpa using this i
  · rw [eq_top_iff]
    rintro ⟨z, hz⟩ -
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Subfield.subset_closure (Or.inr ⟨w, rfl⟩)
      · exact Subfield.subset_closure (Or.inl ⟨w, rfl⟩)
    | algebraMap c =>
      exact Subfield.subset_closure (Or.inr ⟨algebraMap dual_algebraic_closure_Q F₁ c, Subtype.ext ((i₁.comp j₁).commutes c)⟩)
    | add x y hx hy ihx ihy => exact Subfield.add_mem _ ihx ihy
    | inv x hx ih => exact Subfield.inv_mem _ ih
    | mul x y hx hy ihx ihy => exact Subfield.mul_mem _ ihx ihy

end dual_map_restrictions

open dual_map_restrictions in
public theorem dual_main_result_dual_space_heights_3 : dual_implication_j := by
  intro eq_inv_right h_intro_var_70 h_weighted_homog_sum E H _ _ _ _ Θ analyticity_hyp_2 F₁ F₂ _ _ _ _ j₁ j₂ G₀ G₁ G₀' galois_group_eq a b ζ σ₁ σ₂ hp₀ hp₁ hle ha hb hab
    hj₁ hj₂ h_growth_2 h_sigma_14
  obtain ⟨Φ, _, _, i₁, i₂, μ, analyticity_hyp_2⟩ := analyticity_hyp_2
  have H_product_rule : dual_algebra_compatibility i₁ i₂ := analyticity_hyp_2.1
  have hle' : galois_group_eq ≤ G₀' := theta_dual_inequality Θ hp₀ hp₁ hle
  obtain ⟨β₀, hβ₀, h_remainder_17⟩ := h_weighted_homog_sum E H Θ Φ i₁ i₂ μ G₀ G₀' analyticity_hyp_2 hp₀
  obtain ⟨β₁, hβ₁, h_beta_3⟩ := h_weighted_homog_sum E H Θ Φ i₁ i₂ μ G₁ galois_group_eq analyticity_hyp_2 hp₁
  have mu_existence : ∀ m, μ (Θ.r m) ≠ 0 := fun m => by simpa using Θ.rho_nonzero_on_v m
  have rho_nonzero : ∀ m, i₂ (Θ.r m) ≠ 0 := fun m => by simpa using Θ.rho_nonzero_on_v m
  set y : Φ := β₁ / β₀ with hy
  have hy0 : y ≠ 0 := div_ne_zero hβ₁ hβ₀
  have hfix : ∀ (τ : Φ ≃ₐ[dual_algebraic_closure_Q] Φ), ∀ a ∈ G₀, ∀ b ∈ galois_group_eq, (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) →
      (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) → τ y = y := by
    intro τ a' ha' b' hb' h₁ h₂
    have e₀ := h_remainder_17 τ a' ha' b' (hle' hb') h₁ h₂
    have e₁ := h_beta_3 τ a' (hle ha') b' hb' h₁ h₂
    have tau_ne_zero : τ β₀ ≠ 0 := by simpa using hβ₀
    rw [hy, map_div₀, div_eq_div_iff tau_ne_zero hβ₀]
    apply mul_right_cancel₀ (mu_existence b')
    linear_combination β₀ * e₁ - β₁ * e₀
  have hyS := h_intro_var_70 E H Θ Φ i₁ i₂ G₀ galois_group_eq y H_product_rule hfix
  set F : IntermediateField dual_algebraic_closure_Q Φ :=
    IntermediateField.adjoin dual_algebraic_closure_Q (Set.range (i₁.comp j₁) ∪ Set.range (i₂.comp j₂)) with hF
  have hS : i₁ '' {x | ∀ a ∈ G₀, Θ.t a x = x} ∪ i₂ '' {x | ∀ b ∈ galois_group_eq, Θ.t b x = x} =
      Set.range (i₁.comp j₁) ∪ Set.range (i₂.comp j₂) := by
    have e₁ : {x | ∀ a ∈ G₀, Θ.t a x = x} = Set.range j₁ := Set.ext fun x => (hj₁ x).symm
    have e₂ : {x | ∀ b ∈ galois_group_eq, Θ.t b x = x} = Set.range j₂ := Set.ext fun x => (hj₂ x).symm
    rw [e₁, e₂, AlgHom.coe_comp, AlgHom.coe_comp, Set.range_comp, Set.range_comp]
  rw [hS] at hyS
  have h₁ : ∀ x, i₁.comp j₁ x ∈ F := fun x =>
    IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)
  have h₂ : ∀ x, i₂.comp j₂ x ∈ F := fun x =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨x, rfl⟩)
  set k₁ := restrict_algebra_map_to_intermediate_field F (i₁.comp j₁) h₁
  set k₂ := restrict_algebra_map_to_intermediate_field F (i₂.comp j₂) h₂
  have h_dual_compat : dual_algebra_compatibility k₁ k₂ := equivalence_preserved_under_restriction i₁ i₂ j₁ j₂ H_product_rule F hF h₁ h₂
  obtain ⟨σ', ⟨hσ'₁, h_sigma_prop_2⟩, -⟩ := eq_inv_right E E Φ i₁ i₂ H_product_rule (Θ.t a) (AlgEquiv.refl)
  obtain ⟨τ', ⟨h_first_component_8, equiv_property⟩, -⟩ := eq_inv_right E E Φ i₁ i₂ H_product_rule (AlgEquiv.refl) (Θ.t b)
  obtain ⟨ρ, -, hρ⟩ := eq_inv_right E E Φ i₁ i₂ H_product_rule (Θ.t a) (Θ.t b)
  have hcomm : ∀ z, σ' (τ' z) = τ' (σ' z) := by
    have e₁ := hρ (τ'.trans σ') ⟨fun x => by simp [h_first_component_8, hσ'₁], fun x => by simp [equiv_property, h_sigma_prop_2]⟩
    have e₂ := hρ (σ'.trans τ') ⟨fun x => by simp [h_first_component_8, hσ'₁], fun x => by simp [equiv_property, h_sigma_prop_2]⟩
    intro z
    have := congrArg (fun e : Φ ≃ₐ[dual_algebraic_closure_Q] Φ => e z) (e₁.trans e₂.symm)
    simpa using this
  obtain ⟨σ, ⟨h_sigma_witness, alg_equiv_witness⟩, -⟩ := eq_inv_right F₁ F₂ F k₁ k₂ h_dual_compat σ₁ AlgEquiv.refl
  obtain ⟨τ, ⟨h_tau_8, tau_witness⟩, -⟩ := eq_inv_right F₁ F₂ F k₁ k₂ h_dual_compat AlgEquiv.refl σ₂
  have hk₁ : ∀ w, ((k₁ w : F) : Φ) = i₁ (j₁ w) := fun w => rfl
  have hk₂ : ∀ w, ((k₂ w : F) : Φ) = i₂ (j₂ w) := fun w => rfl
  have hσσ' : ∀ z : F, (σ z : Φ) = σ' z := by
    have e := IntermediateField.algHom_ext_of_eq_adjoin dual_algebraic_closure_Q hF (φ₁ := F.val.comp σ.toAlgHom)
      (φ₂ := σ'.toAlgHom.comp F.val) (by
        rintro _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
        · change ((σ (k₁ w) : F) : Φ) = σ' (i₁ (j₁ w))
          rw [h_sigma_witness, hk₁, h_growth_2, hσ'₁]
        · change ((σ (k₂ w) : F) : Φ) = σ' (i₂ (j₂ w))
          rw [alg_equiv_witness, hk₂, h_sigma_prop_2]
          simp only [AlgEquiv.coe_refl, id_eq])
    exact fun z => congrArg (fun f => f z) e
  have hττ' : ∀ z : F, (τ z : Φ) = τ' z := by
    have e := IntermediateField.algHom_ext_of_eq_adjoin dual_algebraic_closure_Q hF (φ₁ := F.val.comp τ.toAlgHom)
      (φ₂ := τ'.toAlgHom.comp F.val) (by
        rintro _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
        · change ((τ (k₁ w) : F) : Φ) = τ' (i₁ (j₁ w))
          rw [h_tau_8, hk₁, h_first_component_8]
          simp only [AlgEquiv.coe_refl, id_eq]
        · change ((τ (k₂ w) : F) : Φ) = τ' (i₂ (j₂ w))
          rw [tau_witness, hk₂, h_sigma_14, equiv_property])
    exact fun z => congrArg (fun f => f z) e
  obtain ⟨c, hc⟩ := theta_r_zero_in_base_field Θ
  have hr₀ : μ (Θ.r 0) = i₂ (Θ.r 0) := by rw [← hc, AlgHom.commutes, AlgHom.commutes]
  have sigma_fixes_beta_2 : σ' β₁ = β₁ := by
    have e := h_beta_3 σ' a ha 0 (zero_mem _) hσ'₁ (fun x => by rw [h_sigma_prop_2, AlgEquiv.coe_refl, id_eq, theta_t_zero_eq_one])
    rw [hr₀] at e
    exact mul_right_cancel₀ (rho_nonzero 0) e
  have tau_ne_zero : τ' β₀ * μ (Θ.r b) = β₀ * i₂ (Θ.r b) :=
    h_remainder_17 τ' 0 (zero_mem _) b hb (fun x => by rw [h_first_component_8, AlgEquiv.coe_refl, id_eq, theta_t_zero_eq_one]) equiv_property
  have hζ : ζ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hab
    exact Θ.rho_nonzero_on_v b ((Θ.t a).injective (hab.trans (map_zero _).symm))
  have hζ' : algebraMap dual_algebraic_closure_Q Φ ζ ≠ 0 := (map_ne_zero _).mpr hζ
  have h_sigma_pow : σ' (μ (Θ.r b)) = algebraMap dual_algebraic_closure_Q Φ ζ * μ (Θ.r b) := by
    rw [analyticity_hyp_2.2 σ' a 0 hσ'₁ (fun x => by rw [h_sigma_prop_2, AlgEquiv.coe_refl, id_eq, theta_t_zero_eq_one]), add_zero, hab,
      map_smul, Algebra.smul_def]
  have hσi : σ' (i₂ (Θ.r b)) = i₂ (Θ.r b) := by rw [h_sigma_prop_2, AlgEquiv.coe_refl, id_eq]
  have hQ : σ' (τ' β₀) * (algebraMap dual_algebraic_closure_Q Φ ζ * μ (Θ.r b)) = σ' β₀ * i₂ (Θ.r b) := by
    rw [← h_sigma_pow, ← hσi, ← map_mul, ← map_mul, tau_ne_zero]
  have hT : τ' β₀ = β₀ * i₂ (Θ.r b) / μ (Θ.r b) := eq_div_of_mul_eq (mu_existence b) tau_ne_zero
  have hQ' : σ' (τ' β₀) = σ' β₀ * i₂ (Θ.r b) / (algebraMap dual_algebraic_closure_Q Φ ζ * μ (Θ.r b)) :=
    eq_div_of_mul_eq (mul_ne_zero hζ' (mu_existence b)) hQ
  have hP : σ' β₀ ≠ 0 := (map_ne_zero _).mpr hβ₀
  have hX : τ' β₁ ≠ 0 := (map_ne_zero _).mpr hβ₁
  have key : σ' (τ' y) * y = algebraMap dual_algebraic_closure_Q Φ ζ * (σ' y * τ' y) := by
    rw [hy, map_div₀, map_div₀, map_div₀, hcomm β₁, sigma_fixes_beta_2, hQ', hT]
    have := rho_nonzero b
    have := mu_existence b
    field_simp
  refine ⟨F, inferInstance, inferInstance, k₁, k₂, σ, τ, ⟨y, hyS⟩, h_dual_compat, h_sigma_witness,
    fun x => by rw [alg_equiv_witness, AlgEquiv.coe_refl, id_eq], fun x => by rw [h_tau_8, AlgEquiv.coe_refl, id_eq], tau_witness, ?_, ?_⟩
  · intro h
    exact hy0 (congrArg Subtype.val h)
  · apply Subtype.ext
    have hA : ((algebraMap dual_algebraic_closure_Q F ζ : F) : Φ) = algebraMap dual_algebraic_closure_Q Φ ζ := rfl
    have hM : ∀ u v : F, ((u * v : F) : Φ) = (u : Φ) * v := fun _ _ => rfl
    rw [hM, hM, hM, hA, hσσ', hσσ', hττ']
    exact key

end bounded_height_framework_2.gaussian_theta_transformations.Dual
