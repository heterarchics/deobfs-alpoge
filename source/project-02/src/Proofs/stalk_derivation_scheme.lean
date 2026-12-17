import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace discriminant_exists
open CategoryTheory AlgebraicGeometry KaehlerDifferential geometric_setup_field_extension_valuation

theorem fraction_ring_representation {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) {y : X} (hy : y ∈ U)
    (a : X.presheaf.stalk y) : ∃ b₁ b₂ : Γ(X, U), IsUnit (X.presheaf.germ U y hy b₂) ∧
      a * X.presheaf.germ U y hy b₂ = X.presheaf.germ U y hy b₁ := by
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨y, hy⟩ : U)
  have := hU.isLocalization_stalk ⟨y, hy⟩
  obtain ⟨⟨b₁, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl a
  exact ⟨b₁, s, IsLocalization.map_units _ s, IsLocalization.mk'_spec _ _ _⟩

theorem integral_scheme_unit_stalk_in_function_field {X : Scheme.{0}} [IsIntegral X] {y : X} {g : X.presheaf.stalk y}
    (hg : IsUnit g) : regular_and_invertible y (algebraMap _ X.functionField g) := by
  obtain ⟨v, rfl⟩ := hg
  refine ⟨(v.isUnit.map (algebraMap (X.presheaf.stalk y) X.functionField)).ne_zero,
    ⟨v, rfl⟩, ⟨↑v⁻¹, ?_⟩⟩
  exact map_units_inv (algebraMap (X.presheaf.stalk y) X.functionField) v

section
variable {A B E L : Type} [CommRing A] [CommRing B] [Algebra A B] [Field E] [Field L] [Algebra E L]

theorem is_proved (hC : cramer_rule_determinant) (t : A →+* E) (ρ : B →+* L)
    (h : ρ.comp (algebraMap A B) = (algebraMap E L).comp t) {δ : Derivation A B B}
    (hδ : derivation_is_jacobian δ) (u f : B) : ρ (δ u) • D E L (ρ f) = ρ (δ f) • D E L (ρ u) := by
  let _ : Module B Ω[L⁄E] := Module.compHom _ ρ
  let _ : Module A Ω[L⁄E] := Module.compHom _ (ρ.comp (algebraMap A B))
  have : IsScalarTower A B Ω[L⁄E] := ⟨fun a b m => by
    change ρ (a • b) • m = ρ (algebraMap A B a) • ρ b • m
    rw [Algebra.smul_def, map_mul, mul_smul]⟩
  let d : Derivation A B Ω[L⁄E] :=
    { toFun := fun b => D E L (ρ b)
      map_add' := fun a b => by simp
      map_smul' := fun a b => by
        change D E L (ρ (a • b)) = ρ (algebraMap A B a) • D E L (ρ b)
        have ht : ρ (algebraMap A B a) = algebraMap E L (t a) := RingHom.congr_fun h a
        rw [Algebra.smul_def, map_mul, Derivation.leibniz, ht, Derivation.map_algebraMap,
          smul_zero, add_zero]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        change D E L (ρ (a * b)) = ρ a • D E L (ρ b) + ρ b • D E L (ρ a)
        rw [map_mul, Derivation.leibniz] }
  exact hC A B δ hδ Ω[L⁄E] d u f

theorem chi_norm_sq_vanishes (ρ : B →+* L) (hadj : IntermediateField.adjoin E (Set.range ρ) = ⊤)
    (h : ∀ b, D E L (ρ b) = 0) (x : L) : D E L x = 0 := by
  let S : IntermediateField E L :=
    { carrier := {x | D E L x = 0}
      mul_mem' := fun {a b} (ha : D E L a = 0) (hb : D E L b = 0) => by
        change D E L (a * b) = 0
        rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      add_mem' := fun {a b} (ha : D E L a = 0) (hb : D E L b = 0) => by
        change D E L (a + b) = 0
        rw [map_add, ha, hb, add_zero]
      algebraMap_mem' := fun c => Derivation.map_algebraMap _ c
      inv_mem' := fun a (ha : D E L a = 0) => by
        change D E L a⁻¹ = 0
        rcases eq_or_ne a 0 with rfl | h0
        · simp
        · have h1 := congrArg (D E L) (mul_inv_cancel₀ h0)
          rw [Derivation.leibniz, ha, smul_zero, add_zero, Derivation.map_one_eq_zero] at h1
          exact (smul_eq_zero.1 h1).resolve_left h0 }
  have hle : IntermediateField.adjoin E (Set.range ρ) ≤ S :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨b, rfl⟩; exact h b)
  rw [hadj] at hle
  exact hle (IntermediateField.mem_top (x := x))

end

theorem derivation_nonzero_germ (G : main_structure) {E : Type} [Field E] [CharZero E] (C : smooth_proper_integral_curve E) :
    ∃ x : C.field, D E C.field x ≠ 0 := by
  have frame_derivative_formula := (G.words' E C).1.1
  obtain ⟨τ, hτ⟩ := (G.conjecture_main_props E C.field frame_derivative_formula).2.1
  have hb := (G.conjecture_main_props E C.field frame_derivative_formula).2.2 τ hτ
  refine ⟨τ, fun h0 => one_ne_zero (hb.1 ?_ : (1 : C.field) = 0)⟩
  change (1 : C.field) • D E C.field τ = (0 : C.field) • D E C.field τ
  rw [h0, smul_zero, smul_zero]

end discriminant_exists

theorem prop_implication_chain_holds_scheme_function_field_main_construction : implication_chain_ten_hypotheses := by
  intro G cramer_rule_det h_intro_120 h_approximation_3 h_prop_5 sl_condition hCS h_ring h_contradiction_3 Φ E _ _ φ
  obtain ⟨χ, hyU⟩ := Φ.elim_2 (derivative_region φ.q)
  obtain ⟨t, ρ, hR⟩ := (h_ring Φ E φ χ.toaffine_cover_pair).1 hyU
  have symplectic_faithful := ((h_ring Φ E φ χ.toaffine_cover_pair).2 t ρ hR).1
  have hy : derivative_region φ.q = φ.i (genericPoint φ.C.X) := (h_prop_5 φ.C.X Φ.X φ.i).1
  have aeval_homogeneous_scaling_span_integrality_transcendence : Φ.slope_condition (derivative_region φ.q) := hy ▸ (h_contradiction_3 Φ E φ).1 _
  obtain ⟨a₀, ha₀⟩ := ((hCS Φ).2.2 χ _ hyU).1 aeval_homogeneous_scaling_span_integrality_transcendence
  obtain ⟨ψ, hψ, psi_zero_eq⟩ := (h_approximation_3 Φ.X φ.C.field φ.q).1
  have complex_sign_to_zmod2 : ∀ f z, stalk_eval_at_point φ.q f z → ∃ h, ψ ⟨f, h⟩ = z := fun f z => (hψ f z).1
  have hρ : ∀ b, ∃ h, ψ ⟨χ.ι b, h⟩ = ρ b := fun b => complex_sign_to_zmod2 _ _ (hR.2.2 b)
  have hu := χ.unit _ hyU
  have hu' : ψ ⟨χ.e / Φ.c (derivative_region φ.q), hu.2.1⟩ ≠ 0 := (psi_zero_eq _).2 hu
  have hc : Φ.c (derivative_region φ.q) ≠ 0 := (sl_condition Φ _).1
  have hδ₀ : ρ (χ.δ a₀) ≠ 0 := by
    obtain ⟨h, e⟩ := hρ (χ.δ a₀)
    rw [← e]
    exact (psi_zero_eq _).2 (((h_intro_120 Φ.X).2.2 χ.U χ.mem (χ.δ a₀) _ hyU).2.2 ha₀)
  set ω := (ρ (χ.δ a₀))⁻¹ • KaehlerDifferential.D E φ.C.field (ρ a₀) with hω
  have hD : ∀ b, KaehlerDifferential.D E φ.C.field (ρ b) = ρ (χ.δ b) • ω := fun b => by
    rw [hω, smul_comm, ← discriminant_exists.is_proved cramer_rule_det t ρ symplectic_faithful.1 χ.derivation_is_jacobian_2 a₀ b, smul_smul,
      inv_mul_cancel₀ hδ₀, one_smul]
  have h_orthogonal_nilpotent : ω ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := discriminant_exists.derivation_nonzero_germ G φ.C
    exact hx (discriminant_exists.chi_norm_sq_vanishes ρ symplectic_faithful.2 (fun b => by rw [hD, h0, smul_zero]) x)
  set u' := ψ ⟨χ.e / Φ.c (derivative_region φ.q), hu.2.1⟩ with u_def
  refine ⟨u'⁻¹ • ω, smul_ne_zero (inv_ne_zero hu') h_orthogonal_nilpotent, ?_⟩
  intro f e f' e' hS hf he
  obtain ⟨hfm, h_const⟩ := complex_sign_to_zmod2 f f' hf
  obtain ⟨hem, h_psi_alg_map⟩ := complex_sign_to_zmod2 e e' he
  obtain ⟨a, ha, -⟩ := hf
  obtain ⟨b₁, b₂, hb₂, hab⟩ := discriminant_exists.fraction_ring_representation χ.affine hyU a
  have : Nonempty χ.U := ⟨⟨_, hyU⟩⟩
  have fraction_surj : f * χ.ι b₂ = χ.ι b₁ := by
    have h1 := congrArg (algebraMap (Φ.X.presheaf.stalk (derivative_region φ.q)) Φ.X.functionField) hab
    rw [map_mul, ha, AlgebraicGeometry.Scheme.algebraMap_germ_eq_germToFunctionField,
      AlgebraicGeometry.Scheme.algebraMap_germ_eq_germToFunctionField] at h1
    exact h1
  have hu₂ : regular_and_invertible (derivative_region φ.q) (χ.ι b₂) := by
    have h1 := discriminant_exists.integral_scheme_unit_stalk_in_function_field hb₂
    rwa [AlgebraicGeometry.Scheme.algebraMap_germ_eq_germToFunctionField] at h1
  obtain ⟨h₁, hψ₁⟩ := hρ b₁
  obtain ⟨h₂, hψ₂⟩ := hρ b₂
  obtain ⟨h₁', h_rho_result_3⟩ := hρ (χ.δ b₁)
  obtain ⟨h₂', h_rho_result⟩ := hρ (χ.δ b₂)
  have rho_two_exists : ρ b₂ ≠ 0 := by
    rw [← hψ₂]
    exact (psi_zero_eq _).2 hu₂
  have hS' : KaehlerDifferential.D (Base Φ.π) Φ.K f = (e * Φ.c (derivative_region φ.q)) • Φ.θ := hS
  have hs : ∀ b, KaehlerDifferential.D (Base Φ.π) Φ.K (χ.ι b) = (χ.ι (χ.δ b) * χ.e) • Φ.θ :=
    fun b => χ.slope b
  have hK : f * χ.ι (χ.δ b₂) * (χ.e / Φ.c (derivative_region φ.q)) + χ.ι b₂ * e =
      χ.ι (χ.δ b₁) * (χ.e / Φ.c (derivative_region φ.q)) := by
    have h1 := congrArg (KaehlerDifferential.D (Base Φ.π) Φ.K) fraction_surj
    rw [Derivation.leibniz, hS', hs b₂, hs b₁, smul_smul, smul_smul, ← add_smul, ← sub_eq_zero,
      ← sub_smul] at h1
    have h2 := (smul_eq_zero.1 h1).resolve_right Φ.ne
    have h3 : χ.e / Φ.c (derivative_region φ.q) * Φ.c (derivative_region φ.q) = χ.e := div_mul_cancel₀ _ hc
    apply mul_right_cancel₀ hc
    linear_combination h2 + (f * χ.ι (χ.δ b₂) - χ.ι (χ.δ b₁)) * h3
  have complexification_tensor_lift : f' * ρ (χ.δ b₂) * u' + ρ b₂ * e' = ρ (χ.δ b₁) * u' := by
    have h1 := congrArg ψ (Subtype.ext hK : (⟨f, hfm⟩ * ⟨_, h₂'⟩ * ⟨_, hu.2.1⟩ +
      ⟨_, h₂⟩ * ⟨e, hem⟩ : stalk_image_subring (derivative_region φ.q)) = ⟨_, h₁'⟩ * ⟨_, hu.2.1⟩)
    simpa only [map_add, map_mul, h_const, h_psi_alg_map, hψ₁, hψ₂, h_rho_result_3, h_rho_result, ← u_def] using h1
  have hL2 : f' * ρ b₂ = ρ b₁ := by
    have h1 := congrArg ψ
      (Subtype.ext fraction_surj : (⟨f, hfm⟩ * ⟨_, h₂⟩ : stalk_image_subring (derivative_region φ.q)) = ⟨_, h₁⟩)
    simpa only [map_mul, h_const, hψ₁, hψ₂] using h1
  have h3 := congrArg (KaehlerDifferential.D E φ.C.field) hL2
  rw [Derivation.leibniz, hD b₂, hD b₁] at h3
  have hc' : ρ (χ.δ b₁) - f' * ρ (χ.δ b₂) = ρ b₂ * e' * u'⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hu']
    linear_combination -complexification_tensor_lift
  apply smul_right_injective _ rho_two_exists
  change ρ b₂ • _ = ρ b₂ • _
  rw [smul_smul, smul_smul, ← hc', sub_smul, ← h3, mul_smul]
  abel

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
