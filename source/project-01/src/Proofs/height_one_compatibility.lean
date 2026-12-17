module
public import Proofs.valuation_weight_link
public import Proofs.valuation_ramification_tensor
public import Proofs.compatible_ring_factorization
public import Proofs.compatible_valuation_extension

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_height_one_bounds
open NumberField IsDedekindDomain Module

private lemma compatible_places_ideal_contraction {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
    [Algebra A B] (v : HeightOneSpectrum (𝓞 A)) (Q : HeightOneSpectrum (𝓞 B)) (h : compatible_valuations v Q) :
    Q.asIdeal.under (𝓞 A) = v.asIdeal := by
  ext x
  rw [Ideal.under, Ideal.mem_comap, ← HeightOneSpectrum.intValuation_lt_one_iff_mem,
    ← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := B),
    ← HeightOneSpectrum.valuation_of_algebraMap (K := A)]
  exact h x

theorem height_one_compatibility_tower_result : height_one_compatibility_tower := by
  intro L K _ _ _ _ L₁ K₁ _ _ _ _ _ _ L₃ K₃ _ _ _ _ _ _ _ _ _ w w₁ w₃ halg hK₁ hinj hadj hw₁ hw₃
  classical
  have under_eq_p'' := compatible_places_ideal_contraction w w₁ hw₁
  obtain ⟨F, _, _, ι, ι₂, w₄, e₀, hι, h_embedding_prop, he₀, add_order_eq_n_2⟩ :=
    valuation_ramification_tensor_field.valuation_compatibility_composition (K := L) (L := L₁) w w₁ under_eq_p'' (L'' := L₃) w₃ hw₃
  have h_algebraic_independence : ∀ x : K, IsIntegral L x → x ∈ Set.range (algebraMap L K) := fun x hx => halg x hx.isAlgebraic
  letI : Algebra L₁ F := ι₂.toAlgebra
  obtain ⟨field_data_2, _, _, _, _, _, _, κ, -, h_extra_46, h_kappa_4, alg_map_compat⟩ :=
    valuation_ramification_tensor_field.exists_compositum_of_embeddings (K := L) (L := L₁) (algebraMap K K₁) hK₁ h_algebraic_independence hadj ι ι₂ hι
  letI : Algebra L F := (ι₂.comp (algebraMap L L₁)).toAlgebra
  haveI : IsScalarTower L L₁ F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional L F := Module.Finite.of_restrictScalars_finite ℚ L F
  haveI : FiniteDimensional L₁ F := Module.Finite.of_restrictScalars_finite ℚ L₁ F
  set φ : K →+* field_data_2 := (algebraMap K₁ field_data_2).comp (algebraMap K K₁) with hφ
  have hL₁ : ∀ l : L₁, algebraMap K₁ field_data_2 (algebraMap L₁ K₁ l) = algebraMap F field_data_2 (ι₂ l) := fun l => by
    rw [← IsScalarTower.algebraMap_apply L₁ K₁ field_data_2, IsScalarTower.algebraMap_apply L₁ F field_data_2]
    rfl
  have hgen : Subfield.closure (Set.range (algebraMap F field_data_2) ∪ Set.range φ) = ⊤ := by
    have hle : Subfield.closure (Set.range (algebraMap L₁ K₁) ∪ Set.range (algebraMap K K₁)) ≤
        (Subfield.closure (Set.range (algebraMap F field_data_2) ∪ Set.range φ)).comap (algebraMap K₁ field_data_2) := by
      rw [Subfield.closure_le]
      rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
      · exact Subfield.subset_closure (Or.inl ⟨ι₂ l, (hL₁ l).symm⟩)
      · exact Subfield.subset_closure (Or.inr ⟨k, rfl⟩)
    rw [hK₁.2.2] at hle
    have hsub : Set.range (algebraMap K₁ field_data_2) ⊆ Subfield.closure (Set.range (algebraMap F field_data_2) ∪ Set.range φ) := by
      rintro _ ⟨y, rfl⟩
      exact hle (Subfield.mem_top y)
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin F (Set.range (algebraMap K₁ field_data_2)) := by
      rw [h_extra_46]
      trivial
    rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at hz
    exact (Subfield.closure_le.2 (Set.union_subset (fun x hx => Subfield.subset_closure (Or.inl hx)) hsub)) hz
  have hpq : (algebraMap F field_data_2).comp (algebraMap L F) = φ.comp (algebraMap L K) := by
    ext x
    have h1 := RingHom.congr_fun hK₁.1 x
    simp only [RingHom.comp_apply] at h1
    simp only [RingHom.comp_apply, φ, h1, hL₁]
    rfl
  have hc1 : commuting_square_compatible ((algebraMap L₁ F).comp (algebraMap L L₁)) (algebraMap L K) (algebraMap F field_data_2) φ :=
    height_one_spectrum_transfer.height_one_spectrum_transfer_2.field_extension_compatibility (algebraMap F field_data_2) φ halg hpq hgen
  obtain ⟨f, fl_psi_eq_phi, hfc⟩ := height_bound_base_change.derivation_induces_residue_derivation (K := L) (L := L₁) (algebraMap L₁ F) (algebraMap F field_data_2) φ
    hK₁ hc1 inferInstance
  have hfeq : f = algebraMap K₁ field_data_2 := by
    apply RingHom.eq_of_eqOn_subfield_top
    rw [← hK₁.2.2]
    apply RingHom.eqOn_field_closure
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · have h1 := RingHom.congr_fun hfc.1 l
      simp only [RingHom.comp_apply] at h1
      rw [h1, hL₁]
      rfl
    · have h1 := RingHom.congr_fun fl_psi_eq_phi k
      simp only [RingHom.comp_apply] at h1
      exact h1
  rw [hfeq] at hfc
  letI : Algebra L₃ F := ι.toAlgebra
  letI : Algebra K field_data_2 := φ.toAlgebra
  letI : Algebra K₃ field_data_2 := κ.toAlgebra
  letI : Algebra L₃ field_data_2 := ((algebraMap F field_data_2).comp ι).toAlgebra
  have h_valuations_compat : compatible_valuations w₃ w₄ := by
    intro c
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have hc' : ι c ≠ 0 := (_root_.map_ne_zero _).2 hc
    change w₄.valuation F (ι c) < 1 ↔ _
    rw [valuation_lt_one_iff_weight_pos _ hc', valuation_lt_one_iff_weight_pos _ hc, add_order_eq_n_2 c]
    have he : (0 : ℤ) < e₀ := by exact_mod_cast he₀
    constructor
    · intro h
      by_contra h'
      push_neg at h'
      nlinarith
    · intro h
      positivity
  exact ⟨F, field_data_2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsScalarTower.of_algebraMap_eq fun x => (hι x).symm, inferInstance, inferInstance,
    IsScalarTower.of_algebraMap_eq fun _ => rfl, IsScalarTower.of_algebraMap_eq fun _ => rfl,
    IsScalarTower.of_algebraMap_eq fun x => (alg_map_compat x).symm, IsScalarTower.of_algebraMap_eq fun x => (h_kappa_4 x).symm,
    w₄, fun c => h_embedding_prop c, h_valuations_compat, hc1, hfc⟩

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_height_one_bounds
