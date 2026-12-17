module
public import Proofs.compatible_ring_factorization
public import Proofs.number_field_embeddings

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
open NumberField Module

public theorem height_bound_base_change_result : height_bound_base_change := by
  intro g K L E E' _ _ _ _ _ _ _ _ _ ψ m m' hC hx hf hs
  classical
  haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have group_convolution_form : ∀ (L'' E'' : Type) [Field L''] [Field E''] [Algebra L'' E''] [Algebra E E'']
      [Algebra E' E''], (algebraMap E' E'').comp ψ = algebraMap E E'' →
        m'.canonical_kahler_generator L'' E'' = m.canonical_kahler_generator L'' E'' := by
    intro L'' E'' _ _ _ _ _ h
    have h' : ∀ e, algebraMap E' E'' (ψ e) = algebraMap E E'' e := fun e => congrArg (· e) h
    simp only [transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, hf, hx, h']
  have hdesc : ∀ (L₁ : Type) [Field L₁] [NumberField L₁] (a' : L →+* L₁) (L'' E'' : Type) [Field L'']
      [NumberField L''] [Field E''] [Algebra L'' E''] [Algebra E E''] (b : L₁ →+* L''),
      commuting_square_compatible (b.comp (a'.comp (algebraMap K L))) (algebraMap K E) (algebraMap L'' E'')
        (algebraMap E E'') → ∃ f : E' →+* E'', f.comp ψ = algebraMap E E'' ∧
          commuting_square_compatible (b.comp a') (algebraMap L E') (algebraMap L'' E'') f := by
    intro L₁ _ _ a' L'' E'' _ _ _ _ _ b hc
    have hj : letI := (b.comp a').toAlgebra; FiniteDimensional L L'' := by
      letI := (b.comp a').toAlgebra
      haveI : IsScalarTower ℚ L L'' := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
      exact Module.Finite.of_restrictScalars_finite ℚ L L''
    exact height_bound_base_change.derivation_induces_residue_derivation (b.comp a') (algebraMap L'' E'') (algebraMap E E'') hC hc hj
  have h_equiv : ∀ (P Q : ∀ (L'' : Type) [Field L''] [NumberField L''], Set L'' → Prop),
      (∀ (L'' : Type) [Field L''] [NumberField L''] (s : Set L''), P L'' s → Q L'' s) →
      base_change_transfer L E' (fun L'' E'' _ _ _ _ _ =>
        P L'' (integral_form_conductor_set L'' (𝓞 L'') (m'.canonical_kahler_generator L'' E''))) →
      base_change_transfer K E (fun L'' E'' _ _ _ _ _ =>
        Q L'' (integral_form_conductor_set L'' (𝓞 L'') (m.canonical_kahler_generator L'' E''))) := by
    rintro P Q hPQ ⟨L₁, _, _, a', h⟩
    refine ⟨L₁, inferInstance, inferInstance, a'.comp (algebraMap K L), ?_⟩
    intro L'' E'' _ _ _ _ _ b hc
    obtain ⟨f, fl_psi_eq_phi, hf'⟩ := hdesc L₁ a' L'' E'' b hc
    letI : Algebra E' E'' := f.toAlgebra
    have := h L'' E'' b hf'
    beta_reduce at this
    rw [group_convolution_form L'' E'' fl_psi_eq_phi] at this
    exact hPQ _ _ this
  have homogeneous_poly_norm_bound_variety_ideal_tools : ∀ (P : ∀ (L'' : Type) [Field L''] [NumberField L''], Set L'' → Prop),
      base_change_transfer K E (fun L'' E'' _ _ _ _ _ =>
        P L'' (integral_form_conductor_set L'' (𝓞 L'') (m.canonical_kahler_generator L'' E''))) →
      base_change_transfer L E' (fun L'' E'' _ _ _ _ _ =>
        P L'' (integral_form_conductor_set L'' (𝓞 L'') (m'.canonical_kahler_generator L'' E''))) := by
    rintro P ⟨L₁, _, _, a, h⟩
    obtain ⟨L₂, _, _, i, i₁, hi⟩ := height_bound_base_change.loc_finite_support (K := K) (L := L) a
    refine ⟨L₂, inferInstance, inferInstance, i, ?_⟩
    intro L'' E'' _ _ _ _ _ b hc
    letI : Algebra E E'' := ((algebraMap E' E'').comp ψ).toAlgebra
    have hc' : commuting_square_compatible ((b.comp i₁).comp a) (algebraMap K E) (algebraMap L'' E'')
        (algebraMap E E'') := by
      have := height_bound_base_change.compatible_rings_transitive hC hc
      rw [RingHom.comp_assoc, hi, ← RingHom.comp_assoc] at this
      exact this
    have := h L'' E'' (b.comp i₁) hc'
    beta_reduce at this ⊢
    rw [← group_convolution_form L'' E'' rfl] at this
    exact this
  have total_coeff_degree : ∀ (L'' : Type) [Field L''] [NumberField L''] (s : Set L'') (H : ℝ),
      height_bound_condition_smooth_frame_approximation_height_bounds m' s H ↔ height_bound_condition_smooth_frame_approximation_height_bounds m s H := by
    intro L'' _ _ s H
    have gauss_theta_result : (∑ t : L →+* ℂ, Real.log (m'.embedding_weight_integral t).toReal / 2) / finrank ℚ L =
        (∑ t : K →+* ℂ, Real.log (m.embedding_weight_integral t).toReal / 2) / finrank ℚ K := by
      simp only [hs]
      exact height_bound_base_change.sum_over_embeddings_averaging fun t => Real.log (m.embedding_weight_integral t).toReal / 2
    unfold height_bound_condition_smooth_frame_approximation_height_bounds
    rw [gauss_theta_result]
  exact ⟨⟨fun h => h_equiv (fun _ _ _ s => ∃ c ∈ s, c ≠ 0) (fun _ _ _ s => ∃ c ∈ s, c ≠ 0)
      (fun _ _ _ _ h => h) h, fun h => homogeneous_poly_norm_bound_variety_ideal_tools (fun _ _ _ s => ∃ c ∈ s, c ≠ 0) h⟩,
    fun H h => h_equiv (fun _ _ _ s => height_bound_condition_smooth_frame_approximation_height_bounds m' s H) (fun _ _ _ s => height_bound_condition_smooth_frame_approximation_height_bounds m s H)
      (fun L'' _ _ s h => (total_coeff_degree L'' s H).1 h) h⟩

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
