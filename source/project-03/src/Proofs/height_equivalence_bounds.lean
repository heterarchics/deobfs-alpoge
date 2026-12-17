import Proofs.valuation_independence_axioms
import Proofs.finite_etale_twists

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
open NumberField smooth_frame_approximation_height_bounds Module bounded_height_framework.gaussian_theta_transformations.Dual valuation_independence_main_theorems bounded_height_framework.recursive_bound_theorems bounded_height_framework.recursive_bound_theorems.dual_height_bound_instances bounded_height_framework.recursive_bound_theorems.valuation_independence_properties

theorem number_field_lattice_equiv {L : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField L] {A : geometrically_integral_proper_over_spec L} {g : ℕ}
    (hg : A.dim = g) (m : transcendence_basis_data_gaussian_theta_transformations L A.functionField_abelian_scheme_morphisms g) (hm : m.place_good_condition) {𝒢 𝒩 : smooth_model_structure A (𝓞 L)}
    (h : locally_quasi_finite_condition 𝒢) (hN : 𝒩.unique_extension_property_neron_model_extension_sets ∨ 𝒩 = 𝒢) (H : ℝ) :
    height_bound_condition_smooth_frame_approximation_height_bounds m (𝒩.coeff_submodule (m.canonical_kahler_generator L A.functionField_abelian_scheme_morphisms)) H ↔ height_bound_property_smooth_frame_approximation_height_bounds m H := by
  subst hg
  obtain hN | rfl := hN
  swap
  · exact global_congruence_property_instance L A m 𝒩 hm (.inl h) H
  obtain ⟨F, _, _, ψ, hψ, block_to_move_alt, bound⟩ := dim_wise_ideal_bound_instance L A m hm
  have : IsLocalization (⊥ : Submonoid (𝓞 L)) (𝓞 L) := IsLocalization.self bot_le
  obtain ⟨B, -⟩ := determinant_bound_composition.derivations_form_basis_adjoin_transitivity_valuation _ m.isTranscendenceBasis.1
    (IntermediateField.isAlgebraic_adjoin_iff_top.2 m.isTranscendenceBasis.isAlgebraic)
  have rank : finrank A.functionField_abelian_scheme_morphisms Ω[A.functionField_abelian_scheme_morphisms⁄L] = A.dim := by
    rw [finrank_eq_card_basis B, Fintype.card_fin]
  rw [ackermann_iterate_bounds.polarization_data_result L (𝓞 L) ⊥ A 𝒩 (.inl hN) _ rank]
  have ne := nonzero_coefficient_instance L _ F _ ψ hψ _ m block_to_move_alt
  refine ⟨bound_to_height_condition_instance _ L _ m _ H (dual_vanishing_implies_minimality_instance L _ F _ ψ hψ _ m block_to_move_alt) ne subset_rfl, fun st => ?_⟩
  let 𝔞 : Submodule (𝓞 L) L :=
    { carrier := integral_form_conductor_set L (𝓞 L) (m.canonical_kahler_generator L A.functionField_abelian_scheme_morphisms)
      zero_mem' := fun _ _ _ => by rw [map_zero, zero_smul]; exact integrality_norm_valuation_bounds.zero_form_is_integral _
      add_mem' := fun ha hb O s r => by
        rw [map_add, add_smul]; exact integrality_norm_valuation_bounds.integral_form_add (ha O s r) (hb O s r)
      smul_mem' := fun r c hc O s hR => by
        rw [Algebra.smul_def, map_mul, mul_smul]
        exact integrality_norm_valuation_bounds.integral_form_smul (fun _ hx _ hy => O.mul_mem hx hy) (hR r) (hc O s hR) }
  refine ideal_height_to_bound_instance L _ F _ ψ hψ _ m 𝔞 H ((Submodule.ne_bot_iff _).2 ne)
    (fun c hc => bound 𝒢 (.inl h) c fun z => ?_) st
  obtain ⟨O, hO, e, hR⟩ := main_theorem_public L (𝓞 L) ⊥ A 𝒢 z
  rw [e]
  exact kaehler_differential_closing_unconditional L _ _ O _ rank hO fun O' h_comap_bound le => hc O' h_comap_bound fun r => le (hR r)

theorem result_for_quadratic_form (q : good_neron_implies_property) : height_bound_equivalence := by
  intro K L _ _ A m b A' _ hm hC 𝒢 𝒩 hG hN
  let _ : Algebra K L := b.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  obtain ⟨-, m₀, hm₀, -⟩ := rank_one_lattice_existence_instance L A'
  obtain ⟨F, _, _, ψ, hψ, -⟩ := dim_wise_ideal_bound_instance L A' m₀ hm₀
  set φ := algebraMap A.functionField_abelian_scheme_morphisms A'.functionField_abelian_scheme_morphisms with hφ
  have low := dual_ring_homomorphism_compatibility_statement K _ F _ _ (height_bound_base_change.compatible_rings_transitive hC hψ) _ m.coeff fun j => m.coord j
  have high := dual_ring_homomorphism_compatibility_statement L _ F _ ψ hψ _ (φ m.coeff) fun j => φ (m.coord j)
  obtain ⟨witt_frobenius_correction_poly, k_le_pred_submodule⟩ := (dual_module_height_product_formula_statement K _ _).1 m
  have bL := high.1.2 (low.1.1 witt_frobenius_correction_poly)
  have c₀ : (m.coeff : A.functionField_abelian_scheme_morphisms) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have c₁ := (map_ne_zero φ).2 c₀
  obtain ⟨m', hf, hx⟩ := ((dual_module_height_product_formula_statement L _ _).2 _ _ bL c₁).1
  have hs (s : L →+* ℂ) : m'.embedding_weight_integral s = m.embedding_weight_integral (s.comp b) := by
    let _ := s.toAlgebra
    obtain ⟨σ, e⟩ : ∃ σ : AlgebraicClosure ℚ →+* ℂ, σ.comp (algebraMap L _) = s :=
      ⟨_, (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[L] ℂ).comp_algebraMap⟩
    rw [← k_le_pred_submodule, ← ((dual_module_height_product_formula_statement L _ _).1 m').2, hf, funext hx, ← e]
    exact (high.2 bL c₁ σ).symm.trans (low.2 witt_frobenius_correction_poly c₀ σ)
  have form (L' E : Type) [Field L'] [Field E] [Algebra L' E] [Algebra A.functionField_abelian_scheme_morphisms E] [Algebra A'.functionField_abelian_scheme_morphisms E]
      (h : ∀ x, algebraMap _ E (φ x) = algebraMap _ E x) : m'.canonical_kahler_generator L' E = m.canonical_kahler_generator L' E := by
    simp only [transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, hf, hx, h]
  have deg (L' : Type) [Field L'] [NumberField L'] (s : Set L') (H : ℝ) : height_bound_condition_smooth_frame_approximation_height_bounds m' s H ↔ height_bound_condition_smooth_frame_approximation_height_bounds m s H := by
    unfold height_bound_condition_smooth_frame_approximation_height_bounds
    simp only [hs]
    rw [← height_bound_base_change.sum_over_embeddings_averaging (L := L) fun t => Real.log (m.embedding_weight_integral t).toReal / 2]
    rfl
  have dim : A'.dim = A.dim := by simpa using m₀.isTranscendenceBasis.cardinalMk_eq m'.isTranscendenceBasis
  have key (H : ℝ) : height_bound_condition_smooth_frame_approximation_height_bounds m (𝒩.coeff_submodule (m.canonical_kahler_generator L A'.functionField_abelian_scheme_morphisms)) H ↔ height_bound_property_smooth_frame_approximation_height_bounds m H := by
    rw [← deg, ← form L _ fun _ => rfl, number_field_lattice_equiv dim m' (fun s => hs s ▸ hm _) (q L A' 𝒢 hG) hN]
    refine ⟨(height_bound_base_change_result _ K L _ _ φ m m' hC hx hf hs).2 H, fun ⟨L₁, _, _, a, h⟩ => ?_⟩
    obtain ⟨L₂, _, _, i, i₁, hi⟩ := height_bound_base_change.loc_finite_support (K := K) (L := L) a
    refine ⟨L₂, inferInstance, inferInstance, i, fun L' E _ _ _ _ _ c hc => ?_⟩
    let _ : Algebra A.functionField_abelian_scheme_morphisms E := ((algebraMap A'.functionField_abelian_scheme_morphisms E).comp φ).toAlgebra
    have := height_bound_base_change.compatible_rings_transitive hC hc
    rw [RingHom.comp_assoc, show i.comp b = _ from hi, ← RingHom.comp_assoc] at this
    exact (deg _ _ _).2 (form L' E (fun _ => rfl) ▸ h L' E (c.comp i₁) this)
  obtain ⟨S, hS⟩ := (rank_one_lattice_existence_instance K A).1
  obtain ⟨I, I₀, hI, -⟩ := (key _).2 (ackermann_bound_theorem_instance 0 K A S hS m hm)
  have ici : ∃ d, ∀ H, height_bound_condition_smooth_frame_approximation_height_bounds m (𝒩.coeff_submodule (m.canonical_kahler_generator L A'.functionField_abelian_scheme_morphisms)) H ↔ d ≤ H :=
    ⟨_, fun H => ⟨fun ⟨_, _, e, h⟩ => SetLike.coe_injective (e.trans hI.symm) ▸ h, fun h => ⟨I, I₀, hI, h⟩⟩⟩
  obtain ⟨d, hd⟩ := ici
  have : minimal_height_neron_group_law_main_theorems m = d := (congrArg sInf (Set.ext fun H => (key H).symm.trans (hd H))).trans csInf_Ici
  exact this ▸ hd

theorem ramsey_upper_bound_ackermann : glb_height_condition fun g n d => ack 28 (g + n + d + 5) := fun n K _ A S hS m hm =>
  have h := ackermann_bound_theorem_instance n K A S hS m hm
  have neighborhood_property_conclusion : IsGLB (height_spectrum_set m) _ := isGLB_csInf ⟨_, h⟩ ((dual_conjecture_statement_holds K A m hm).imp fun _ h => h.2)
  ⟨neighborhood_property_conclusion, neighborhood_property_conclusion.1 h⟩

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
