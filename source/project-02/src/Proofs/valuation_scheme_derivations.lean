import Proofs.scaled_span_lattice
import Proofs.value_group_lift_automorphism
import Proofs.valuation_span_transfer
import Proofs.measure_valuation_scaling
import Proofs.matrix_vector_equiv

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

open derivation_image_transfer in
theorem opaque_implication_of_two_conditions_holds : implication_from_to := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE j hj b b' n N d d' y hm ⟨hF, z, μ, 𝒱, h2, h3⟩
  have hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f) := (o.k.form.galois_equivariance_2 Ω F E.X j hj.x).1
  have h : ∀ a, b'.1 a = b.1 (j.τ a) := hm
  have hT : ∀ (a : F) w, polynomial_map_sigma j ρ (a • w) = (j.σ : F →+* F) a • polynomial_map_sigma j ρ w := fun a w => by ext <;> simp [polynomial_map_sigma]
  have hu : ∀ e, polynomial_map_sigma j ρ (up F e) = up F (j.τ ∘ e) := fun e => by simpa using up_F_scalar_commutes_with_automorphism (j := j) 1 e
  obtain ⟨μ', sub_index_family, two_pow_le_ack_three, -⟩ := o.galois_descent_frame L Ω F t hb hg ρ r E η ξ hE j hj b b' n d μ 𝒱 _ hm h3
  have fl : ∀ e : Finset (ExtData Ω F ρ), flat_auxiliary_condition d e → flat_auxiliary_condition (d.image (ExtData.map_4 j)) (e.image (ExtData.map_4 j)) := by
    intro e he V hV _ hi' v
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    have := alg_hom_maps_into_submodule (j.σ : F →+* F) (fun _ h => h) _ hT (U := energy_vector (g_image_finset (e.image (ExtData.map_4 j))) V)
      (fun s hs => Submodule.subset_span (by rw [projected_set_image_under_automorphism]; exact ⟨s, hs, rfl⟩))
      (he (V.comap (j.σ : F →+* F)) (fun a => by
        rw [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, j.comm]
        exact hV _) i hi (j.τ.symm ∘ v))
    rwa [up_F_scalar_commutes_with_automorphism, show j.τ ∘ j.τ.symm ∘ v = v from funext fun _ => by simp] at this
  refine ⟨⟨discriminant_preserved_under_embedding hj hF.adm, ⟨fl _ hF.fill.1, fl _ hF.fill.2⟩, fun V hV => ?_, ?_⟩, z, μ', sub_index_family, valuation_bound_preserved_under_embedding hj hm h2, two_pow_le_ack_three⟩
  · obtain ⟨u, x, z, m, _, l, hu0, hx, hvu, heq, hp, ⟨c, p₀, hp₀, rfl⟩, hl⟩ := hF.submodule_family_from_aux _ (comap_transfer h hV)
    refine ⟨1 * j.σ u, j.σ x, j.σ z, j.σ m, j.τ ∘ (c • p₀), polynomial_map_sigma j ρ l, by simpa using hu0, by simpa using hx,
      by rw [one_mul, ← lift_value_group_compatibility, hvu, image_comap_relation_valuation_automorphism_transfer_2], ?_, (membership_equiv_under_valuation_automorphism h d _).2 hp,
      ⟨j.τ c, j.τ ∘ p₀, by rw [← Finset.mem_coe, image_set_under_automorphism_composition]; exact ⟨p₀, hp₀, rfl⟩, by ext; simp⟩, ?_⟩
    · have := congrArg (lift_value_group_element j.σ V) heq
      rwa [valuation_map_mul_valuation_automorphism_transfer, valuation_map_mul_valuation_automorphism_transfer, valuation_map_pow, valuation_map_pow, lift_value_group_compatibility, ← eval_split_head_tail hj, ← sup_valuation_comap_relation hj, ← image_comap_relation_valuation_automorphism_transfer_3, map_mul,
        ← one_mul (j.σ u)] at this
    · rw [← hu]
      refine hl.map (j.σ : F →+* F) (fun _ h => h) _ hT (fun _ => rfl) (kaehler_differential_commutes_with_embedding hj) 1 ?_ ?_
        (fun g hg => by rw [span_eq_smul_span_one, ← projected_set_image_under_automorphism]; exact Submodule.subset_span hg) (by rw [span_eq_smul_span_one, projected_set_image_under_automorphism])
      · rintro _ ⟨e, he, rfl⟩
        exact ⟨_, (membership_equiv_under_valuation_automorphism h d _).2 he, (hu e).symm⟩
      · rintro _ ⟨i, hi, rfl⟩
        exact ⟨_, Finset.mem_image_of_mem _ hi, by simpa [pair_map_sigma, ExtData.map_4, Prod.map] using derivation_smc_commutes_with_embedding hj hD 1 i.φ⟩
  · obtain ⟨c, hc⟩ := hF.monic_degree_bound
    refine ⟨c, ?_⟩
    rw [eq_for_d_prime h]
    rintro _ ⟨v, frame_derivative_formula, rfl⟩
    have := hc v frame_derivative_formula
    rwa [h, map_mul, map_sub, hj.base, hj.const, ← dot_product_commutes_with_fixed_automorphism j.τ _ _ hj.κ] at this

theorem beta_ratio_existence {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ρ r n : ℕ} {E : Ext Ω F ρ r}
    {d : Finset (ExtData Ω F ρ)} (h : ext_is_good E n d) (V : ValuationSubring F) : ∃ i ∈ d, value_group_s d V = V.valuation i.s :=
  Finset.exists_mem_eq_sup d (h.base.1.imp fun _ h => h.1) _

theorem flat_auxiliary_condition.le {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ρ r n : ℕ} {E : Ext Ω F ρ r}
    {d d' : Finset (ExtData Ω F ρ)} (hf : flat_auxiliary_condition d d') (h : ext_is_good E n d) {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V) {s : F} (hs : V.valuation s ≤ value_group_s d V) (e : Fin ρ → Ω) :
    s • up F e ∈ energy_vector (g_image_finset d') V := by
  obtain ⟨i, hi, e1⟩ := beta_ratio_existence h V
  by_cases h0 : i.s = 0
  · rw [e1, h0, map_zero, le_zero_iff, map_eq_zero] at hs
    simp [hs]
  · exact scaled_span_membership_integral_section_main h0 ((valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V h0).1 (e1 ▸ hs)) (hf V hV i hi e)

open extended_scheme_cofinal_bounds.subadditive_monotone_function_weight_system_pairing_2 in
theorem implication_to_holds_extended_scheme_cofinal_bounds : extended_scheme_implies_derivation_subset_monotone := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE b n N d d' e e' y ⟨hF, z, μ, 𝒱, h2, h3⟩ hs hs' hd hd'
  have fl : ∀ f f' : Finset (ExtData Ω F ρ), f ⊆ f' → flat_auxiliary_condition d f → flat_auxiliary_condition e f' := fun f f' hf h V hV i hi v =>
    Submodule.span_mono (set_monotone_finset_subset hf) (h.le hF.adm hV
      (eq_under_condition_valuation_bound_span_transfer_2 hs hd (fun a _ => hV a) ▸ Finset.le_sup (f := fun i => V.valuation i.s) hi) v)
  refine ⟨⟨transfer_to_d_prime_valuation_bound_span_transfer_2 hs hd E n hF.adm, ⟨fl _ _ hs hF.fill.1, fl _ _ hs' hF.fill.2⟩, fun V hV => ?_,
    eq_for_d_prime hs hd ▸ hF.monic_degree_bound⟩, z, μ, 𝒱, transfer_to_d_prime_valuation_bound_span_transfer_6 hs hd E h2, indicator_tsum_mono hs hd E n o.k.def_X t h3⟩
  obtain ⟨u, x, z, m, p, l, hu0, hx, hvu, heq, hp, ⟨c, p₀, hp₀, e1⟩, hl⟩ := hF.submodule_family_from_aux _ hV
  refine ⟨1 * u, x, z, m, p, l, by simpa using hu0, hx, by rw [one_mul, hvu, eq_under_condition_valuation_bound_span_transfer_2 hs hd hV],
    by rw [one_mul, valuation_max_formula_valuation_span_subring hs hd hV, heq], eq_for_d_prime hs hd ▸ hp, ⟨c, p₀, set_monotone_finset_subset_alt hs hp₀, e1⟩,
    hl.map (RingHom.id F) (fun _ h => h) (AddMonoidHom.id _) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) 1
      (fun _ h => eq_for_d_prime hs hd ▸ h) (fun _ ⟨i, hi, h⟩ => ⟨i, hs hi, h⟩) (fun g hg => ?_) ?_⟩
  · simpa [span_eq_smul_span_one, ← span_eq_under_condition hs hd hV] using Submodule.subset_span hg
  · simp only [span_eq_smul_span_one, AddMonoidHom.id_apply, Set.image_id']
    refine le_antisymm (Submodule.span_le.2 fun g hg => ?_) (Submodule.span_mono (set_monotone_finset_subset hs'))
    obtain ⟨i, hi, rfl⟩ := mem_set_iff_exists_finset hg
    exact hd' i hi V hV

open extended_scheme_cofinal_bounds.scale_params in
theorem opaque_theorem_8 : implies_bounded_lifting := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE b n N d d' y c hc ⟨hF, z, μ, 𝒱, h2, h3⟩
  have hc' : algebraMap Ω F c ≠ 0 := by simpa using hc
  have fl : ∀ e : Finset (ExtData Ω F ρ), flat_auxiliary_condition d e → flat_auxiliary_condition (d.image (ExtData.smul_2 c)) (e.image (ExtData.smul_2 c)) := by
    intro e he V hV _ hi' v
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    rw [energy_vector, image_under_scalar_mul_eq_smul_image, span_smul_membership_iff hc', show (i.smul_2 c).s = _ from Algebra.smul_def c i.s, mul_smul,
      inv_smul_smul₀ hc']
    exact he V hV i hi v
  refine ⟨⟨base_case_preserved_under_scaling hc hF.adm, ⟨fl _ hF.fill.1, fl _ hF.fill.2⟩, fun V hV => ?_,
    (valuation_invariant_under_scaling_scaling_valuation_measure (d := d) b.1 hc).symm ▸ hF.monic_degree_bound⟩, z, μ, 𝒱, preserved_under_scaling_scaling_valuation_measure_7 hc h2, preserved_under_scaling_scaling_valuation_measure_5 o.k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio o.k.def_X.trivial_on_base hc h3⟩
  obtain ⟨u, x, z, m, p, l, hu0, hx, hvu, heq, hp, ⟨c₀, p₀, hp₀, e1⟩, hl⟩ := hF.submodule_family_from_aux _ hV
  refine ⟨algebraMap Ω F c * u, x, z, m, p, l, mul_ne_zero hc' hu0, hx, by rw [map_mul, hvu, measure_scales_by_valuation], ?_,
    (valuation_invariant_under_scaling_scaling_valuation_measure (d := d) b.1 hc).symm ▸ hp, ⟨c₀ / c, c • p₀, by rw [← Finset.mem_coe, image_smul_as_set]; exact ⟨p₀, hp₀, rfl⟩,
      by rw [smul_smul, div_mul_cancel₀ _ hc, e1]⟩,
    hl.map (RingHom.id F) (fun _ h => h) (AddMonoidHom.id _) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) _
      (fun _ h => (valuation_invariant_under_scaling_scaling_valuation_measure (d := d) b.1 hc).symm ▸ h) (fun _ ⟨i, hi, h⟩ => ⟨_, Finset.mem_image_of_mem _ hi, h⟩)
      (fun g hg => ?_) (by simp [span_scaled_image, image_under_scalar_mul_eq_smul_image])⟩
  · rw [volume_scales_by_valuation, mul_pow, mul_assoc, heq, mul_left_comm x, map_mul _ _ (x * u), mul_pow, mul_assoc]
  · rw [image_under_scalar_mul_eq_smul_image] at hg
    exact Submodule.subset_span (by simpa using hg)

open extended_scheme_cofinal_bounds.symmetry_data_matrix_quadratic_forms_3 in
theorem instance_extended_scheme_cofinal_bounds_3 : extended_scheme_implies_holomorphic_change := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE m hm n N b d d' y ⟨hF, z, μ, 𝒱, h2, h3⟩
  let T : multiplicative_submultiplicative F ρ →ₗ[F] multiplicative_submultiplicative F ρ := (m.map (algebraMap Ω F)).vecMulLinear.prodMap LinearMap.id
  have hg' : ∀ e : Finset (ExtData Ω F ρ), (g_image_finset (e.image (ExtData.matrix_action m)) : Set (multiplicative_submultiplicative F ρ)) = T '' g_image_finset e := fun e => by
    rw [pair_set_commutes_with_matrix_transform, Finset.coe_image]
    rfl
  have hu : ∀ e, T (up F e) = up F (e ᵥ* m) := fun e => by
    ext <;> simp [T, up, Matrix.vecMul, dotProduct]
  have fl : ∀ e : Finset (ExtData Ω F ρ), flat_auxiliary_condition d e → flat_auxiliary_condition (d.image (ExtData.matrix_action m)) (e.image (ExtData.matrix_action m)) := by
    intro e he V hV _ hi' v
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    obtain ⟨v, rfl⟩ := (vec_mul_equiv m hm).surjective v
    have := component_in_admissible_set T (U := energy_vector (g_image_finset (e.image (ExtData.matrix_action m))) V)
      (fun s hs => Submodule.subset_span (by rw [hg']; exact ⟨s, hs, rfl⟩)) (he V hV i hi v)
    rwa [map_smul, hu] at this
  refine ⟨⟨preserved_under_transform_matrix_transform_valuation_preservation_2 E m hm n d hF.adm, ⟨fl _ hF.fill.1, fl _ hF.fill.2⟩, fun V hV => ?_,
    valuation_bound_preserved_under_transform t E m hm _ d hF.monic_degree_bound⟩, z, μ, 𝒱, preserved_under_transform_matrix_transform_valuation_preservation_5 E m hm _ d z y h2, preserved_under_transform_matrix_transform_valuation_preservation_6 t E m n _ d μ 𝒱 _ h3⟩
  obtain ⟨u, x, z, m', p, l, hu0, hx, hvu, heq, hp, ⟨c₀, p₀, hp₀, e1⟩, hl⟩ := hF.submodule_family_from_aux _ hV
  refine ⟨1 * u, x, z, m', p ᵥ* m, T l, by simpa using hu0, hx, by rw [one_mul, hvu, card_image_eq_card],
    by rw [one_mul, card_preserved_under_matrix_transform]; exact heq, by rw [valuation_image_commutes_with_matrix_mult _ m hm]; exact ⟨p, hp, rfl⟩,
    ⟨c₀, p₀ ᵥ* m, by rw [vector_set_commutes_with_matrix_transform]; exact Finset.mem_image_of_mem _ hp₀, by rw [e1, Matrix.smul_vecMul]⟩, ?_⟩
  rw [← hu]
  refine hl.map (RingHom.id F) (fun _ h => h) T.toAddMonoidHom T.map_smul (fun _ => rfl) (matrix_action_identity_matrix_transform_valuation_preservation E.κ m) 1 ?_
    (fun _ ⟨i, hi, h⟩ => ⟨_, Finset.mem_image_of_mem _ hi, h⟩)
    (fun g hg => by rw [span_eq_smul_span_one]; exact Submodule.subset_span (hg' d ▸ hg)) (by rw [span_eq_smul_span_one, hg']; rfl)
  rintro _ ⟨e, he, rfl⟩
  exact ⟨_, by rw [valuation_image_commutes_with_matrix_mult _ m hm]; exact ⟨e, he, rfl⟩, (hu e).symm⟩

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup
