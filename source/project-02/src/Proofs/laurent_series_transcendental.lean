import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2


namespace transcendental_laurent_series_valuation
open height_bound_conjectures_2.Field Polynomial IntermediateField Module
open scoped LaurentSeries

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem order_of_algebra_map_is_zero (j : K →ₐ[F] F⸨X⸩) (c : F) : (j (algebraMap F K c)).order = 0 := by
  rw [AlgHom.commutes]
  rw [LaurentSeries.algebraMap_apply]
  exact HahnSeries.order_C

theorem invariant_uniqueness {g₁ g₂ : ℕ} (h₁ : transcendental_growth_condition F K g₁) (h₂ : transcendental_growth_condition F K g₂) : g₁ = g₂ := by
  obtain ⟨φ, hφ⟩ := h₁.1
  obtain ⟨m, hm₁, hm₂⟩ := ((h₁.2 φ hφ).2.2.and (h₂.2 φ hφ).2.2).exists
  omega

theorem transcendental_from_order_one {g : ℕ} (hK : transcendental_growth_condition F K g) (j : K →ₐ[F] F⸨X⸩) {u : K}
    (hu : (j u).order < 0) : Transcendental F u := by
  refine (hK.2 u ?_).1
  rintro ⟨c, rfl⟩
  rw [order_of_algebra_map_is_zero] at hu
  exact lt_irrefl _ hu

theorem transcendental_element_valuation_membership [PerfectField F] (hO : dedekind_valuation_properties) (hS : transcendental_valuation_structure)
    (hK : transcendental_extension_field_extension_valuation F K) (j : K →ₐ[F] F⸨X⸩) {u : K} (hut : Transcendental F u)
    (hu : (j u).order < 0) {f : K} (hf : field_membership_via_valuation_subring j f) : f ∈ convex_closure F u := by
  obtain ⟨hcov, hW, -⟩ := hS F K hK u hut
  refine (hO K (convex_closure F u).toSubring hcov.1.is_dedekind_domain_2 hcov.1.fraction).1 _ le_rfl f ?_
  intro W hW'
  have over_field : Over F W := fun c => hW' (Subalgebra.algebraMap_mem _ c)
  exact hf W over_field ⟨u, (hW W over_field).1 hW', hu⟩

theorem valuation_genus_zero_isomorphism [PerfectField F] (b : extended_structure_field_extension_valuation) (gamma_reduced_eq : perfect_field_valuation_transfer) (h_le_hi : purely_transcendental F K)
    {g : ℕ} (hg : transcendental_growth_condition F K g) (j : K →ₐ[F] F⸨X⸩) (hj : ∃ t, (j t).order = 1) {u : K}
    (hu : F⟮u⟯ = ⊤) (ho : (j u).order < 0) : transcendental_growth_condition F K 0 ∧
      ∃ e : F[X] ≃ₐ[F] valuation_adjoin_subalgebra j, ∀ p, (e p : F⸨X⸩) = j (aeval u p) := by
  have ht := transcendental_from_order_one hg j ho
  obtain ⟨h0, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := (gamma_reduced_eq F K).1 u ht hu
  have hoff : field_membership_via_valuation_subring j u := (((gamma_reduced_eq F K).2 j h0 hj).2 u hu ho).1
  refine ⟨h0, ?_⟩
  let a : valuation_adjoin_subalgebra j := ⟨j u, Algebra.subset_adjoin ⟨u, hoff, rfl⟩⟩
  have complex_sign_to_zmod2 : ∀ p, ((aeval a p : valuation_adjoin_subalgebra j) : F⸨X⸩) = j (aeval u p) := fun p => by
    rw [aeval_subalgebra_coe, aeval_algHom_apply]
  have hinj : Function.Injective (aeval a : F[X] →ₐ[F] valuation_adjoin_subalgebra j) := by
    intro p q hpq
    have h1 := congrArg Subtype.val hpq
    rw [complex_sign_to_zmod2, complex_sign_to_zmod2] at h1
    exact (transcendental_iff_injective.mp ht) (j.toRingHom.injective h1)
  have hsurj : Function.Surjective (aeval a : F[X] →ₐ[F] valuation_adjoin_subalgebra j) := by
    have hle : valuation_adjoin_subalgebra j ≤ (aeval (j u)).range := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨f, hf, rfl⟩
      have hf' : f ∈ Algebra.adjoin F {u} :=
        nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat ▸ transcendental_element_valuation_membership b.valuation_props b.transcendental_valuation h_le_hi.1 j ht ho hf
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hf'
      obtain ⟨p, rfl⟩ := hf'
      exact ⟨p, aeval_algHom_apply j u p⟩
    intro c
    obtain ⟨p, hp⟩ := hle c.2
    exact ⟨p, Subtype.ext ((complex_sign_to_zmod2 p).trans ((aeval_algHom_apply j u p).symm.trans hp))⟩
  exact ⟨AlgEquiv.ofBijective _ ⟨hinj, hsurj⟩, fun p => complex_sign_to_zmod2 p⟩

end

theorem separable_degree_characterization {F : Type} [Field F] [PerfectField F] (h_meromorphic_entries : pair_existence_statement) (P : Pair F)
    (j : P.C.field →ₐ[F] F⸨X⸩) (hj : place_order_condition P.x j) (u : P.C.field)
    (e : F[X] ≃ₐ[F] valuation_adjoin_subalgebra j) (he : ∀ p, (e p : F⸨X⸩) = j (aeval u p)) (f : F[X])
    (hf : ∀ p : F[X], f ∣ p ↔ ∀ y ∈ P.Δ, integral_element_at_point y (aeval u p)) :
    f.Separable ∧ f.natDegree = P.frame_degree := by
  obtain ⟨-, I, hI, hI0, delta_bound_hypothesis, total_coeff_degree⟩ := h_meromorphic_entries F P j hj
  have h_deformation : Ideal.span {f} = I.comap e := by
    ext p
    rw [Ideal.mem_span_singleton, hf, Ideal.mem_comap, hI (aeval u p) (e p) (he p).symm]
  have is_unit_preserved_under_ring_map : I = (Ideal.span {f}).map e := by
    rw [h_deformation, Ideal.map_comap_of_surjective _ e.surjective]
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    apply hI0
    rw [is_unit_preserved_under_ring_map, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.map_bot]
  have left_kernel_of_one_minus_eps : (Ideal.span {f}).IsRadical := h_deformation ▸ delta_bound_hypothesis.comap e
  have is_radical : IsRadical f := fun n y hy => Ideal.mem_span_singleton.mp
    (left_kernel_of_one_minus_eps (Ideal.mem_radical_iff.mpr ⟨n, Ideal.mem_span_singleton.mpr hy⟩))
  refine ⟨PerfectField.separable_iff_squarefree.mpr
    ((isRadical_iff_squarefree_of_ne_zero rational_in_zmultiples_implies_zero).mp is_radical), ?_⟩
  rw [← finrank_quotient_span_eq_natDegree, ← total_coeff_degree]
  exact (Ideal.quotientEquivAlg _ I e is_unit_preserved_under_ring_map).toLinearEquiv.finrank_eq

section
open scoped RatFunc

def polynomial_to_hahn_series_alg_hom (F : Type) [Field F] : RatFunc F →ₐ[F] F⸨X⸩ where
  toRingHom := algebraMap (RatFunc F) F⸨X⸩
  commutes' c := by
    change algebraMap (RatFunc F) F⸨X⸩ (algebraMap F (RatFunc F) c) = algebraMap F F⸨X⸩ c
    rw [IsScalarTower.algebraMap_apply F F[X] (RatFunc F),
      ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) F⸨X⸩, LaurentSeries.algebraMap_apply,
      HahnSeries.C_apply]
    simp

theorem rat_func_X_maps_to_single_one (F : Type) [Field F] : polynomial_to_hahn_series_alg_hom F RatFunc.X = HahnSeries.single 1 1 := by
  change algebraMap (RatFunc F) F⸨X⸩ RatFunc.X = _
  exact RatFunc.coe_X

end

theorem inverse_X_generates_rational_function_field (F : Type) [Field F] : F⟮(RatFunc.X : RatFunc F)⁻¹⟯ = ⊤ := by
  rw [eq_top_iff, ← RatFunc.adjoin_X, adjoin_simple_le_iff]
  simpa using inv_mem (mem_adjoin_simple_self F (RatFunc.X : RatFunc F)⁻¹)

theorem inverse_X_generates_under_iso {F L : Type} [Field F] [Field L] [Algebra F L] (e : L ≃ₐ[F] RatFunc F) :
    F⟮e.symm (RatFunc.X : RatFunc F)⁻¹⟯ = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz : e z ∈ F⟮(RatFunc.X : RatFunc F)⁻¹⟯ := (inverse_X_generates_rational_function_field F) ▸ trivial
  have hm := (IntermediateField.mem_map (f := (e.symm : RatFunc F →ₐ[F] L)) _).mpr
    ⟨e z, hz, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at hm
  simpa using hm

end transcendental_laurent_series_valuation

theorem transcendental_laurent_series_valuation : implies_multi_hypothesis_e_field_extension_valuation_3 := by
  intro b gamma_reduced_eq _ h_meromorphic_entries theta_in_nonunits F _ _
  refine ⟨fun P => ?_, fun f hfm bilinear_form_sub_left => ?_⟩
  · obtain ⟨h_le_hi, -, hgen, -⟩ := b.words' F P.C
    obtain ⟨j, hj⟩ := (b.valuation_subring_coatom_2 F P.C).1 P.x
    have key : ∀ u f, P.monic_polynomial_divisibility_characterization u f →
        transcendental_growth_condition F P.C.field 0 ∧ f.Separable ∧ f.natDegree = P.frame_degree := by
      rintro u f ⟨hu, h_tendsto_sum, -, hf⟩
      have ho : (j u).order < 0 := lt_of_not_ge fun h => h_tendsto_sum ((hj.2 u).1 h)
      obtain ⟨h0, e, he⟩ := transcendental_laurent_series_valuation.valuation_genus_zero_isomorphism b gamma_reduced_eq h_le_hi hgen j hj.1 hu ho
      exact ⟨h0, transcendental_laurent_series_valuation.separable_degree_characterization h_meromorphic_entries P j hj u e he f hf⟩
    refine ⟨⟨fun hg => ?_, fun ⟨u, f, h⟩ => transcendental_laurent_series_valuation.invariant_uniqueness hgen (key u f h).1⟩,
      fun u f h => (key u f h).2⟩
    rw [hg] at hgen
    obtain ⟨⟨u, hu, ho⟩, -⟩ := (gamma_reduced_eq F P.C.field).2 j hgen hj.1
    obtain ⟨-, e, he⟩ := transcendental_laurent_series_valuation.valuation_genus_zero_isomorphism b gamma_reduced_eq h_le_hi hgen j hj.1 hu ho
    obtain ⟨-, I, hI, hI0, -, -⟩ := h_meromorphic_entries F P j hj
    let J : Ideal (Polynomial F) := I.comap e
    have j_squared_eq_neg_one : J ≠ ⊥ := by
      obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
      intro h
      have hm : e.symm a ∈ J := by simpa [J, Ideal.mem_comap] using haI
      rw [h, Ideal.mem_bot] at hm
      exact ha0 (by simpa using congrArg e hm)
    classical
    let g := Submodule.IsPrincipal.generator J
    have gj_nonneg : Ideal.span {g} = J := Submodule.IsPrincipal.span_singleton_generator J
    have hg0 : g ≠ 0 := fun h => j_squared_eq_neg_one (by rw [← gj_nonneg, h, Ideal.span_singleton_eq_bot.mpr rfl])
    refine ⟨u, normalize g, hu, fun h => not_le.mpr ho ((hj.2 u).2 h),
      Polynomial.monic_normalize hg0, fun p => ?_⟩
    rw [normalize_dvd_iff, ← Ideal.mem_span_singleton, gj_nonneg, Ideal.mem_comap]
    exact hI (Polynomial.aeval u p) (e p) (he p).symm
  · have fderiv_input : Transcendental F (RatFunc.X : RatFunc F) := RatFunc.transcendental_X
    obtain ⟨h0K, -⟩ := (gamma_reduced_eq F (RatFunc F)).1 RatFunc.X fderiv_input RatFunc.adjoin_X
    have h_purely_transcendental : purely_transcendental F (RatFunc F) := (((b.field_valuation_2 F (RatFunc F)).1 0).mp h0K).1
    obtain ⟨C, ⟨e⟩⟩ := b.shear_det F (RatFunc F) h_purely_transcendental
    obtain ⟨h_le_hi, -, hgen, -⟩ := b.words' F C
    let j : C.field →ₐ[F] LaurentSeries F := (transcendental_laurent_series_valuation.polynomial_to_hahn_series_alg_hom F).comp e.toAlgHom
    have h_j_single : j (e.symm RatFunc.X) = HahnSeries.single 1 1 := by
      simp [j, transcendental_laurent_series_valuation.rat_func_X_maps_to_single_one]
    have hj1 : ∃ t, (j t).order = 1 :=
      ⟨e.symm RatFunc.X, by rw [h_j_single]; exact HahnSeries.order_single one_ne_zero⟩
    obtain ⟨x, hx⟩ := (b.valuation_subring_coatom_2 F C).2.1 j hj1
    set u : C.field := e.symm (RatFunc.X⁻¹) with h_u_exists_2
    have hmul : j u * j (e.symm RatFunc.X) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel₀ RatFunc.X_ne_zero, map_one, map_one]
    have h_ju_ne_zero : j u ≠ 0 := fun h => by rw [h, zero_mul] at hmul; exact zero_ne_one hmul
    have ho : (j u).order < 0 := by
      have h1 := congrArg HahnSeries.order hmul
      rw [HahnSeries.order_mul h_ju_ne_zero (by rw [h_j_single]; exact HahnSeries.single_ne_zero one_ne_zero),
        HahnSeries.order_one, h_j_single, HahnSeries.order_single one_ne_zero] at h1
      omega
    have hu : IntermediateField.adjoin F {u} = ⊤ := transcendental_laurent_series_valuation.inverse_X_generates_under_iso e
    obtain ⟨-, ψ, hψ⟩ := transcendental_laurent_series_valuation.valuation_genus_zero_isomorphism b gamma_reduced_eq h_le_hi hgen j hj1 hu ho
    let I : Ideal (valuation_adjoin_subalgebra j) := (Ideal.span {f}).comap ψ.symm
    have hrf : (Ideal.span {f}).IsRadical := fun y hy => by
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hy
      exact Ideal.mem_span_singleton.mpr
        (bilinear_form_sub_left.squarefree.isRadical n y (Ideal.mem_span_singleton.mp hn))
    have hI0 : I ≠ ⊥ := by
      intro h
      have hm : ψ f ∈ I := by simp [I]
      rw [h, Ideal.mem_bot, map_eq_zero_iff _ ψ.injective] at hm
      exact hfm.ne_zero hm
    obtain ⟨Δ, h, h', hΔ⟩ := theta_in_nonunits F C x j I hx hI0 (hrf.comap ψ.symm)
    refine ⟨⟨C, x, Δ, h, h'⟩, u, hu, fun hx' => not_le.mpr ho ((hx.2 u).2 hx'), hfm, fun p => ?_⟩
    rw [← Ideal.mem_span_singleton, ← hΔ (Polynomial.aeval u p) (ψ p) (hψ p).symm]
    simp [I]

end bounded_height_framework.smooth_proper_integral_curve
