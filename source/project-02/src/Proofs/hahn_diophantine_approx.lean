import Proofs.reduction_compatibility_uniqueness_2
import Proofs.place_evaluation_vanishing
import Proofs.bivariate_transcendence

namespace bounded_height_framework.smooth_proper_integral_curve.admissible_growth
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height derivation_interpolation_data geometric_setup_field_extension_valuation
open smooth_proper_integral_curve.extended_curve_data

def diophantine_approximation_condition_hahn_series_laurent_diophantine_approximation_3 (Φ : geometric_setup_field_extension_valuation) (U : Φ.X.Opens) (S : Φ.K → Set Φ.K) (m : ℕ) : Prop := ∀ N : ℕ+, ∃ (M : ℕ) (N' : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.pullback_context E) (τ κ : φ.C.field), φ.period_matrix_structure (κ • D E _ τ) →
    ∃ Z : Finset (φ.C.field × φ.C.field), Z.card ≤ M ∧ (∀ z ∈ Z, derivative_pair_condition E τ M z) ∧ ∀ β (η : Φ.K) η', norm_structure_extended_scheme_height_properties β →
      frame_condition_D φ.q (β N) U (S η) → stalk_eval_at_point φ.q (η / Φ.c (derivative_region φ.q) ^ m) η' →
        ∃ z ∈ Z, η' * κ ^ m * (z.1 / z.2) ^ m ∈ β (N * N')

theorem finite_cover_implies_property {Φ : geometric_setup_field_extension_valuation} {U : Φ.X.Opens} {S : Φ.K → Set Φ.K} {V : Φ.T.Opens} {g : Set Γ(Φ.T, V)}
    {m : ℕ} (fin : g.Finite) (h : section_height_finiteness Φ U S g m) : diophantine_approximation_condition_hahn_series_laurent_diophantine_approximation_3 Φ U S m := by
  classical
  intro N
  obtain ⟨M, N', hM⟩ := h N
  refine ⟨M, N', fun E _ _ φ τ κ hκ => ?_⟩
  have hfin : (⋃ a ∈ g, {γ | stalk_value_at_closed_point φ.t a γ}).Finite := fin.biUnion fun a _ =>
    Set.Subsingleton.finite fun γ ⟨_, h₁⟩ γ' ⟨_, h₂⟩ => h₁.symm.trans h₂
  obtain ⟨H, hH⟩ := (hfin.image logHeight₁).bddAbove
  obtain ⟨Z, h1, h2, h3⟩ := hM E φ τ κ (max 0 H) (le_max_left _ _) hκ fun a ha γ hγ =>
    (hH ⟨γ, Set.mem_biUnion ha hγ, rfl⟩).trans (le_max_right _ _)
  refine ⟨Z.image fun z => (z.1, z.2.1), Finset.card_image_le.trans h1, fun z hz => ?_, fun β η η' hβ hb hη => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨(h2 w hw).1, (h2 w hw).2.1, (h2 w hw).2.2.1⟩
  · obtain ⟨z, hz, hf⟩ := h3 β η η' hβ hb hη
    exact ⟨_, Finset.mem_image_of_mem _ hz, hf.elim (·.2.1) (·.2.1)⟩

open place_evaluation_reduction_compat in
theorem explicit_family_satisfies_property (hK : verification_structure_A) (Φ : geometric_setup_field_extension_valuation) (P : Φ.finite_derivation_data) (U : Φ.X.Opens) (a : P.B) (m : ℕ) (u_maximal : U ≤ P.U)
    (hu : ∀ z ∈ U, regular_and_invertible z (P.ι (P.δ a))) :
    diophantine_approximation_condition_hahn_series_laurent_diophantine_approximation_3 Φ U (fun η => {η * P.ι a ^ m / (P.e * P.ι (P.δ a)) ^ m}) m := by
  intro N
  obtain ⟨d, hd⟩ := hK.bounded_specialization_prop _ _ P.δ P.derivation_is_jacobian_2 a
  refine ⟨d + 1, N, fun E _ _ φ τ κ group_convolution_form => ?_⟩
  by_cases hU : derivative_region φ.q ∈ U
  swap
  · exact ⟨∅, by simp, by simp, fun β η η' _ hb _ => absurd hb.1 hU⟩
  obtain ⟨t, ρ, hres⟩ := (hK.mv_poly_iterated Φ E φ P.toaffine_cover_pair).1 (u_maximal hU)
  obtain ⟨hgen, -⟩ := (hK.mv_poly_iterated Φ E φ P.toaffine_cover_pair).2 t ρ hres
  have hV := hK.stalk_specialization
  have h_u_fourth_bound := P.unit _ (u_maximal hU)
  obtain ⟨he, hc⟩ := div_ne_zero_iff.1 h_u_fourth_bound.1
  obtain ⟨ε, hε⟩ := stalk_image_subring_reduction_compatibility h_u_fourth_bound.2.1
  have hε0 := (nonzero_iff_nonvanishing hV hε).2 h_u_fourth_bound
  have hδ := (nonzero_iff_nonvanishing hV (hres.2.2 (P.δ a))).2 (hu _ hU)
  have hκ : κ ≠ 0 := fun h => group_convolution_form.1 (by rw [h, zero_smul])
  have complex_sign_to_zmod2 := place_evaluation_multiplicative (hres.2.2 (P.δ a)) hε
  refine ⟨{(ρ a, ρ (P.δ a) * ε * κ)}, by simp, fun z hz => ?_,
    fun β η η' hβ hb hη => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩
  · obtain rfl := Finset.mem_singleton.1 hz
    refine ⟨?_, mul_ne_zero (mul_ne_zero hδ hε0) hκ, (hd E _ t ρ hgen hδ).2.trans d.le_succ⟩
    refine (group_convolution_form.2 _ _ _ _ ?_ (hres.2.2 a) complex_sign_to_zmod2).trans (smul_smul _ _ _)
    rw [power_condition, mul_assoc, div_mul_cancel₀ _ hc]
    exact P.slope a
  · obtain ⟨w, hw1, exists_lift_with_decomposition⟩ := hb.2 _ rfl
    have h1 : w * (ρ (P.δ a) * ε) ^ m = η' * ρ a ^ m := by
      refine valuation_point_uniqueness hV (place_evaluation_multiplicative exists_lift_with_decomposition (place_evaluation_power complex_sign_to_zmod2 _)) ?_
      convert place_evaluation_multiplicative hη (place_evaluation_power (hres.2.2 a) m) using 1
      have := (hu _ hU).1
      rw [mul_pow, mul_pow, div_pow]
      field_simp
    have h2 : η' * κ ^ m * (ρ a / (ρ (P.δ a) * ε * κ)) ^ m = w := by
      rw [div_pow, mul_pow _ κ, ← mul_div_assoc,
        div_eq_iff (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hδ hε0)) (pow_ne_zero _ hκ))]
      linear_combination (-κ ^ m) * h1
    dsimp only
    rw [h2]
    exact hβ.mono _ _ hw1

theorem affine_open_cover_with_finite_families (b : verification_structure_A) (R : submodule_filtration_floor_decomposition) (p : local_section_height_bound) (Φ : geometric_setup_structure) :
    ∃ (ν : ℕ) (U : Fin ν → Φ.X.Opens), ⨆ j, U j = ⊤ ∧ ∀ j, IsAffineOpen (U j) ∧ ∀ m, ∃ S,
      diophantine_approximation_condition_hahn_series_laurent_diophantine_approximation_3 Φ.togeometric_setup_field_extension_valuation (U j) S m ∧
        ∀ η, (S η).Finite ∧ ∀ z ∈ U j, η / Φ.log_of_bounded z ^ m ∈ stalk_image_subring z → S η ⊆ stalk_image_subring z := by
  obtain ⟨ν, U, P, a, hU, h⟩ := R Φ
  refine ⟨ν, U, hU, fun j => ⟨(h j).1, fun m => ?_⟩⟩
  obtain ⟨-, le, u, c⟩ := h j
  have r : ∀ z ∈ U j, ∀ s, (P j).ι s ∈ stalk_image_subring z := fun z hz s => ((b.val_ring_axioms Φ.X).2.2 _ (P j).mem s z (le hz)).1
  have key : ∀ η, ∀ z ∈ U j, η / Φ.log_of_bounded z ^ m ∈ stalk_image_subring z →
      η * (P j).ι (a j) ^ m / (P j).e ^ m ∈ stalk_image_subring z := fun η z hz H => by
    have v := (P j).unit z (le hz)
    obtain ⟨e0, c0⟩ := div_ne_zero_iff.1 v.1
    have pair_zero_eq_encode_decode_state := (div_ne_zero_iff.1 (u z hz).1).2
    convert mul_mem (mul_mem H (pow_mem v.2.2 m)) (pow_mem (u z hz).2.1 m) using 1
    rw [geometric_setup_structure.log_of_bounded, inv_div, div_pow, div_pow, div_pow]
    field_simp
  rcases c with c | c
  · refine ⟨_, finite_cover_implies_property (P j).finite (p _ (P j) (U j) _ le), fun η =>
      ⟨((((Set.finite_range _).union (Set.finite_range _)).union
        ((P j).finite.image2 _ Set.finite_univ)).image _).insert _, fun z hz H => ?_⟩⟩
    rintro _ (rfl | ⟨s, -, rfl⟩)
    · have := mul_mem (key η z hz H) (pow_mem (c z hz).2.2 m)
      rwa [inv_pow, ← div_eq_mul_inv, div_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ (c z hz).1)] at this
    · exact r z hz s
  · refine ⟨_, explicit_family_satisfies_property b _ (P j) (U j) (a j) _ le c, fun η => ⟨Set.toFinite _, fun z hz H => ?_⟩⟩
    rintro _ rfl
    have := mul_mem (key η z hz H) (pow_mem (c z hz).2.2 m)
    rwa [inv_pow, ← div_eq_mul_inv, div_div, ← mul_pow] at this

open pair_with_step_bound in
theorem main_implication_hahn_series_laurent_diophantine_approximation : verification_structure_A → function_range_characterization → submodule_filtration_floor_decomposition → local_section_height_bound → cells_condition := by
  classical
  intro hK hE hR hP Φ ν ν' s r k ha hs
  obtain ⟨cf, cl, hf⟩ := hE Φ
  choose O j hO hj hreg using hK.local_regulation Φ.X ν ν' Φ.log_of_bounded s r k cl hs
  have : CompactSpace Φ.X := QuasiCompact.compactSpace_of_compactSpace (Φ.π ≫ Φ.b)
  obtain ⟨m, hm, μ, W, V, η, hW, hη⟩ := hK.mv_poly_approximation Φ.X Φ.T Φ.π Φ.log_of_bounded O cl (fun y => by
    obtain ⟨m, hm, V, s, h1, h2, h3⟩ := ha ⊤ y trivial
    exact ⟨m, hm, V, s, h1, fun z hz => (h3 z hz).1, h2⟩) hO
  choose y hy using fun i => (hη i).1
  obtain ⟨μ', U, hU, hcell⟩ := affine_open_cover_with_finite_families hK hR hP Φ
  choose S hS hS' using fun j => (hcell j).2 m
  have hunit : ∀ i, ∀ z ∈ W i, regular_and_invertible z (η i / Φ.log_of_bounded z ^ m) := fun i => (hη i).2.2.2.2
  have h_homogeneous_in_set : ∀ i z, Φ.π z ∈ V i → η i / Φ.log_of_bounded z ^ m ∈ stalk_image_subring z := fun i => (hη i).2.2.2.1
  obtain ⟨N₁, hN⟩ := hK.specialization_property_2 Φ.togeometric_setup_field_extension_valuation _ _ W V U
    (fun i => Set.range fun i' => s i' ^ m / (r (j (y i)) ^ m * η i ^ k))
    (fun i j => S j (η i)) hW hU
    (fun i => ⟨(hη i).2.1, (hη i).2.2.1, Set.finite_range _, by
      rintro _ ⟨i', rfl⟩ z hz
      exact hreg _ z (hy i hz) m _ i' (hunit i z hz)⟩)
    fun i j => ⟨(hcell j).1, (hS' j _).1, fun f hf z hz => (hS' j _).2 z hz.1 (h_homogeneous_in_set i z hz.2) hf⟩
  choose M N' hM using fun j => hS j N₁
  refine ⟨m, hm, ∑ j, M j, N₁ * ∏ j, N' j, fun E _ _ φ x a b h2 ha hb => ?_⟩
  have ht : (x.1 ≫ φ.i) ≫ Φ.π = φ.t := by
    rw [Category.assoc, φ.isPullback.w, ← Category.assoc, x.2, Category.id_comp]
  have hq : φ.q ≫ Φ.π = spec (algebraMap E φ.C.field) ≫ (x.1 ≫ φ.i) ≫ Φ.π := by
    rw [ht, Category.assoc, φ.isPullback.w, ← Category.assoc, (hK.curve_over_field_axiom_2 E φ.C).1]
  have hw : derivative_region (x.1 ≫ φ.i) = φ.i x.sequence_term := Scheme.Hom.comp_apply _ _ _
  have hπ : ∀ z, Φ.π (φ.i z) = derivative_region φ.t := fun z => by
    rw [← Scheme.Hom.comp_apply, φ.isPullback.w, Scheme.Hom.comp_apply]
    exact congrArg _ ((inferInstance : Subsingleton (PrimeSpectrum E)).elim _ _)
  have hgen : φ.i (genericPoint φ.C.X) ∉ Set.range Φ.z := fun h => h2
    (((genericPoint_specializes x.sequence_term).map φ.i.continuous).mem_closed Φ.z.isClosedEmbedding.isClosed_range h)
  obtain ⟨τ, κ, l, hτ, hl, hκ, cone_witt_cond⟩ := hK.specialization_property_3 _ E φ x
  obtain ⟨l₀, hl₀, fiber_product_construction⟩ := hK.global_regulation Φ.X ν ν' Φ.log_of_bounded s r k cl hs E _ a b m ha hb
  choose Z morphism_evaluation_at_points hZ' sum_coeff using fun j => hM j E φ τ κ hκ
  have hfw : regular_and_invertible (derivative_region (x.1 ≫ φ.i)) (Φ.f (derivative_region (x.1 ≫ φ.i))) := (hf _).2.2 (by rwa [hw])
  obtain ⟨ε, hε, hε'⟩ := exists_nonzero_coefficient_reduction_compatible (f := (Φ.f (derivative_region (x.1 ≫ φ.i)))⁻¹) hK.stalk_specialization
    ⟨inv_ne_zero hfw.1, hfw.2.2, by rw [inv_inv]; exact hfw.2.1⟩
  have key : ∀ i : {i // derivative_region (x.1 ≫ φ.i) ∈ W i}, ∃ η' A,
      stalk_eval_at_point φ.q (η i / Φ.c (derivative_region φ.q) ^ m) η' ∧
      stalk_eval_at_point (x.1 ≫ φ.i) (η i / Φ.log_of_bounded (derivative_region (x.1 ≫ φ.i)) ^ m) A ∧
      periodic_function_structure x (φ.i ⁻¹' Set.range Φ.z) m τ (η' * κ ^ m) (A * ε ^ m * l ^ m) := fun ⟨i, hi⟩ => by
    have hr : ∀ z ∉ φ.i ⁻¹' Set.range Φ.z, η i / Φ.c (φ.i z) ^ m ∈ stalk_image_subring (φ.i z) := fun z hz => by
      have hu := (hf (φ.i z)).2.2 hz
      have frame_derivative_formula : Φ.π (φ.i z) ∈ V i := by
        rw [hπ, ← hπ x.sequence_term, ← hw]
        exact (hη i).2.1 hi
      convert mul_mem (h_homogeneous_in_set i _ frame_derivative_formula) (pow_mem hu.2.2 m) using 1
      have := hu.1
      have := (hK.sieve_main_bounds_3 Φ.togeometric_setup_field_extension_valuation (φ.i z)).1
      rw [geometric_setup_structure.log_of_bounded, div_pow, inv_pow]
      field_simp
    obtain ⟨η', eta_bound⟩ := stalk_image_subring_reduction_compatibility (p := φ.q) (f := η i / Φ.c (derivative_region φ.q) ^ m) (by
      rw [show derivative_region φ.q = _ from (hK.iterative_approx_estimates _ _ φ.i).1]
      exact hr _ hgen)
    obtain ⟨A, h_poly_coeff_nonneg, hA⟩ := exists_nonzero_coefficient_reduction_compatible hK.stalk_specialization (hunit i _ hi)
    refine ⟨η', A, eta_bound, hA, cone_witt_cond _ m _ _ _ hr eta_bound ?_ (mul_ne_zero h_poly_coeff_nonneg (pow_ne_zero _ hε))⟩
    convert place_evaluation_multiplicative hA (place_evaluation_power hε' m) using 1
    have := hfw.1
    have := (hK.sieve_main_bounds_3 Φ.togeometric_setup_field_extension_valuation (derivative_region (x.1 ≫ φ.i))).1
    rw [geometric_setup_structure.log_of_bounded, div_pow, inv_pow]
    field_simp
  choose η' A eta_bound hA hY using key
  refine ⟨τ, l₀ * (ε ^ m * l ^ m) ^ k, Set.range fun i => (η' i * κ ^ m, A i * ε ^ m * l ^ m),
    Finset.univ.biUnion Z, hτ,
    mul_ne_zero hl₀ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hε) (pow_ne_zero _ hl))), Set.finite_range _, ?_,
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => morphism_evaluation_at_points j), fun z hz => ?_, fun β hβ => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hY i
  · obtain ⟨j, -, hz⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩ := hZ' j z hz
    exact ⟨t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))⟩
  · obtain ⟨i, ⟨hi, hb⟩, hb'⟩ := hN E (x.1 ≫ φ.i) β hβ
    refine ⟨_, ⟨⟨i, hi⟩, rfl⟩, ⟨j (y i), fun i' => ?_⟩, fun β' hβ' is_unit_preserved_under_ring_map => ?_⟩
    · obtain ⟨G, hG, hG'⟩ := hb _ ⟨i', rfl⟩
      have := fiber_product_construction _ _ _ _ i' (j (y i)) (by
        rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (hj _))
          (pow_ne_zero _ (div_ne_zero_iff.1 (hunit i _ hi).1).1))]) hG' (hA ⟨i, hi⟩)
      refine ⟨G, hβ.mono _ _ hG, ?_⟩
      dsimp only
      rw [mul_assoc (A _), mul_pow (A _), mul_right_comm, this, mul_assoc]
    · obtain ⟨j', hj'⟩ := hb' _ _ φ.q β' hβ' is_unit_preserved_under_ring_map hq
      obtain ⟨z, hz, hz'⟩ := sum_coeff j' β' _ _ hβ' hj' (eta_bound ⟨i, hi⟩)
      refine ⟨z, Finset.mem_biUnion.2 ⟨j', Finset.mem_univ _, hz⟩, ?_⟩
      rw [← Finset.mul_prod_erase _ N' (Finset.mem_univ j'), ← mul_assoc]
      exact hβ'.mono _ _ hz'

end bounded_height_framework.smooth_proper_integral_curve.admissible_growth
