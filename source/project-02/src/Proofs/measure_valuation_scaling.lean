import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation
open scoped NNReal Classical

namespace scale_params

section Span

variable {R K M : Type} [CommRing R] [Field K] [Algebra R K] [AddCommGroup M] [Module K M] [Module R M]
  [IsScalarTower R K M]

theorem span_smul_image_eq_map (c : K) (S : Set M) :
    Submodule.span R ((c • ·) '' S) =
      (Submodule.span R S).map (DistribSMul.toLinearMap R M c) := by
  rw [← Submodule.span_image]
  rfl

theorem span_smul_membership_iff {c : K} (hc : c ≠ 0) (S : Set M) (w : M) :
    w ∈ Submodule.span R ((c • ·) '' S) ↔ c⁻¹ • w ∈ Submodule.span R S := by
  rw [span_smul_image_eq_map, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [inv_smul_smul₀ hc] using hy
  · intro h
    exact ⟨_, h, by simp [smul_inv_smul₀ hc]⟩

end Span

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

theorem sup_mul_distributes {ι : Type} {V : ValuationSubring F} (s : Finset ι) (a : V.ValueGroup) (f : ι → V.ValueGroup) :
    (s.sup fun i => a * f i) = a * s.sup f := by
  induction s using Finset.induction_on with
  | empty => simp [bot_eq_zero]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih]
    exact (Monotone.map_sup (f := (a * ·)) (fun _ _ h => mul_le_mul_right h a) _ _).symm

theorem val_algebraMap_eq_id {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {c : Ω} (hc : c ≠ 0) :
    V.valuation (algebraMap Ω F c) = 1 :=
  (V.valuation_eq_one_iff ⟨_, hV c⟩).1
    (IsUnit.of_mul_eq_one (a := (⟨_, hV c⟩ : V)) ⟨_, hV c⁻¹⟩ (by ext; simp [hc]))

variable {c : Ω} (d : Finset (ExtData Ω F ρ))

theorem image_smul_as_set : ((e_image_finset (d.image (ExtData.smul_2 c)) : Finset (Fin ρ → Ω)) : Set (Fin ρ → Ω)) =
    (c • ·) '' (e_image_finset d : Set (Fin ρ → Ω)) := by
  simp only [e_image_finset, Finset.coe_image, Set.image_image]
  rfl

theorem image_under_scalar_mul_eq_smul_image : ((g_image_finset (d.image (ExtData.smul_2 c)) : Finset (multiplicative_submultiplicative F ρ)) : Set (multiplicative_submultiplicative F ρ)) =
    (algebraMap Ω F c • ·) '' (g_image_finset d : Set (multiplicative_submultiplicative F ρ)) := by
  simp only [g_image_finset, Finset.coe_image, Set.image_image]
  congr 1
  funext i
  exact (algebraMap_smul F c i.g).symm

theorem measure_scales_by_valuation (V : ValuationSubring F) :
    value_group_s (d.image (ExtData.smul_2 c)) V = V.valuation (algebraMap Ω F c) * value_group_s d V := by
  unfold value_group_s
  rw [Finset.sup_image, ← sup_mul_distributes]
  congr 1
  funext i
  simp [ExtData.smul_2, Algebra.smul_def]

theorem volume_scales_by_valuation (V : ValuationSubring F) :
    sign_of_bool (d.image (ExtData.smul_2 c)) V = V.valuation (algebraMap Ω F c) * sign_of_bool d V := by
  unfold sign_of_bool
  rw [Finset.sup_image, ← sup_mul_distributes]
  congr 1
  funext i
  simp [ExtData.smul_2, Algebra.smul_def]

variable {d}

theorem valuation_invariant_under_scaling_scaling_valuation_measure (b : Valuation Ω ℝ≥0) (hc : c ≠ 0) : bounded_degree_set b (d.image (ExtData.smul_2 c)) = bounded_degree_set b d := by
  ext v
  simp only [bounded_degree_set, Set.mem_ofPred_eq, Finset.forall_mem_image]
  refine forall₂_congr fun i _ => ?_
  rw [image_smul_as_set, span_smul_membership_iff hc, smul_smul]
  have h : c⁻¹ * (i.smul_2 c).c = i.c := by simp [ExtData.smul_2, hc]
  rw [h]

theorem predicate_preserved_under_scaling {E P : Set (Fin ρ → Ω)} {G : Set (multiplicative_submultiplicative F ρ)} {V : ValuationSubring F} {u x σ : F}
    (hc : c ≠ 0) (h : hyperbolic_graph_data E P G V u x σ) :
    hyperbolic_graph_data E ((c • ·) '' P) ((algebraMap Ω F c • ·) '' G) V (algebraMap Ω F c * u) x (algebraMap Ω F c * σ) := by
  obtain ⟨p, hp, ⟨c₀, p₀, hp₀, rfl⟩, w, hw⟩ := h
  refine ⟨c₀ • p₀, hp, ⟨c₀ / c, c • p₀, ⟨p₀, hp₀, rfl⟩, ?_⟩, algebraMap Ω F c • w, ?_⟩
  · rw [smul_smul, div_mul_cancel₀ _ hc]
  have key : (fun e => (algebraMap Ω F c * u) • up F e) '' E ∪
      {((algebraMap Ω F c * u) / x) • up F (c₀ • p₀), (algebraMap Ω F c • w, algebraMap Ω F c * σ)} =
      (algebraMap Ω F c • ·) '' ((fun e => u • up F e) '' E ∪ {(u / x) • up F (c₀ • p₀), (w, σ)}) := by
    rw [Set.image_union, Set.image_pair, Set.image_image]
    congr 1
    · congr 1
      funext e
      rw [smul_smul]
    · rw [smul_smul, mul_div_assoc]
      rfl
  rw [key, span_smul_image_eq_map, span_smul_image_eq_map, hw]

variable {t : Ω} {E : Ext Ω F ρ r} {n : ℕ} {b : Valuation Ω ℝ≥0}

theorem base_case_preserved_under_scaling (hc : c ≠ 0) (h : ext_is_good E n d) : ext_is_good E n (d.image (ExtData.smul_2 c)) where
  base := by
    obtain ⟨⟨i, hi, hci⟩, hs⟩ := h.base
    refine ⟨⟨i.smul_2 c, Finset.mem_image_of_mem _ hi, mul_ne_zero hc hci⟩, ?_⟩
    rw [image_smul_as_set, eq_top_iff]
    intro v _
    rw [span_smul_membership_iff hc, hs]
    trivial
  sec V hV := by
    have h1 := val_algebraMap_eq_id hV hc
    obtain ⟨h₁, h₂, h₃⟩ := h.sec V hV
    refine ⟨by rw [measure_scales_by_valuation, h1, one_mul, h₁], by rw [volume_scales_by_valuation, h1, one_mul, h₂], ?_⟩
    intro i' hi' j
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    have e : (i.smul_2 c).g.1 j - (i.smul_2 c).g.2 * E.place_product_bound V j = algebraMap Ω F c * (i.g.1 j - i.g.2 * E.place_product_bound V j) := by
      simp only [ExtData.smul_2, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
      simp only [Algebra.smul_def]
      ring
    rw [measure_scales_by_valuation, h1, one_mul, e, map_mul, h1, one_mul]
    exact h₃ i hi j

theorem preserved_under_scaling_scaling_valuation_measure_2 (hc : c ≠ 0) {V : ValuationSubring F} (h : approximation_conditions_one_point_action_gl_transform t E b d V) : approximation_conditions_one_point_action_gl_transform t E b (d.image (ExtData.smul_2 c)) V := by
  have hC : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
  obtain ⟨u, x, σ, hu, hx, hσ, hvu, hxV, h_approx_cond_2, heq⟩ := h
  refine ⟨algebraMap Ω F c * u, x, algebraMap Ω F c * σ, mul_ne_zero hC hu, hx, mul_ne_zero hC hσ,
    by rw [map_mul, hvu, measure_scales_by_valuation], hxV, ?_, ?_⟩
  · rw [valuation_invariant_under_scaling_scaling_valuation_measure b hc, image_smul_as_set, image_under_scalar_mul_eq_smul_image]
    exact predicate_preserved_under_scaling hc h_approx_cond_2
  · rw [map_mul] at heq
    have := congrArg (V.valuation (algebraMap Ω F c) ^ 3 * ·) heq
    simp only [map_mul, mul_pow] at this ⊢
    simpa only [mul_assoc, mul_left_comm] using this

theorem preserved_under_scaling_scaling_valuation_measure_3 (hc : c ≠ 0) {V : ValuationSubring F} (h : ext_kappa_in_span E d V) : ext_kappa_in_span E (d.image (ExtData.smul_2 c)) V := by
  have hC : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
  intro i' hi'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
  have h_set_eq_singleton : {ω | ∃ i' ∈ d.image (ExtData.smul_2 c), ∃ i'' ∈ d.image (ExtData.smul_2 c), ω = i'.s • ratio_pair E.a E.X.D i''.φ} =
      (algebraMap Ω F c • ·) '' {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • ratio_pair E.a E.X.D i''.φ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨choice_I2_lower_bound, h1, rfl⟩, _, ⟨choice_alpha_exponential_bound, h2, rfl⟩, rfl⟩
      exact ⟨_, ⟨choice_I2_lower_bound, h1, choice_alpha_exponential_bound, h2, rfl⟩, by rw [show (choice_I2_lower_bound.smul_2 c).s = algebraMap Ω F c * choice_I2_lower_bound.s from Algebra.smul_def c choice_I2_lower_bound.s, mul_smul]; rfl⟩
    · rintro ⟨_, ⟨choice_I2_lower_bound, h1, choice_alpha_exponential_bound, h2, rfl⟩, rfl⟩
      exact ⟨_, ⟨choice_I2_lower_bound, h1, rfl⟩, _, ⟨choice_alpha_exponential_bound, h2, rfl⟩, by rw [show (choice_I2_lower_bound.smul_2 c).s = algebraMap Ω F c * choice_I2_lower_bound.s from Algebra.smul_def c choice_I2_lower_bound.s, mul_smul]; rfl⟩
  have h_preservation_2 : valuation_subring_ring_hom_quadratic_adjoin_valuation E.κ (i.smul_2 c).g = algebraMap Ω F c • valuation_subring_ring_hom_quadratic_adjoin_valuation E.κ i.g := by
    rw [← linear_map_from_kappa_apply, ← linear_map_from_kappa_apply, ← map_smul]
    congr 1
    exact (algebraMap_smul F c i.g).symm
  rw [h_set_eq_singleton, span_smul_membership_iff hC, h_preservation_2, inv_smul_smul₀ hC]
  exact h i hi

theorem preserved_under_scaling_scaling_valuation_measure_4 {μ : valuation_subring_data_reduced_basis_valuation Ω F → ℝ} (h : ext_is_bounded_by_mu t E b d μ) : ext_is_bounded_by_mu t E b (d.image (ExtData.smul_2 c)) μ := by
  intro y V hV
  obtain ⟨c₀, hc₀, hl, hle⟩ := h y V hV
  refine ⟨c₀, hc₀, hl, ?_⟩
  rw [measure_scales_by_valuation, volume_scales_by_valuation]
  have := mul_le_mul_right hle (V.valuation (algebraMap Ω F c) ^ 3)
  simp only [mul_pow] at this ⊢
  simpa only [mul_assoc, mul_left_comm] using this

theorem invariant_under_nonzero_scalar [alg_closed_char_zero_with_transcendental_ext Ω F] (hM : valuation_multiplicative_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (X : Frame Ω F) (μ : valuation_subring_data_reduced_basis_valuation Ω F → ℝ) (m : ℤ)
    {a : Ω} (ha : a ≠ 0) (q : F) : weighted_sum_with_shift X μ m (a • q) = weighted_sum_with_shift X μ m q := by
  have : property_closed_under_division Ω (a • q) = property_closed_under_division Ω q := by
    unfold property_closed_under_division
    congr 1
    funext P
    rw [Algebra.smul_def]
    exact P.valuation_algebra_map_smul hM hC ha q
  rw [weighted_sum_with_shift, weighted_sum_with_shift, this]

theorem preserved_under_scaling_scaling_valuation_measure_5 [alg_closed_char_zero_with_transcendental_ext Ω F] (hM : valuation_multiplicative_reduced_basis_valuation) (hO : valuation_trivial_on_base_reduced_basis_valuation) (hc : c ≠ 0) {μ : valuation_subring_data_reduced_basis_valuation Ω F → ℝ}
    {𝒱 : Finset (ValuationSubring F)} {z : ℝ} (h : bounded_depth_valuation_condition t E n b d μ 𝒱 z) :
    bounded_depth_valuation_condition t E n b (d.image (ExtData.smul_2 c)) μ 𝒱 z where
  t_maps_to_aeval := h.t_maps_to_aeval
  depth := preserved_under_scaling_scaling_valuation_measure_4 h.depth
  top q hq zero_character_bounded_denominator frame_derivative_formula := by
    have hq' : c⁻¹ • q ≠ 0 := by
      rw [Algebra.smul_def]
      exact mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero hc)) zero_character_bounded_denominator
    have := h.top (c⁻¹ • q) (Submodule.smul_mem _ _ hq) hq' fun V hV => by
      have e : V.valuation (algebraMap Ω F c⁻¹) * V.valuation (algebraMap Ω F c) = 1 := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]
      rw [Algebra.smul_def, map_mul, frame_derivative_formula V hV, volume_scales_by_valuation, ← mul_assoc, e, one_mul]
    rwa [invariant_under_nonzero_scalar hM hO _ _ _ (inv_ne_zero hc)] at this
  twist q hq zero_character_bounded_denominator frame_derivative_formula := by
    have hq' : c⁻¹ • q ≠ 0 := by
      rw [Algebra.smul_def]
      exact mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero hc)) zero_character_bounded_denominator
    have := h.twist (c⁻¹ • q) (Submodule.smul_mem _ _ hq) hq' fun V hV => by
      have e : V.valuation (algebraMap Ω F c⁻¹) * V.valuation (algebraMap Ω F c) = 1 := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]
      rw [Algebra.smul_def, map_mul, frame_derivative_formula V hV, measure_scales_by_valuation, ← mul_assoc, e, one_mul]
    rwa [invariant_under_nonzero_scalar hM hO _ _ _ (inv_ne_zero hc)] at this
  can := h.can

theorem preserved_under_scaling_scaling_valuation_measure_6 (hc : c ≠ 0) (h : quotient_etale_pderiv_vanishing L t E n b d) : quotient_etale_pderiv_vanishing L t E n b (d.image (ExtData.smul_2 c)) where
  adm := base_case_preserved_under_scaling hc h.adm
  submodule_family_from_aux V hV := preserved_under_scaling_scaling_valuation_measure_2 hc (h.submodule_family_from_aux V hV)
  log V hV := preserved_under_scaling_scaling_valuation_measure_3 hc (h.log V hV)
  monic_degree_bound := by
    rw [valuation_invariant_under_scaling_scaling_valuation_measure b hc]
    exact h.monic_degree_bound

theorem preserved_under_scaling_scaling_valuation_measure_7 (hc : c ≠ 0) {z y : ℝ} (h : ext_is_approximable E b d z y) : ext_is_approximable E b (d.image (ExtData.smul_2 c)) z y := by
  unfold ext_is_approximable at h ⊢
  rw [valuation_invariant_under_scaling_scaling_valuation_measure b hc]
  exact h

end scale_params

open scale_params in
theorem opaque_theorem_8 : implies_bounded_lifting := by
  intro k L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ b n d y c hc hG
  obtain ⟨hF, z, μ, 𝒱, hP, hC⟩ := hG
  exact ⟨preserved_under_scaling_scaling_valuation_measure_6 hc hF, z, μ, 𝒱, preserved_under_scaling_scaling_valuation_measure_7 hc hP, preserved_under_scaling_scaling_valuation_measure_5 k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio k.def_X.trivial_on_base hc hC⟩

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
