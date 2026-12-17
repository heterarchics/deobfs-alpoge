import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation
open scoped NNReal Classical Matrix

namespace subadditive_monotone_function_weight_system_pairing_2

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

theorem valuation_bound_on_span_valuation_bound_span_transfer (V : ValuationSubring F) (φ : multiplicative_submultiplicative F ρ →ₗ[F] F) {S : Set (multiplicative_submultiplicative F ρ)} {M : V.ValueGroup}
    (h : ∀ s ∈ S, V.valuation (φ s) ≤ M) {w : multiplicative_submultiplicative F ρ} (hw : w ∈ Submodule.span V S) : V.valuation (φ w) ≤ M := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (V.valuation.map_add _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    have e : c • x = (c : F) • x := rfl
    rw [e, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one c)).trans hx

theorem submodule_membership_on_span (V : ValuationSubring F) (κ : Fin ρ → Ω) {S : Set (multiplicative_submultiplicative F ρ)} {T : Submodule V (F × F)}
    (h : ∀ s ∈ S, valuation_subring_ring_hom_quadratic_adjoin_valuation κ s ∈ T) {w : multiplicative_submultiplicative F ρ} (hw : w ∈ Submodule.span V S) : valuation_subring_ring_hom_quadratic_adjoin_valuation κ w ∈ T := by
  rw [← linear_map_from_kappa_apply]
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact T.add_mem hx hy
  | smul c x _ hx =>
    have e : c • x = (c : F) • x := rfl
    rw [e, map_smul]
    exact T.smul_mem c hx

def linear_map_subtract_scalar (c : F) (j : Fin ρ) : multiplicative_submultiplicative F ρ →ₗ[F] F where
  toFun g := g.1 j - g.2 * c
  map_add' g g' := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  map_smul' a g := by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [Field Ω] [Field F] [Algebra Ω F] in
theorem mem_set_iff_exists_finset {d : Finset (ExtData Ω F ρ)} {s : multiplicative_submultiplicative F ρ} (h : s ∈ (g_image_finset d : Set (multiplicative_submultiplicative F ρ))) : ∃ i ∈ d, i.g = s := by
  simpa [g_image_finset] using h

omit [Field Ω] [Field F] [Algebra Ω F] in
theorem set_monotone_finset_subset {d d' : Finset (ExtData Ω F ρ)} (hs : d ⊆ d') : (g_image_finset d : Set (multiplicative_submultiplicative F ρ)) ⊆ g_image_finset d' :=
  Finset.coe_subset.2 (Finset.image_subset_image hs)

omit [Field Ω] [Field F] [Algebra Ω F] in
theorem set_monotone_finset_subset_alt {d d' : Finset (ExtData Ω F ρ)} (hs : d ⊆ d') : (e_image_finset d : Set (Fin ρ → Ω)) ⊆ e_image_finset d' :=
  Finset.coe_subset.2 (Finset.image_subset_image hs)

variable {b : Valuation Ω ℝ≥0} {d d' : Finset (ExtData Ω F ρ)} (hs : d ⊆ d') (hd : ∀ i ∈ d', i ∈ d ∨ val_subring_condition b d i)
include hs hd

theorem eq_under_condition_valuation_bound_span_transfer_2 {V : ValuationSubring F} (hH : adjoin_simple_condition b V) : value_group_s d' V = value_group_s d V := by
  unfold value_group_s
  exact le_antisymm (Finset.sup_le fun i hi => (hd i hi).elim
    (fun h => Finset.le_sup (f := fun i : ExtData Ω F ρ => V.valuation i.s) h) fun h => (h.1 V hH).2)
    (Finset.sup_mono hs)

theorem valuation_max_formula_valuation_span_subring {V : ValuationSubring F} (hH : adjoin_simple_condition b V) : sign_of_bool d' V = sign_of_bool d V := by
  unfold sign_of_bool
  refine le_antisymm (Finset.sup_le fun i hi => (hd i hi).elim
    (fun h => Finset.le_sup (f := fun i : ExtData Ω F ρ => V.valuation i.g.2) h) fun h => ?_) (Finset.sup_mono hs)
  have := valuation_bound_on_span_valuation_bound_span_transfer V (LinearMap.snd F (Fin ρ → F) F) (M := d.sup fun i => V.valuation i.g.2)
    (S := g_image_finset d) (fun s hs' => by
      obtain ⟨i', hi', rfl⟩ := mem_set_iff_exists_finset hs'
      exact Finset.le_sup (f := fun i : ExtData Ω F ρ => V.valuation i.g.2) hi') (h.1 V hH).1
  simpa using this

theorem span_eq_under_condition {V : ValuationSubring F} (hH : adjoin_simple_condition b V) :
    Submodule.span V (g_image_finset d' : Set (multiplicative_submultiplicative F ρ)) = Submodule.span V (g_image_finset d : Set (multiplicative_submultiplicative F ρ)) := by
  refine le_antisymm (Submodule.span_le.2 fun s hs' => ?_) (Submodule.span_mono (set_monotone_finset_subset hs))
  obtain ⟨i, hi, rfl⟩ := mem_set_iff_exists_finset hs'
  rcases hd i hi with h | h
  · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h))
  · exact (h.1 V hH).1

theorem span_eq_for_d_prime : Submodule.span b.integer (e_image_finset d' : Set (Fin ρ → Ω)) = Submodule.span b.integer (e_image_finset d) := by
  refine le_antisymm (Submodule.span_le.2 fun e he => ?_) (Submodule.span_mono (set_monotone_finset_subset_alt hs))
  obtain ⟨i, hi, rfl⟩ : ∃ i ∈ d', i.e = e := by simpa [e_image_finset] using he
  rcases hd i hi with h | h
  · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h))
  · exact h.2.1

omit hs hd [Field F] [Algebra Ω F] in
theorem scalar_mult_membership_bound {U : Submodule b.integer (Fin ρ → Ω)} {v : Fin ρ → Ω} (h : ∀ i ∈ d, i.c • v ∈ U) {c : Ω}
    (hc : b c ≤ d.sup fun i => b i.c) : c • v ∈ U := by
  rcases d.eq_empty_or_nonempty with rfl | kernel_nonzero
  · have : c = 0 := by simpa using hc
    simp [this]
  obtain ⟨i, hi, e⟩ := d.exists_mem_eq_sup kernel_nonzero fun i => b i.c
  rw [e] at hc
  by_cases h0 : i.c = 0
  · have : c = 0 := by simpa [h0] using hc
    simp [this]
  have hmem : c / i.c ∈ b.integer := by
    rw [Valuation.mem_integer_iff, map_div₀]
    exact div_le_one_of_le₀ hc (by simp)
  have key := U.smul_mem (⟨c / i.c, hmem⟩ : b.integer) (h i hi)
  have e2 : (⟨c / i.c, hmem⟩ : b.integer) • (i.c • v) = c • v := by
    change (c / i.c) • (i.c • v) = c • v
    rw [smul_smul, div_mul_cancel₀ _ h0]
  rwa [e2] at key

theorem eq_for_d_prime : bounded_degree_set b d' = bounded_degree_set b d := by
  ext v
  simp only [bounded_degree_set, Set.mem_ofPred_eq, span_eq_for_d_prime hs hd]
  refine ⟨fun h i hi => h i (hs hi), fun h i hi => ?_⟩
  rcases hd i hi with hi' | hD
  · exact h i hi'
  · exact scalar_mult_membership_bound h hD.2.2

variable (E : Ext Ω F ρ r) (n : ℕ)

theorem transfer_to_d_prime_valuation_bound_span_transfer_2 (h : ext_is_good E n d) : ext_is_good E n d' := by
  refine ⟨⟨?_, ?_⟩, fun V hV => ?_⟩
  · obtain ⟨i, hi, hc⟩ := h.base.1
    exact ⟨i, hs hi, hc⟩
  · exact top_unique (h.base.2 ▸ Submodule.span_mono (set_monotone_finset_subset_alt hs))
  · have hH : adjoin_simple_condition b V := fun a _ => hV a
    obtain ⟨h1, h2, h3⟩ := h.sec V hV
    rw [eq_under_condition_valuation_bound_span_transfer_2 hs hd hH, valuation_max_formula_valuation_span_subring hs hd hH]
    refine ⟨h1, h2, fun i hi j => ?_⟩
    rcases hd i hi with hi' | hD
    · exact h3 i hi' j
    · have := valuation_bound_on_span_valuation_bound_span_transfer V (linear_map_subtract_scalar (E.place_product_bound V j) j) (S := g_image_finset d) (fun s hs' => by
        obtain ⟨i', hi', rfl⟩ := mem_set_iff_exists_finset hs'
        exact h3 i' hi' j) (hD.1 V hH).1
      exact this

theorem filtration_monotone_flat_witt_coefficient_bounds (t : Ω) {V : ValuationSubring F} (hH : adjoin_simple_condition b V) (h : approximation_conditions_one_point_action_gl_transform t E b d V) : approximation_conditions_one_point_action_gl_transform t E b d' V := by
  obtain ⟨u, x, σ, hu, hx, hσ, frame_derivative_formula, hxV, ⟨p, hp, ⟨c, p₀, hp₀, hpc⟩, w, hw⟩, he⟩ := h
  refine ⟨u, x, σ, hu, hx, hσ, by rw [eq_under_condition_valuation_bound_span_transfer_2 hs hd hH]; exact frame_derivative_formula, hxV,
    ⟨p, by rw [eq_for_d_prime hs hd]; exact hp, ⟨c, p₀, set_monotone_finset_subset_alt hs hp₀, hpc⟩, w, ?_⟩, he⟩
  rw [span_eq_under_condition hs hd hH, eq_for_d_prime hs hd]
  exact hw

theorem transfer_to_d_prime_valuation_bound_span_transfer_4 {V : ValuationSubring F} (hH : adjoin_simple_condition b V) (h : ext_kappa_in_span E d V) : ext_kappa_in_span E d' V := by
  intro i hi
  have hsub : Submodule.span V {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • ratio_pair E.a E.X.D i''.φ} ≤
      Submodule.span V {ω | ∃ i' ∈ d', ∃ i'' ∈ d', ω = i'.s • ratio_pair E.a E.X.D i''.φ} :=
    Submodule.span_mono fun ω hω => by
      obtain ⟨i', hi', i'', hi'', e⟩ := hω
      exact ⟨i', hs hi', i'', hs hi'', e⟩
  rcases hd i hi with hi' | hD
  · exact hsub (h i hi')
  · refine hsub (submodule_membership_on_span V E.κ (S := g_image_finset d) (fun s hs' => ?_) (hD.1 V hH).1)
    obtain ⟨i', hi', rfl⟩ := mem_set_iff_exists_finset hs'
    exact h i' hi'

theorem transfer_to_d_prime_valuation_bound_span_transfer_5 (t : Ω) (h : quotient_etale_pderiv_vanishing L t E n b d) : quotient_etale_pderiv_vanishing L t E n b d' where
  adm := transfer_to_d_prime_valuation_bound_span_transfer_2 hs hd E n h.adm
  submodule_family_from_aux V hV := filtration_monotone_flat_witt_coefficient_bounds hs hd E t hV (h.submodule_family_from_aux V hV)
  log V hV := transfer_to_d_prime_valuation_bound_span_transfer_4 hs hd E hV (h.log V hV)
  monic_degree_bound := by rw [eq_for_d_prime hs hd]; exact h.monic_degree_bound

theorem transfer_to_d_prime_valuation_bound_span_transfer_6 {z y : ℝ} (h : ext_is_approximable E b d z y) : ext_is_approximable E b d' z y := by
  unfold ext_is_approximable at h ⊢
  rw [eq_for_d_prime hs hd]
  exact h

omit hs hd in
theorem valuation_subring_characterization_valuation_bound_span_transfer [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : conjecture_bundle_reduced_basis_valuation) (y : valuation_subring_data_reduced_basis_valuation Ω F) {V : ValuationSubring F}
    (hV : ∀ f, f ∈ V ↔ y.upper_tail_sup 0 f ∧ b (y.val f) ≤ 1) : adjoin_simple_condition b V := by
  intro a ha
  rw [hV, y.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]
  exact ⟨y.zero_algebraMap hC.trivial_on_base a, ha⟩

theorem transfer_to_d_prime_valuation_bound_span_transfer_7 [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : conjecture_bundle_reduced_basis_valuation) (t : Ω) {μ : valuation_subring_data_reduced_basis_valuation Ω F → ℝ} (h : ext_is_bounded_by_mu t E b d μ) :
    ext_is_bounded_by_mu t E b d' μ := fun y V hV => by
  have hH := valuation_subring_characterization_valuation_bound_span_transfer hC y hV
  rw [eq_under_condition_valuation_bound_span_transfer_2 hs hd hH, valuation_max_formula_valuation_span_subring hs hd hH]
  exact h y V hV

theorem indicator_tsum_mono [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : conjecture_bundle_reduced_basis_valuation) (t : Ω) {μ : valuation_subring_data_reduced_basis_valuation Ω F → ℝ} {𝒱 : Finset (ValuationSubring F)}
    {z : ℝ} (h : bounded_depth_valuation_condition t E n b d μ 𝒱 z) : bounded_depth_valuation_condition t E n b d' μ 𝒱 z where
  t_maps_to_aeval := h.t_maps_to_aeval
  depth := transfer_to_d_prime_valuation_bound_span_transfer_7 hs hd E hC t h.depth
  top q hq h0 hV := h.top q hq h0 fun V hV' => (hV V hV').trans (valuation_max_formula_valuation_span_subring hs hd (h.t_maps_to_aeval V hV'))
  twist q hq h0 hV := h.twist q hq h0 fun V hV' => (hV V hV').trans (eq_under_condition_valuation_bound_span_transfer_2 hs hd (h.t_maps_to_aeval V hV'))
  can := h.can

end subadditive_monotone_function_weight_system_pairing_2

theorem implication_to_holds_extended_scheme_cofinal_bounds : extended_scheme_implies_derivation_subset_monotone := by
  intro k L Ω F _ _ _ _ _ _ t ht hg ρ r E η ξ hE b n d d' y hG hs hd
  obtain ⟨hF, z, μ, 𝒱, hP, hC⟩ := hG
  exact ⟨subadditive_monotone_function_weight_system_pairing_2.transfer_to_d_prime_valuation_bound_span_transfer_5 hs hd E n t hF, z, μ, 𝒱, subadditive_monotone_function_weight_system_pairing_2.transfer_to_d_prime_valuation_bound_span_transfer_6 hs hd E hP,
    subadditive_monotone_function_weight_system_pairing_2.indicator_tsum_mono hs hd E n k.def_X t hC⟩

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
