import Proofs.valuation_scheme_derivations
import Proofs.valuation_cross_product
import Proofs.valuation_denominator_scaling

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

theorem approximation_conditions_one_point_action_gl_transform.sub_2 {Ω F W : Type} [Field Ω] [Field F] [Algebra Ω F] [AddCommGroup W] [Module F W] {ρ r N : ℕ} {t : Ω}
    {E : Ext Ω F ρ r} {b : Valuation Ω ℝ≥0} {d d' : Finset (ExtData Ω F ρ)} {V : ValuationSubring F}
    (hF : approximation_conditions_one_point_action_gl_transform t E N b d d' V) (T : multiplicative_submultiplicative F ρ →ₗ[F] W) {U : Submodule V W}
    (h : ∀ s, V.valuation s ≤ value_group_s d V → ∀ e : Fin ρ → Ω, s • T (up F e) ∈ U) {i : ExtData Ω F ρ} (hi : i ∈ d') :
    T i.g ∈ U := by
  obtain ⟨u, x, z, m, p, l, -, -, hu, -, -, -, hl⟩ := hF
  obtain ⟨y, hy, y', hy', e⟩ := Submodule.mem_sup.1 (hl.sub _ (Finset.mem_image_of_mem ExtData.g hi))
  rw [← e, map_add]
  refine U.add_mem (linear_map_smul_span_membership T ?_ hy) (linear_map_smul_span_membership T ?_ hy')
  · rintro _ rfl
    exact h u hu.le p
  · rintro _ ⟨e, -, rfl⟩
    rw [mul_comm, mul_smul]
    exact valuation_ring_smul_mem hl.frobenius_twist_def (h u hu.le e)

open extended_scheme_cofinal_bounds.bounded_height_number_field_structure in
theorem prop_implication_chain : implies_fg_condition := by
  intro o L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ b₀ b₁ n N d d' e e' hd he
  have hG := fun i (hi : i ∈ e') => o.valuation_extension_property_via_adjoin.lift_to_QD Ω F (multiplicative_submultiplicative F ρ) (g_image_finset d') i.g fun V hV =>
    (he.submodule_family_from_aux V fun a _ => hV a).sub_2 LinearMap.id (fun s hs => hd.fill.2.le hd.adm hV
      (hs.trans_eq (cube_injective_value_group V ((he.adm.sec V hV).1.trans (hd.adm.sec V hV).1.symm)))) hi
  choose! A hA using hG
  refine ⟨e'.biUnion A, fun b c c' hc h_sum_bound_19 hA' i hi V hV => ?_⟩
  have hbc : 0 < b.1 c := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)
  have h := hA i hi V _ (hV (c' / c) (by rwa [map_div₀, div_le_one₀ hbc])) fun a ha => by
    rw [← map_mul]
    refine hV _ ?_
    rw [div_mul_eq_mul_div, map_div₀, div_le_one₀ hbc]
    exact hA' a (Finset.mem_biUnion.2 ⟨i, hi, ha⟩)
  rw [algebraMap_smul] at h
  have h2 := scalar_mul_preserves_membership_valuation_denominator_scaling c h
  rwa [smul_smul, mul_div_cancel₀ _ hc] at h2

open extended_scheme_cofinal_bounds.cone_type in
theorem extended_scheme_valuation_compatibility : extended_scheme_hyperelliptic_implication_prop := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b₀ n N d d' hN hF
  have extended_model : integral_valuation_structure L t := o.k.local_existence_main hB
  have hd : d.Nonempty := hF.adm.base.1.imp fun _ h => h.1
  have submodule_family_from_aux := fun V (hV : ∀ a, algebraMap Ω F a ∈ V) => hF.submodule_family_from_aux V fun a _ => hV a
  have hA := generic_filter_finite_conj extended_model d fun i hi => generic_filter_finite_conj extended_model Finset.univ fun j _ =>
    forall_valuation_subring_membership extended_model o.valuation_extension_property_via_adjoin.lift_to_QD _ _ fun V hV => hF.fill.1 V hV i hi (Pi.single j 1)
  have hM := generic_filter_finite_conj extended_model d fun i hi => generic_filter_finite_conj extended_model d fun i' hi' => generic_filter_finite_conj extended_model Finset.univ fun j _ =>
    forall_valuation_subring_membership extended_model o.valuation_extension_property_via_adjoin.lift_to_QD (cross_product_finset d) (i'.g.2 * i.g.1 j - i.g.2 * i'.g.1 j) fun V hV => by
      rw [mem_valuation_ideal_iff, sup_valuation_cross_product V hd, show i'.g.2 * i.g.1 j - i.g.2 * i'.g.1 j =
        i'.g.2 * (i.g.1 j - i.g.2 * E.place_product_bound V j) - i.g.2 * (i'.g.1 j - i'.g.2 * E.place_product_bound V j) by ring]
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_mul] <;>
        exact mul_le_mul' (Finset.le_sup (f := fun i : ExtData Ω F ρ => V.valuation i.g.2) ‹_›)
          ((hF.adm.sec V hV).2.2 _ ‹_› j)
  have hL := generic_filter_finite_conj extended_model d fun i hi => forall_valuation_subring_membership extended_model o.valuation_extension_property_via_adjoin.lift_to_QD (pairwise_smul_image E d) (valuation_subring_ring_hom_quadratic_adjoin_valuation E.κ i.g) fun V hV => by
    obtain ⟨u, x, z, m, p, l, hu0, -, hu, -, -, -, hl⟩ := submodule_family_from_aux V hV
    obtain ⟨i₀, hi₀, e⟩ := beta_ratio_existence hF.adm V
    have h0 : i₀.s ≠ 0 := fun h => hu0 (by simpa [e, h] using hu)
    refine scaled_span_le_of_membership ?_ (hl.log _ (Finset.mem_image_of_mem ExtData.g hi))
    rintro _ ⟨i', hi', rfl⟩
    refine scaled_span_membership_integral_section_main h0 ?_ (Submodule.subset_span (by rw [pairwise_smul_image_set_eq]; exact ⟨i₀, hi₀, i', hi', rfl⟩))
    rw [mul_div_right_comm]
    exact V.mul_mem _ _ ((valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V h0).1 (hu.trans e).le) hl.frobenius_twist_def
  have hS := generic_filter_finite_conj extended_model d' fun i hi => generic_filter_finite_conj extended_model Finset.univ fun j _ =>
    forall_valuation_subring_membership extended_model o.valuation_extension_property_via_adjoin.lift_to_QD (d.image ExtData.s) (i.g.1 j) fun V hV =>
      (submodule_family_from_aux V hV).sub_2 (LinearMap.proj j ∘ₗ LinearMap.fst F _ _) (fun s hs e => by
        rw [smul_eq_mul, mul_comm]
        exact valuation_ring_smul_mem (hV (e j)) ((mem_valuation_ideal_iff V _ _).2 (by rwa [Finset.sup_image]))) hi
  have h0 : ∀ i ∈ d', i.g.2 = 0 := fun i hi =>
    (submodule_family_from_aux ⊤ fun _ => trivial).sub_2 (LinearMap.snd F _ _) (U := ⊥) (fun s _ e => by simp [up]) hi
  refine nonempty_prop_monotone (extended_model.both _ _ (o.integer_span_val L Ω F t hB hg ρ r E η ξ hE n d hF.adm)
    (extended_model.both _ _ hA (extended_model.both _ _ hM (extended_model.both _ _ hL hS)))) ?_
  rintro b ⟨⟨hball, -, hκ, -, hs⟩, ha, hm, hl, frame_derivative_formula⟩
  have lE : ∃ c : L, ∀ v ∈ bounded_degree_set b.1 d, b.1 (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1 :=
    ⟨0, fun v frame_derivative_formula => by simpa using hκ v frame_derivative_formula⟩
  refine ⟨⟨hF.adm, hF.fill, fun V hV => ?_, lE⟩, hF.adm, fun V hV => sufficient_condition_up_map_and_cross_product_valuation hV hd hball (hs V hV).1 (hs V hV).2.1
    (hs V hV).2.2 (fun i hi j => ha i hi j (by simp) V hV) fun i hi i' hi' j => hm i hi i' hi' j (by simp) V hV,
    fun V hV i hi => pairwise_smul_image_set_eq E d ▸ hl i hi V hV, lE⟩
  obtain ⟨transcendence_basis_implies_intermediate_field_generation, hsg, hc⟩ := hs V hV
  obtain ⟨m, h_half_dim, hvu⟩ := beta_ratio_existence hF.adm V
  obtain ⟨m', h_tau_last, injective_power_product⟩ : ∃ i ∈ d, sign_of_bool d V = V.valuation i.g.2 := Finset.exists_mem_eq_sup d hd _
  have hu : m.s ≠ 0 := fun h => transcendence_basis_implies_intermediate_field_generation (by simp [hvu, h])
  have hσ : m'.g.2 ≠ 0 := fun h => hsg (by simp [injective_power_product, h])
  have one : ∀ v : Fin ρ → F, (∀ j, v j / m.s ∈ V) → ((v, 0) : multiplicative_submultiplicative F ρ) ∈ span_scaled_image V (m.s * 1) (up F '' bounded_degree_set b.1 d) :=
    valuation_log_pair_in_set (Ω := Ω) hu fun j => by
      rw [mul_one, hball]
      exact smul_mem_scaled_span _ (Set.mem_image_of_mem _ fun i => by by_cases h : i = j <;> simp [h])
  refine ⟨m.s, 1, 0, 1, 0, m'.g.2⁻¹ • m'.g, hu, one_ne_zero, hvu.symm, by rw [one_mul, ← hvu, hc], by simp [hball],
    ⟨0, m.e, Finset.mem_image_of_mem _ h_half_dim, by simp⟩, V.one_mem, by simp [hN.ne'], by simp, by simp [hσ],
    fun g hg => ?_, fun g hg => ?_, by simp [scale_zero_id, ← linear_map_from_kappa_apply], fun g hg => ?_, by simp [scale_zero_id]⟩ <;>
    obtain ⟨i, hi, rfl⟩ := subadditive_monotone_function_weight_system_pairing_2.mem_set_iff_exists_finset hg
  · refine scaled_span_monotone_set (Set.subset_insert _ _) ?_
    convert one (fun j => (m'.g.2 * i.g.1 j - i.g.2 * m'.g.1 j) / m'.g.2) fun j => ?_ using 1
    · ext <;> simp [hσ]
      field_simp
    · have := (mem_valuation_ideal_iff V _ _).1 (hm i hi m' h_tau_last j (by simp) V hV)
      rw [sup_valuation_cross_product V hd, hvu, injective_power_product, ← map_mul] at this
      rw [div_div]
      exact (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V (mul_ne_zero hσ hu)).1 this
  · refine Submodule.span_le.2 ?_ (hl i hi V hV)
    rw [pairwise_smul_image_set_eq, mul_one]
    rintro _ ⟨i', hi', i'', hi'', rfl⟩
    exact scaled_span_contains_rescaled hu ((valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V hu).1 (hvu ▸ Finset.le_sup (f := fun i => V.valuation i.s) hi')) ⟨i'', hi'', rfl⟩
  · refine Submodule.mem_sup_right ?_
    convert one i.g.1 fun j => (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V hu).1 ?_ using 1
    · exact Prod.ext rfl (h0 i hi)
    · have := (mem_valuation_ideal_iff V _ _).1 (frame_derivative_formula i hi j (by simp) V hV)
      rwa [Finset.sup_image, show d.sup (V.valuation ∘ ExtData.s) = _ from hvu] at this

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.field_setup
