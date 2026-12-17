import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation
open scoped NNReal Classical

namespace bounded_height_number_field_structure

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}

theorem valuation_denominator_existence (b : Valuation Ω ℝ≥0) (T : Finset Ω) : ∃ l : Ω, l ≠ 0 ∧ ∀ a ∈ T, b (l * a) ≤ 1 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a T _ ih =>
    obtain ⟨l, hl, h⟩ := ih
    by_cases ha : b (l * a) ≤ 1
    · refine ⟨l, hl, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ha
      · exact h x hx
    · have kernel_nonzero : l * a ≠ 0 := fun e => ha (by simp [e])
      have hgt : 1 < b (l * a) := lt_of_not_ge ha
      refine ⟨l * (l * a)⁻¹, mul_ne_zero hl (inv_ne_zero kernel_nonzero), fun x hx => ?_⟩
      rw [show l * (l * a)⁻¹ * x = (l * x) / (l * a) by ring, map_div₀, div_le_one₀ (zero_lt_one.trans hgt)]
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact le_rfl
      · exact (h x hx).trans hgt.le

theorem integer_combination_in_span (b : Valuation Ω ℝ≥0) {ι W : Type} [AddCommGroup W] [Module Ω W] (s : Finset ι)
    (S : Set W) (f : ι → Ω) (v : ι → W) (hf : ∀ e ∈ s, b (f e) ≤ 1) (hs : ∀ e ∈ s, v e ∈ S) :
    ∑ e ∈ s, f e • v e ∈ Submodule.span b.integer S :=
  Submodule.sum_mem _ fun e he =>
    Submodule.smul_mem _ (⟨f e, (Valuation.mem_integer_iff _ _).2 (hf e he)⟩ : b.integer)
      (Submodule.subset_span (hs e he))

theorem cube_injective_value_group (V : ValuationSubring F) {x y : V.ValueGroup} (h : x ^ 3 = y ^ 3) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (pow_lt_pow_left₀ hxy zero_le (by norm_num)).ne
  · exact hxy
  · exact absurd h (pow_lt_pow_left₀ hxy zero_le (by norm_num)).ne'

theorem single_element_scaling_existence {E : Ext Ω F ρ r} {n : ℕ} (b : Valuation Ω ℝ≥0) {d : Finset (ExtData Ω F ρ)}
    (hd : ext_is_good E n d) (j : Fin ρ) : ∃ l : Ω, l ≠ 0 ∧ l • (Pi.single j 1 : Fin ρ → Ω) ∈ bounded_degree_set b d := by
  have hmem : (Pi.single j 1 : Fin ρ → Ω) ∈ Submodule.span Ω (e_image_finset d : Set (Fin ρ → Ω)) := by
    rw [hd.base.2]; exact Submodule.mem_top
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hmem
  obtain ⟨l, hl, hT⟩ := valuation_denominator_existence b (d.biUnion fun i => (e_image_finset d).image fun e => i.c * f e)
  refine ⟨l, hl, fun i hi => ?_⟩
  have : i.c • l • (Pi.single j 1 : Fin ρ → Ω) = ∑ e ∈ e_image_finset d, (l * (i.c * f e)) • e := by
    rw [← hf, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [smul_smul, smul_smul]; ring_nf
  rw [this]
  exact integer_combination_in_span b _ _ _ (fun e => e) (fun e he => hT _ (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image_of_mem _ he⟩))
    fun e he => he

theorem element_in_valuation_subring_image {E : Ext Ω F ρ r} {n : ℕ} {b₀ : Valuation Ω ℝ≥0} {d d' : Finset (ExtData Ω F ρ)}
    (hd : quotient_etale_pderiv_vanishing L t E n b₀ d) (hd' : ext_is_good E n d') {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V)
    {i : ExtData Ω F ρ} (hi : i ∈ d') : i.g ∈ energy_vector (g_image_finset d) V := by
  have hs := hd.adm.sec V hV
  have hs' := hd'.sec V hV
  have transcendence_basis_implies_intermediate_field_generation : value_group_s d' V = value_group_s d V := cube_injective_value_group V (hs'.1.trans hs.1.symm)
  have hsg : sign_of_bool d' V = sign_of_bool d V := cube_injective_value_group V (hs'.2.1.trans hs.2.1.symm)
  obtain ⟨u, x, σ, hu, -, -, hvu, -, ⟨p, -, -, w, h_deformation⟩, -⟩ := hd.submodule_family_from_aux V fun a _ => hV a
  have hbasis : ∀ j, ((Pi.single j u : Fin ρ → F), (0 : F)) ∈ energy_vector (g_image_finset d) V := by
    intro j
    obtain ⟨l, hl, hball⟩ := single_element_scaling_existence b₀ hd.adm j
    have h1 : u • up F (l • (Pi.single j 1 : Fin ρ → Ω)) ∈ energy_vector (g_image_finset d) V := by
      unfold energy_vector
      rw [h_deformation]
      exact Submodule.subset_span (Set.mem_union_left _ ⟨_, hball, rfl⟩)
    have h2 := valuation_ring_smul_mem (hV l⁻¹) h1
    convert h2 using 1
    ext k
    · simp only [up, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = j
      · subst hk
        have hl' : algebraMap Ω F l ≠ 0 := (map_ne_zero _).2 hl
        simp only [Pi.single_eq_same, mul_one]
        rw [map_inv₀, mul_comm u, ← mul_assoc, inv_mul_cancel₀ hl', one_mul]
      · simp [hk]
    · simp [up]
  obtain ⟨i₁, hi₁, he₁⟩ := Finset.exists_mem_eq_sup d
    (let ⟨i', hi', _⟩ := hd.adm.base.1; ⟨i', hi'⟩) fun i => V.valuation i.g.2
  have hle : V.valuation i.g.2 ≤ V.valuation i₁.g.2 := by
    rw [← he₁]
    have h : V.valuation i.g.2 ≤ sign_of_bool d' V := Finset.le_sup (f := fun i : ExtData Ω F ρ => V.valuation i.g.2) hi
    exact h.trans_eq hsg
  set q := i.g.2 / i₁.g.2 with h_def_q
  have hq : q ∈ V := by
    by_cases h0 : i₁.g.2 = 0
    · simp [h_def_q, h0]
    · exact (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V h0).1 hle
  have norm_inv_two_rat_le_one : q * i₁.g.2 = i.g.2 := by
    by_cases h0 : i₁.g.2 = 0
    · have : i.g.2 = 0 := by simpa [h0] using hle
      simp [h_def_q, h0, this]
    · exact div_mul_cancel₀ _ h0
  have hδ : ∀ k, (i.g.1 k - q * i₁.g.1 k) / u ∈ V := by
    intro k
    rw [← valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V hu, hvu]
    have e : i.g.1 k - q * i₁.g.1 k =
        (i.g.1 k - i.g.2 * E.place_product_bound V k) - q * (i₁.g.1 k - i₁.g.2 * E.place_product_bound V k) := by
      rw [← norm_inv_two_rat_le_one]; ring
    rw [e]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · exact transcendence_basis_implies_intermediate_field_generation ▸ hs'.2.2 i hi k
    · rw [map_mul]
      exact mul_le_of_le_one_left' (V.valuation_le_one ⟨q, hq⟩) |>.trans (hs.2.2 i₁ hi₁ k)
  have heq : i.g = q • i₁.g + ∑ k, ((i.g.1 k - q * i₁.g.1 k) / u) • ((Pi.single k u : Fin ρ → F), (0 : F)) := by
    ext m
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
        smul_eq_mul, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [div_mul_cancel₀ _ hu]; ring
    · rw [Prod.snd_add, Prod.snd_sum]
      simp [norm_inv_two_rat_le_one]
  rw [heq]
  refine add_mem (valuation_ring_smul_mem hq (Submodule.subset_span ?_)) (Submodule.sum_mem _ fun k _ => valuation_ring_smul_mem (hδ k) (hbasis k))
  exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi₁)

theorem valuation_bounded_by_sup {E : Ext Ω F ρ r} {n : ℕ} {d d' : Finset (ExtData Ω F ρ)} (hd : ext_is_good E n d) (hd' : ext_is_good E n d')
    {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {i : ExtData Ω F ρ} (hi : i ∈ d') :
    V.valuation i.s ≤ (d.image ExtData.s).sup V.valuation := by
  have transcendence_basis_implies_intermediate_field_generation : value_group_s d' V = value_group_s d V := cube_injective_value_group V ((hd'.sec V hV).1.trans (hd.sec V hV).1.symm)
  rw [Finset.sup_image]
  have h : V.valuation i.s ≤ value_group_s d' V := Finset.le_sup (f := fun i : ExtData Ω F ρ => V.valuation i.s) hi
  exact h.trans_eq transcendence_basis_implies_intermediate_field_generation

theorem scalar_mul_preserves_membership_valuation_denominator_scaling {d : Finset (ExtData Ω F ρ)} {V : ValuationSubring F} (c : Ω) {y : multiplicative_submultiplicative F ρ}
    (h : y ∈ energy_vector (g_image_finset d) V) : c • y ∈ energy_vector (g_image_finset (d.image (ExtData.smul_2 c))) V := by
  unfold energy_vector at h ⊢
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i.smul_2 c, Finset.mem_image_of_mem _ hi, rfl⟩))
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have e : c • (a • x) = a • (c • x) := by
      change c • ((a : F) • x) = (a : F) • (c • x)
      rw [← algebraMap_smul F c, ← algebraMap_smul F c, smul_smul, smul_smul, mul_comm]
    rw [e]
    exact Submodule.smul_mem _ a hx

end bounded_height_number_field_structure

open bounded_height_number_field_structure in
theorem prop_implication_chain : implies_fg_condition := by
  intro _ valuation_extension_property_via_adjoin _ L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ b₀ n d d' hd hd'
  have hG : ∀ i ∈ d', ∃ A : Finset Ω, ∀ (V : ValuationSubring F) (c : F), c ∈ V →
      (∀ a ∈ A, c * algebraMap Ω F a ∈ V) → c • i.g ∈ energy_vector (g_image_finset d) V := fun i hi =>
    valuation_extension_property_via_adjoin.lift_to_QD Ω F (multiplicative_submultiplicative F ρ) (g_image_finset d) i.g fun V hV => element_in_valuation_subring_image hd hd' hV hi
  have hS : ∀ i ∈ d', ∃ A : Finset Ω, ∀ (V : ValuationSubring F) (c : F), c ∈ V →
      (∀ a ∈ A, c * algebraMap Ω F a ∈ V) → c • i.s ∈ energy_vector (d.image ExtData.s) V := fun i hi =>
    valuation_extension_property_via_adjoin.lift_to_QD Ω F F (d.image ExtData.s) i.s fun V hV => (mem_valuation_ideal_iff V _ _).2 (valuation_bounded_by_sup hd.adm hd' hV hi)
  have hE : ∀ i ∈ d', ∃ f : (Fin ρ → Ω) → Ω, ∑ e ∈ e_image_finset d, f e • e = i.e := fun i _ => by
    have hm : i.e ∈ Submodule.span Ω (e_image_finset d : Set (Fin ρ → Ω)) := by
      rw [hd.adm.base.2]; exact Submodule.mem_top
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hm
    exact ⟨f, hf⟩
  choose! matrix_quadratic_form_bounds g_norm_bound using hG
  choose! good_uniformization_hypotheses analytic_bound using hS
  choose! lift_to_zmod_p_pow hfE using hE
  obtain ⟨i₀, hi₀, hc₀⟩ := hd.adm.base.1
  refine ⟨d'.biUnion fun i => matrix_quadratic_form_bounds i ∪ good_uniformization_hypotheses i ∪ (e_image_finset d).image (lift_to_zmod_p_pow i) ∪ {i.c / i₀.c}, ?_⟩
  intro b c c' hc h_sum_bound_19 hA i hi
  have hA' : ∀ a, a ∈ matrix_quadratic_form_bounds i ∪ good_uniformization_hypotheses i ∪ (e_image_finset d).image (lift_to_zmod_p_pow i) ∪ {i.c / i₀.c} → b.1 (c' * a) ≤ b.1 c :=
    fun a ha => hA a (Finset.mem_biUnion.2 ⟨i, hi, ha⟩)
  have hbc : 0 < b.1 c := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)
  have h_j_bound_5 : ∀ a, b.1 (c' * a) ≤ b.1 c → b.1 (c' / c * a) ≤ 1 := fun a h => by
    rw [show c' / c * a = c' * a / c by ring, map_div₀, div_le_one₀ hbc]; exact h
  have hb : b.1 (c' / c) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hbc]; exact h_sum_bound_19
  have hcc : c * (c' / c) = c' := by field_simp
  refine ⟨fun V hV => ⟨?_, ?_⟩, ?_, ?_⟩
  · have hmul : ∀ a ∈ matrix_quadratic_form_bounds i, algebraMap Ω F (c' / c) * algebraMap Ω F a ∈ V := fun a ha => by
      rw [← map_mul]; exact hV _ (h_j_bound_5 a (hA' a (by simp [ha])))
    have h := g_norm_bound i hi V _ (hV _ hb) hmul
    rw [algebraMap_smul] at h
    have h2 := scalar_mul_preserves_membership_valuation_denominator_scaling c h
    rwa [smul_smul, hcc] at h2
  · have hmul : ∀ a ∈ good_uniformization_hypotheses i, algebraMap Ω F (c' / c) * algebraMap Ω F a ∈ V := fun a ha => by
      rw [← map_mul]; exact hV _ (h_j_bound_5 a (hA' a (by simp [ha])))
    have h := (mem_valuation_ideal_iff V _ _).1 (analytic_bound i hi V _ (hV _ hb) hmul)
    rw [Finset.sup_image] at h
    obtain ⟨i₂, hi₂, e₂⟩ := Finset.exists_mem_eq_sup d ⟨i₀, hi₀⟩ (V.valuation ∘ ExtData.s)
    rw [e₂] at h
    calc V.valuation (i.smul_2 c').s
        = V.valuation (algebraMap Ω F c) * V.valuation (algebraMap Ω F (c' / c) • i.s) := by
          rw [← map_mul, smul_eq_mul, ← mul_assoc, ← map_mul, hcc]; simp only [ExtData.smul_2, Algebra.smul_def]
      _ ≤ V.valuation (algebraMap Ω F c) * V.valuation i₂.s := by gcongr; exact h
      _ = V.valuation (i₂.smul_2 c).s := by rw [← map_mul]; simp only [ExtData.smul_2, Algebra.smul_def]
      _ ≤ value_group_s (d.image (ExtData.smul_2 c)) V :=
          Finset.le_sup (f := fun i : ExtData Ω F ρ => V.valuation i.s) (Finset.mem_image_of_mem _ hi₂)
  · change c' • i.e ∈ _
    rw [← hfE i hi, Finset.smul_sum]
    have e : ∀ x ∈ e_image_finset d, c' • lift_to_zmod_p_pow i x • x = (c' / c * lift_to_zmod_p_pow i x) • (c • x) := fun x _ => by
      rw [smul_smul, smul_smul]; congr 1; field_simp
    rw [Finset.sum_congr rfl e]
    refine integer_combination_in_span b.1 _ _ _ (fun x => c • x) (fun x hx => ?_) (fun x hx => ?_)
    · rw [mul_comm (c' / c), show lift_to_zmod_p_pow i x * (c' / c) = c' / c * lift_to_zmod_p_pow i x by ring]
      exact h_j_bound_5 _ (hA' _ (by simp [Finset.mem_image_of_mem _ hx]))
    · obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i'.smul_2 c, Finset.mem_image_of_mem _ hi', rfl⟩)
  · have h1 : b.1 (c' * (i.c / i₀.c)) ≤ b.1 c := hA' _ (by simp)
    calc b.1 (i.smul_2 c').c = b.1 (c' * (i.c / i₀.c)) * b.1 i₀.c := by
          rw [← map_mul]; congr 1; simp only [ExtData.smul_2]; field_simp
      _ ≤ b.1 c * b.1 i₀.c := by gcongr
      _ = b.1 (i₀.smul_2 c).c := (map_mul _ _ _).symm
      _ ≤ _ := Finset.le_sup (f := fun i : ExtData Ω F ρ => b.1 i.c) (Finset.mem_image_of_mem _ hi₀)

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
