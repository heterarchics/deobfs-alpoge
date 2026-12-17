import Proofs.reduced_basis_valuation
import Proofs.laurent_series_valuation_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open IntermediateField Module

namespace equivalence_classes_weighted_sum

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem relation_symmetric_equivalence_classes_weighted_sum {N : finite_intermediate_fields L t} {b b' : ring_hom_data L t} (h : ring_hom_data.equivalent_characters N b b') : ring_hom_data.equivalent_characters N b' b :=
  fun a ha => (h a ha).symm

theorem equiv_trans_equivalence_classes_weighted_sum {N : finite_intermediate_fields L t} {b b' b'' : ring_hom_data L t} (h : ring_hom_data.equivalent_characters N b b')
    (h' : ring_hom_data.equivalent_characters N b' b'') : ring_hom_data.equivalent_characters N b b'' :=
  fun a ha => (h a ha).trans (h' a ha)

theorem equiv_mono {N N' : finite_intermediate_fields L t} (hle : N.1 ≤ N'.1) {b b' : ring_hom_data L t}
    (h : ring_hom_data.equivalent_characters N' b b') : ring_hom_data.equivalent_characters N b b' :=
  fun a ha => h a (hle ha)

theorem equiv_val_eq {N : finite_intermediate_fields L t} {b b' : ring_hom_data L t} (h : ring_hom_data.equivalent_characters N b b') :
    b.stdBasis_x N = b'.stdBasis_x N := by
  unfold ring_hom_data.stdBasis_x
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact hl⟩
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact hl⟩

def constant_on_equiv_classes (N : finite_intermediate_fields L t) (φ : ring_hom_data L t → ℝ) : Prop :=
  ∀ b b', ring_hom_data.equivalent_characters N b b' → φ b = φ b'

def supported_on_finite_classes (N : finite_intermediate_fields L t) (φ : ring_hom_data L t → ℝ) : Prop :=
  ∃ s : Finset (ring_hom_data L t), ∀ b, φ b = 0 ∨ ∃ b' ∈ s, ring_hom_data.equivalent_characters N b b'

def witt_poly_sum_with_pull (N : finite_intermediate_fields L t) (σ : valuation_subring_data_reduced_basis_valuation L N.1 → ring_hom_data L t) (φ : ring_hom_data L t → ℝ) : ℝ :=
  ∑ᶠ P, φ (σ P) / ((σ P).stdBasis_x N * finrank L⟮t⟯ N.1)

theorem constant_on_equiv_classes.mono {N N' : finite_intermediate_fields L t} (hle : N.1 ≤ N'.1) {φ : ring_hom_data L t → ℝ}
    (h : constant_on_equiv_classes N φ) : constant_on_equiv_classes N' φ :=
  fun b b' hs => h b b' (equiv_mono hle hs)

theorem supported_on_finite_classes.add {N : finite_intermediate_fields L t} {φ ψ : ring_hom_data L t → ℝ} (hφ : supported_on_finite_classes N φ)
    (hψ : supported_on_finite_classes N ψ) : supported_on_finite_classes N (φ + ψ) := by
  classical
  obtain ⟨s₁, h₁⟩ := hφ
  obtain ⟨s₂, h₂⟩ := hψ
  refine ⟨s₁ ∪ s₂, fun b => ?_⟩
  rcases h₁ b with h₁ | ⟨b', hb', hs⟩
  · rcases h₂ b with h₂ | ⟨b', hb', hs⟩
    · left; simp [h₁, h₂]
    · exact Or.inr ⟨b', Finset.mem_union_right _ hb', hs⟩
  · exact Or.inr ⟨b', Finset.mem_union_left _ hb', hs⟩

theorem supported_on_finite_classes.smul {N : finite_intermediate_fields L t} {φ : ring_hom_data L t → ℝ} (c : ℝ) (hφ : supported_on_finite_classes N φ) :
    supported_on_finite_classes N (c • φ) := by
  obtain ⟨s, h⟩ := hφ
  refine ⟨s, fun b => ?_⟩
  rcases h b with h | h
  · left; simp [h]
  · exact Or.inr h

section h_section_26

variable {N : finite_intermediate_fields L t} {π : ring_hom_data L t → valuation_subring_data_reduced_basis_valuation L N.1} {σ : valuation_subring_data_reduced_basis_valuation L N.1 → ring_hom_data L t}

theorem finite_support_of_section (hπ : surjective_basis_correspondence N π) (hσ : ∀ P, π (σ P) = P) {φ : ring_hom_data L t → ℝ}
    (hφ : supported_on_finite_classes N φ) : ∃ T : Finset (valuation_subring_data_reduced_basis_valuation L N.1), ∀ P ∉ T, φ (σ P) = 0 := by
  classical
  obtain ⟨s, hs⟩ := hφ
  refine ⟨s.image π, fun P hP => ?_⟩
  rcases hs (σ P) with h | ⟨b', hb', h_c_prime_3⟩
  · exact h
  · exfalso
    apply hP
    rw [Finset.mem_image]
    exact ⟨b', hb', by rw [(hπ.2.1 b' (σ P)).mpr (relation_symmetric_equivalence_classes_weighted_sum h_c_prime_3), hσ]⟩

theorem weighted_sum_finite {φ : ring_hom_data L t → ℝ} (T : Finset (valuation_subring_data_reduced_basis_valuation L N.1))
    (hT : ∀ P ∉ T, φ (σ P) = 0) :
    witt_poly_sum_with_pull N σ φ = ∑ P ∈ T, φ (σ P) / ((σ P).stdBasis_x N * finrank L⟮t⟯ N.1) := by
  unfold witt_poly_sum_with_pull
  apply finsum_eq_sum_of_support_subset
  intro P hP
  by_contra h
  exact hP (by simp only [hT P h, zero_div])

theorem weighted_sum_add_equivalence_classes_weighted_sum (hπ : surjective_basis_correspondence N π) (hσ : ∀ P, π (σ P) = P) {φ ψ : ring_hom_data L t → ℝ}
    (hφ : supported_on_finite_classes N φ) (hψ : supported_on_finite_classes N ψ) :
    witt_poly_sum_with_pull N σ (φ + ψ) = witt_poly_sum_with_pull N σ φ + witt_poly_sum_with_pull N σ ψ := by
  classical
  obtain ⟨T₁, h₁⟩ := finite_support_of_section hπ hσ hφ
  obtain ⟨T₂, h₂⟩ := finite_support_of_section hπ hσ hψ
  have h₁' : ∀ P ∉ T₁ ∪ T₂, φ (σ P) = 0 := fun P hP =>
    h₁ P fun h => hP (Finset.mem_union_left _ h)
  have h₂' : ∀ P ∉ T₁ ∪ T₂, ψ (σ P) = 0 := fun P hP =>
    h₂ P fun h => hP (Finset.mem_union_right _ h)
  rw [weighted_sum_finite _ h₁', weighted_sum_finite _ h₂',
    weighted_sum_finite (φ := φ + ψ) _ fun P hP => by simp [h₁' P hP, h₂' P hP],
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Pi.add_apply, add_div]

theorem weighted_sum_smul_equivalence_classes_weighted_sum (hπ : surjective_basis_correspondence N π) (hσ : ∀ P, π (σ P) = P) {φ : ring_hom_data L t → ℝ} (c : ℝ)
    (hφ : supported_on_finite_classes N φ) : witt_poly_sum_with_pull N σ (c • φ) = c * witt_poly_sum_with_pull N σ φ := by
  obtain ⟨T, hT⟩ := finite_support_of_section hπ hσ hφ
  rw [weighted_sum_finite _ hT, weighted_sum_finite (φ := c • φ) T fun P hP => by simp [hT P hP],
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc]

theorem mem_radius_iff_le_one (hM : valuation_ring_characterization_reduced_basis_valuation) (hc : alg_closed_char_zero_with_transcendental_ext L N.1) (hπ : surjective_basis_correspondence N π) (b : ring_hom_data L t)
    (hu : 0 < b.stdBasis_x N) (a : N.1) : a ∈ (π b).R ↔ b.1 a ≤ 1 := by
  have := hc
  rw [hM L N.1 (π b) a]
  by_cases ha : a = 0
  · subst ha
    simp [valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
  rw [valuation_subring_data_reduced_basis_valuation.iff_le_valuation _ ha]
  have h := hπ.2.2 b a
  have ha' : (a : Ω) ≠ 0 := fun h0 => ha (Subtype.ext h0)
  have corollary_Q : (0 : ℝ) < b.1 a := by
    have : b.1 (a : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha'
    exact_mod_cast pos_iff_ne_zero.mpr this
  constructor
  · intro h0
    by_contra h1
    rw [not_le] at h1
    have hl : neg_log (b.1 a) < 0 := by
      unfold neg_log
      exact neg_neg_of_pos (Real.log_pos (by exact_mod_cast h1))
    rw [h] at hl
    have : (0 : ℝ) ≤ ((π b).to_fin_conversion a : ℝ) := by exact_mod_cast h0
    nlinarith
  · intro h1
    have hl : 0 ≤ neg_log (b.1 a) := by
      unfold neg_log
      exact neg_nonneg.mpr (Real.log_nonpos corollary_Q.le (by exact_mod_cast h1))
    rw [h] at hl
    exact_mod_cast nonneg_of_mul_nonneg_left hl hu

end h_section_26

theorem eq_of_radius_eq {k F : Type} [Field k] [Field F] [Algebra k F] {P Q : valuation_subring_data_reduced_basis_valuation k F}
    (h : P.R = Q.R) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

section le_pow_two

variable {N N' : finite_intermediate_fields L t} [Algebra N.1 N'.1] [IsScalarTower L N.1 N'.1]
  [FiniteDimensional N.1 N'.1] {π : ring_hom_data L t → valuation_subring_data_reduced_basis_valuation L N.1} {π' : ring_hom_data L t → valuation_subring_data_reduced_basis_valuation L N'.1}

theorem radius_compat (hM : valuation_ring_characterization_reduced_basis_valuation) (hc : alg_closed_char_zero_with_transcendental_ext L N.1) (hc' : alg_closed_char_zero_with_transcendental_ext L N'.1)
    (hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a) (hπ : surjective_basis_correspondence N π)
    (hπ' : surjective_basis_correspondence N' π') (b : ring_hom_data L t) (hu : 0 < b.stdBasis_x N) (hu' : 0 < b.stdBasis_x N') :
    (π' b).restrict_2 N.1 = π b := by
  apply eq_of_radius_eq
  ext a
  simp only [valuation_subring_data_reduced_basis_valuation.restrict_2, ValuationSubring.mem_comap]
  rw [mem_radius_iff_le_one hM hc' hπ' b hu', mem_radius_iff_le_one hM hc hπ b hu, hcoe]

theorem valuation_ratio_of_places (hC : conjecture_bundle_reduced_basis_valuation) (hc : alg_closed_char_zero_with_transcendental_ext L N.1) (hc' : alg_closed_char_zero_with_transcendental_ext L N'.1)
    (hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a) (hπ : surjective_basis_correspondence N π)
    (hπ' : surjective_basis_correspondence N' π') (b : ring_hom_data L t) (hu : 0 < b.stdBasis_x N) (hu' : 0 < b.stdBasis_x N') :
    (((π' b).restricted_degree N.1 : ℕ) : ℝ) = b.stdBasis_x N / b.stdBasis_x N' := by
  have := hc
  have h_vars_subset_2 := radius_compat hC.valuation_ring_char hc hc' hcoe hπ hπ' b hu hu'
  have h1 := hπ'.2.2 b (algebraMap N.1 N'.1 (π b).frame_K_of_other_place)
  have h2 := hπ.2.2 b (π b).frame_K_of_other_place
  rw [hcoe] at h1
  rw [h1, valuation_subring_data_reduced_basis_valuation.valuation_uniformizer_val _ hC.h_val_surjective] at h2
  unfold valuation_subring_data_reduced_basis_valuation.restricted_degree
  rw [h_vars_subset_2]
  set z := (π' b).to_fin_conversion (algebraMap N.1 N'.1 (π b).frame_K_of_other_place)
  have hz : (z : ℝ) = b.stdBasis_x N / b.stdBasis_x N' := by
    rw [eq_div_iff hu'.ne', h2]
    simp
  have norm_nonneg_z : (0 : ℤ) ≤ z := by
    have : (0 : ℝ) ≤ z := by rw [hz]; positivity
    exact_mod_cast this
  rw [← hz, ← Int.cast_natCast, Int.toNat_of_nonneg norm_nonneg_z]

end le_pow_two

theorem independence_of_sections_algebra_extension (hC : conjecture_bundle_reduced_basis_valuation) (hu : ∀ (M : finite_intermediate_fields L t) (b : ring_hom_data L t), 0 < b.stdBasis_x M)
    {N N' : finite_intermediate_fields L t} [Algebra N.1 N'.1] [IsScalarTower L N.1 N'.1] [FiniteDimensional N.1 N'.1]
    (hc : alg_closed_char_zero_with_transcendental_ext L N.1) (hc' : alg_closed_char_zero_with_transcendental_ext L N'.1)
    (hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a)
    (total_coeff_degree : (finrank L⟮t⟯ N'.1 : ℝ) = finrank L⟮t⟯ N.1 * finrank N.1 N'.1)
    {π : ring_hom_data L t → valuation_subring_data_reduced_basis_valuation L N.1} {π' : ring_hom_data L t → valuation_subring_data_reduced_basis_valuation L N'.1} (hπ : surjective_basis_correspondence N π)
    (hπ' : surjective_basis_correspondence N' π') {σ : valuation_subring_data_reduced_basis_valuation L N.1 → ring_hom_data L t} {σ' : valuation_subring_data_reduced_basis_valuation L N'.1 → ring_hom_data L t}
    (hσ : ∀ P, π (σ P) = P) (hσ' : ∀ Q, π' (σ' Q) = Q) {φ : ring_hom_data L t → ℝ} (hfac : constant_on_equiv_classes N φ)
    (hfin : supported_on_finite_classes N φ) : witt_poly_sum_with_pull N' σ' φ = witt_poly_sum_with_pull N σ φ := by
  classical
  have := hc
  have := hc'
  have := N.2
  obtain ⟨T, hT⟩ := finite_support_of_section hπ hσ hfin
  choose S hS hsum using fun P : valuation_subring_data_reduced_basis_valuation L N.1 => hC.place_split_sum_eq_deg L N.1 N'.1 P
  have h_vars_subset_2 : ∀ b, (π' b).restrict_2 N.1 = π b := fun b =>
    radius_compat hC.valuation_ring_char hc hc' hcoe hπ hπ' b (hu N b) (hu N' b)
  have h_c_prime_3 : ∀ Q, ring_hom_data.equivalent_characters N (σ' Q) (σ (Q.restrict_2 N.1)) := fun Q => by
    apply (hπ.2.1 _ _).mp
    rw [← h_vars_subset_2, hσ', hσ]
  have log_height_bound : ∀ Q, φ (σ' Q) / ((σ' Q).stdBasis_x N' * finrank L⟮t⟯ N'.1) =
      φ (σ (Q.restrict_2 N.1)) / ((σ (Q.restrict_2 N.1)).stdBasis_x N * finrank L⟮t⟯ N'.1) * Q.restricted_degree N.1 := by
    intro Q
    have hr := valuation_ratio_of_places hC hc hc' hcoe hπ hπ' (σ' Q) (hu N _) (hu N' _)
    rw [hσ'] at hr
    rw [hr, hfac _ _ (h_c_prime_3 Q), equiv_val_eq (h_c_prime_3 Q)]
    have h1 := (hu N (σ (Q.restrict_2 N.1))).ne'
    have h2 := (hu N' (σ' Q)).ne'
    have h3 : (finrank L⟮t⟯ N'.1 : ℝ) ≠ 0 := by
      rw [total_coeff_degree]
      have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
      have : 0 < finrank N.1 N'.1 := finrank_pos
      positivity
    field_simp
  have hdisj : (T : Set (valuation_subring_data_reduced_basis_valuation L N.1)).PairwiseDisjoint S := by
    intro P _ P' _ kernel_nonzero
    rw [Function.onFun, Finset.disjoint_left]
    intro Q hQ hQ'
    exact kernel_nonzero (((hS P Q).mpr hQ).symm.trans ((hS P' Q).mpr hQ'))
  have hsupp : ∀ Q ∉ T.biUnion S, φ (σ' Q) = 0 := by
    intro Q hQ
    rw [hfac _ _ (h_c_prime_3 Q)]
    apply hT
    intro hP
    exact hQ (Finset.mem_biUnion.mpr ⟨_, hP, (hS _ Q).mp rfl⟩)
  rw [weighted_sum_finite _ hsupp, weighted_sum_finite _ hT, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hQ : ∀ Q ∈ S P, Q.restrict_2 N.1 = P := fun Q hQ => (hS P Q).mpr hQ
  rw [Finset.sum_congr rfl fun Q hQ' => by rw [log_height_bound Q, hQ Q hQ'], ← Finset.mul_sum]
  have hs : (∑ Q ∈ S P, (Q.restricted_degree N.1 : ℝ)) = finrank N.1 N'.1 := by exact_mod_cast hsum P
  rw [hs, total_coeff_degree]
  have h1 := (hu N (σ P)).ne'
  have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
  have : 0 < finrank N.1 N'.1 := finrank_pos
  field_simp

theorem independence_of_sections_subfield_extension (hC : conjecture_bundle_reduced_basis_valuation) (hu : ∀ (M : finite_intermediate_fields L t) (b : ring_hom_data L t), 0 < b.stdBasis_x M)
    {N N' : finite_intermediate_fields L t} (hle : N.1 ≤ N'.1) (hc : alg_closed_char_zero_with_transcendental_ext L N.1) (hc' : alg_closed_char_zero_with_transcendental_ext L N'.1)
    {π : ring_hom_data L t → valuation_subring_data_reduced_basis_valuation L N.1} {π' : ring_hom_data L t → valuation_subring_data_reduced_basis_valuation L N'.1} (hπ : surjective_basis_correspondence N π)
    (hπ' : surjective_basis_correspondence N' π') {σ : valuation_subring_data_reduced_basis_valuation L N.1 → ring_hom_data L t} {σ' : valuation_subring_data_reduced_basis_valuation L N'.1 → ring_hom_data L t}
    (hσ : ∀ P, π (σ P) = P) (hσ' : ∀ Q, π' (σ' Q) = Q) {φ : ring_hom_data L t → ℝ} (hfac : constant_on_equiv_classes N φ)
    (hfin : supported_on_finite_classes N φ) : witt_poly_sum_with_pull N' σ' φ = witt_poly_sum_with_pull N σ φ := by
  have := N.2
  have := N'.2
  let _ : Algebra N.1 N'.1 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower L⟮t⟯ N.1 N'.1 :=
    IsScalarTower.of_algebraMap_eq fun x => ((IntermediateField.inclusion hle).commutes x).symm
  have : IsScalarTower L N.1 N'.1 := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : FiniteDimensional N.1 N'.1 := FiniteDimensional.right L⟮t⟯ N.1 N'.1
  have hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a := fun a => rfl
  have : Module.Free L⟮t⟯ N.1 := Module.Free.of_divisionRing _ _
  have : Module.Free N.1 N'.1 := Module.Free.of_divisionRing _ _
  have total_coeff_degree : (finrank L⟮t⟯ N'.1 : ℝ) = finrank L⟮t⟯ N.1 * finrank N.1 N'.1 := by
    rw [← finrank_mul_finrank L⟮t⟯ N.1 N'.1, Nat.cast_mul]
  exact independence_of_sections_algebra_extension hC hu hc hc' hcoe total_coeff_degree hπ hπ' hσ hσ' hfac hfin

end equivalence_classes_weighted_sum

open equivalence_classes_weighted_sum in
theorem main_implication_chain_result_reduced_basis_valuation : prop_a_reduced_basis_valuation := by
  intro hC _ hR hU hF hO L Ω _ _ _ t hb
  classical
  have hu : ∀ (N : finite_intermediate_fields L t) (b : ring_hom_data L t), 0 < b.stdBasis_x N := fun N b => (hU L Ω t hb N b).1
  choose h_hom_bound π hπ using hR L Ω t hb
  let σ : ∀ N : finite_intermediate_fields L t, valuation_subring_data_reduced_basis_valuation L N.1 → ring_hom_data L t := fun N => Function.surjInv (hπ N).1
  have hσ : ∀ N P, π N (σ N P) = P := fun N => Function.surjInv_eq (hπ N).1
  have h_valuation_prop_3 : ∀ φ, finite_dg_structure φ → ∀ N, supported_on_finite_classes N φ := fun φ hφ N =>
    hF L Ω t hb N (fun b => φ b = 0) hφ.2
  have hcmp : ∀ (N₁ N₂ : finite_intermediate_fields L t) (φ : ring_hom_data L t → ℝ), constant_on_equiv_classes N₁ φ → constant_on_equiv_classes N₂ φ →
      supported_on_finite_classes N₁ φ → supported_on_finite_classes N₂ φ → witt_poly_sum_with_pull N₁ (σ N₁) φ = witt_poly_sum_with_pull N₂ (σ N₂) φ := by
    intro N₁ N₂ φ h₁ h₂ f₁ f₂
    have := N₁.2
    have := N₂.2
    let N₃ : finite_intermediate_fields L t := ⟨N₁.1 ⊔ N₂.1, inferInstance⟩
    rw [← independence_of_sections_subfield_extension hC hu (N := N₁) (N' := N₃) le_sup_left (h_hom_bound N₁) (h_hom_bound N₃) (hπ N₁) (hπ N₃)
        (hσ N₁) (hσ N₃) h₁ f₁,
      independence_of_sections_subfield_extension hC hu (N := N₂) (N' := N₃) le_sup_right (h_hom_bound N₂) (h_hom_bound N₃) (hπ N₂) (hπ N₃)
        (hσ N₂) (hσ N₃) h₂ f₂]
  let I : (ring_hom_data L t → ℝ) → ℝ := fun φ =>
    if h : ∃ N, constant_on_equiv_classes N φ then witt_poly_sum_with_pull h.choose (σ h.choose) φ else 0
  have hI : ∀ N φ, constant_on_equiv_classes N φ → (∀ N', supported_on_finite_classes N' φ) → I φ = witt_poly_sum_with_pull N (σ N) φ := by
    intro N φ hN hfin
    have h : ∃ N, constant_on_equiv_classes N φ := ⟨N, hN⟩
    simp only [I, dite_eq_left h]
    exact hcmp _ _ _ h.choose_spec hN (hfin _) (hfin _)
  have h_sieve_weight : integral_axioms I := by
    refine ⟨fun φ ψ hφ hψ => ?_, fun c φ hφ => ?_, fun φ hφ h0 => ?_, fun N b => ?_⟩
    · obtain ⟨N₁, h₁⟩ := hφ.1
      obtain ⟨N₂, h₂⟩ := hψ.1
      have := N₁.2
      have := N₂.2
      let N₃ : finite_intermediate_fields L t := ⟨N₁.1 ⊔ N₂.1, inferInstance⟩
      have h₁' : constant_on_equiv_classes N₃ φ := constant_on_equiv_classes.mono (N := N₁) le_sup_left h₁
      have h₂' : constant_on_equiv_classes N₃ ψ := constant_on_equiv_classes.mono (N := N₂) le_sup_right h₂
      rw [hI N₃ (φ + ψ) (fun b b' hs => by simp only [Pi.add_apply, h₁' b b' hs, h₂' b b' hs])
          fun M => (h_valuation_prop_3 φ hφ M).add (h_valuation_prop_3 ψ hψ M),
        hI N₃ φ h₁' (h_valuation_prop_3 φ hφ), hI N₃ ψ h₂' (h_valuation_prop_3 ψ hψ),
        weighted_sum_add_equivalence_classes_weighted_sum (hπ N₃) (hσ N₃) (h_valuation_prop_3 φ hφ N₃) (h_valuation_prop_3 ψ hψ N₃)]
    · obtain ⟨N, hN⟩ := hφ.1
      rw [hI N (c • φ) (fun b b' hs => by simp only [Pi.smul_apply, hN b b' hs])
          fun M => (h_valuation_prop_3 φ hφ M).smul c,
        hI N φ hN (h_valuation_prop_3 φ hφ), weighted_sum_smul_equivalence_classes_weighted_sum (hπ N) (hσ N) c (h_valuation_prop_3 φ hφ N)]
    · obtain ⟨N, hN⟩ := hφ.1
      rw [hI N φ hN (h_valuation_prop_3 φ hφ)]
      exact finsum_nonneg fun P => div_nonneg (h0 _) (mul_nonneg (hu N _).le (Nat.cast_nonneg _))
    · let χ : ring_hom_data L t → ℝ := fun b' => if ring_hom_data.equivalent_characters N b b' then b.stdBasis_x N else 0
      show I χ = _
      have hfac : constant_on_equiv_classes N χ := by
        intro b' b'' hs
        by_cases h : ring_hom_data.equivalent_characters N b b'
        · simp only [χ, ite_eq_left h, ite_eq_left (equiv_trans_equivalence_classes_weighted_sum h hs)]
        · have h' : ¬ring_hom_data.equivalent_characters N b b'' := fun h' => h (equiv_trans_equivalence_classes_weighted_sum h' (relation_symmetric_equivalence_classes_weighted_sum hs))
          simp only [χ, ite_eq_right h, ite_eq_right h']
      have h_contour_integral_eq : finite_dg_structure χ := by
        refine ⟨⟨N, hfac⟩, ?_⟩
        obtain ⟨a, ha, h⟩ := hO L Ω t hb N b
        exact ⟨a, ha, fun b' hb' => ite_eq_right (h b' hb')⟩
      have hT : ∀ P ∉ ({π N b} : Finset (valuation_subring_data_reduced_basis_valuation L N.1)), χ (σ N P) = 0 := by
        intro P hP
        have hs : ¬ring_hom_data.equivalent_characters N b (σ N P) := fun hs =>
          hP (Finset.mem_singleton.mpr ((hσ N P).symm.trans (((hπ N).2.1 _ _).mpr hs).symm))
        simp only [χ, ite_eq_right hs]
      have hs : ring_hom_data.equivalent_characters N b (σ N (π N b)) := ((hπ N).2.1 _ _).mp (hσ N _).symm
      rw [hI N χ hfac (h_valuation_prop_3 χ h_contour_integral_eq), weighted_sum_finite _ hT, Finset.sum_singleton]
      simp only [χ, ite_eq_left hs]
      rw [← equiv_val_eq hs]
      have := N.2
      have h1 := (hu N b).ne'
      have h2 : (finrank L⟮t⟯ N.1 : ℝ) ≠ 0 := by
        have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
        positivity
      field_simp
  unfold step_mean
  exact Classical.epsilon_spec ⟨I, h_sieve_weight⟩

end bounded_height_framework.reduced_basis_valuation
