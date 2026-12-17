import Proofs.submodule_rank_pair_property
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair.pair_valuation_extension_galois

open IntermediateField Polynomial
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem neg_log_implies_gt_one {x : ℝ≥0} (h : neg_log x < 0) : 1 < x := by
  by_contra hx
  have : Real.log x ≤ 0 := Real.log_nonpos x.2 (by exact_mod_cast not_lt.1 hx)
  simp only [neg_log] at h
  linarith

theorem pos_log_implies_lt_one {x : ℝ≥0} (h : 0 < neg_log x) : x < 1 := by
  by_contra hx
  have : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast not_lt.1 hx)
  simp only [neg_log] at h
  linarith

theorem mem_val_order_iff (N : finite_intermediate_fields L t) {x : Ω} (hx : x ∈ L⟮t⟯) : x ∈ N.1 :=
  N.1.algebraMap_mem ⟨x, hx⟩

theorem bottom_intermediate_field_subset {x : Ω} (hx : x ∈ (⊥ : IntermediateField L⟮t⟯ Ω)) : x ∈ L⟮t⟯ := by
  obtain ⟨y, rfl⟩ := mem_bot.1 hx
  exact y.2

theorem galois_aut_fixes_base (σ : Ω ≃ₐ[L⟮t⟯] Ω) {x : Ω} (hx : x ∈ L⟮t⟯) : σ x = x :=
  σ.commutes ⟨x, hx⟩

theorem b_algebraMap_le_one (b : ring_hom_data L t) (a : L) : b.1 (algebraMap L Ω a) ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  · exact (b.2.1 a h).le

theorem valuation_of_t_minus_a_is_integer (b : ring_hom_data L t) (a : L) : ∃ n : ℤ, neg_log (b.1 (t - algebraMap L Ω a)) = n := by
  rcases b.2.2 with h | ⟨c, hc⟩
  · refine ⟨-1, ?_⟩
    have hlt : b.1 (algebraMap L Ω a) < b.1 t :=
      lt_of_le_of_lt (b_algebraMap_le_one b a) (neg_log_implies_gt_one (by rw [h]; norm_num))
    have e : b.1 (t - algebraMap L Ω a) = b.1 t := by
      apply Valuation.map_eq_of_sub_lt
      rw [sub_sub_cancel_left, Valuation.map_neg]
      exact hlt
    rw [e, h]
    norm_num
  · by_cases hac : a = c
    · exact ⟨1, by rw [hac, hc]; norm_num⟩
    · refine ⟨0, ?_⟩
      have h1 : b.1 (algebraMap L Ω (c - a)) = 1 := b.2.1 _ (sub_ne_zero.mpr (Ne.symm hac))
      have hlt : b.1 (t - algebraMap L Ω c) < 1 := pos_log_implies_lt_one (by rw [hc]; norm_num)
      have e : b.1 (t - algebraMap L Ω a) = b.1 (algebraMap L Ω (c - a)) := by
        apply Valuation.map_eq_of_sub_lt
        rw [h1]
        convert hlt using 2
        rw [map_sub]
        ring
      rw [e, h1, valuation_one_eq_zero_reduced_basis_valuation]
      norm_num

theorem valuation_of_polynomial_eval_is_integer (hB : transcendental_extension_setup L t) (b : ring_hom_data L t) (p : L[X]) :
    ∃ n : ℤ, neg_log (b.1 (aeval t p)) = n := by
  have := hB.l_alg_closed
  have ht : ∀ a : L, t - algebraMap L Ω a ≠ 0 := fun a h =>
    hB.trans (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap a)
  have hp : aeval t p = algebraMap L Ω p.leadingCoeff *
      (p.roots.map fun a => t - algebraMap L Ω a).prod := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p) IsAlgClosed.card_roots_eq_natDegree]
    simp [map_multiset_prod, Multiset.map_map]
  have hs : ∀ s : Multiset L, (s.map fun a => t - algebraMap L Ω a).prod ≠ 0 ∧
      ∃ n : ℤ, neg_log (b.1 (s.map fun a => t - algebraMap L Ω a).prod) = n := by
    intro s
    induction s using Multiset.induction_on with
    | empty => exact ⟨by simp, 0, by simp [valuation_one_eq_zero_reduced_basis_valuation]⟩
    | cons a s ih =>
      obtain ⟨h0, n, hn⟩ := ih
      obtain ⟨k, hk⟩ := valuation_of_t_minus_a_is_integer b a
      refine ⟨by simpa using mul_ne_zero (ht a) h0, k + n, ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul,
        log_mul_nonneg ((Valuation.ne_zero_iff _).2 (ht a)) ((Valuation.ne_zero_iff _).2 h0), hk, hn]
      push_cast
      ring
  obtain ⟨h0, n, hn⟩ := hs p.roots
  by_cases hl : p.leadingCoeff = 0
  · exact ⟨0, by rw [hp, hl, map_zero, zero_mul, map_zero, valuation_zero_eq_zero_reduced_basis_valuation]; simp⟩
  · refine ⟨n, ?_⟩
    rw [hp, map_mul, b.2.1 _ hl, one_mul, hn]

theorem valuation_of_field_element_is_integer (hB : transcendental_extension_setup L t) (b : ring_hom_data L t) {x : Ω} (hx : x ∈ L⟮t⟯) :
    ∃ n : ℤ, neg_log (b.1 x) = n := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff L x).1 hx
  obtain ⟨m, hm⟩ := valuation_of_polynomial_eval_is_integer hB b r
  obtain ⟨n, hn⟩ := valuation_of_polynomial_eval_is_integer hB b s
  by_cases hr : aeval t r = 0
  · exact ⟨0, by simp [hr, valuation_zero_eq_zero_reduced_basis_valuation]⟩
  by_cases hs : aeval t s = 0
  · exact ⟨0, by simp [hs, valuation_zero_eq_zero_reduced_basis_valuation]⟩
  refine ⟨m - n, ?_⟩
  rw [div_eq_mul_inv, map_mul, map_inv₀,
    log_mul_nonneg ((Valuation.ne_zero_iff _).2 hr) (inv_ne_zero ((Valuation.ne_zero_iff _).2 hs)), valuation_inv_reduced_basis_valuation, hm, hn]
  push_cast
  ring

theorem valuation_extension_bounded_by_one (N : finite_intermediate_fields L t) (b : ring_hom_data L t) : b.stdBasis_x N ≤ 1 := by
  have ht : t ∈ L⟮t⟯ := mem_adjoin_simple_self L t
  have hmem : ∃ w ∈ N.1, neg_log (b.1 w) = 1 := by
    rcases b.2.2 with h | ⟨c, hc⟩
    · exact ⟨t⁻¹, mem_val_order_iff N (inv_mem ht), by rw [map_inv₀, valuation_inv_reduced_basis_valuation, h]; norm_num⟩
    · exact ⟨t - algebraMap L Ω c, mem_val_order_iff N (sub_mem ht (IntermediateField.algebraMap_mem _ c)), hc⟩
  obtain ⟨w, hw, h1⟩ := hmem
  exact csInf_le ⟨0, fun s hs => hs.1.le⟩ ⟨one_pos, w, hw, h1⟩

theorem equiv_val_eq (N : finite_intermediate_fields L t) {b b' : ring_hom_data L t} (h : ring_hom_data.equivalent_characters N b b') :
    b.stdBasis_x N = b'.stdBasis_x N := by
  have e : ∀ w ∈ N.1, neg_log (b.1 w) = neg_log (b'.1 w) := fun w hw => by rw [h w hw]
  simp only [ring_hom_data.stdBasis_x]
  congr 1
  ext s
  exact and_congr_right fun _ =>
    ⟨fun ⟨w, hw, hs⟩ => ⟨w, hw, (e w hw).symm.trans hs⟩, fun ⟨w, hw, hs⟩ => ⟨w, hw, (e w hw).trans hs⟩⟩

theorem valuation_extension_trivial_is_one (hB : transcendental_extension_setup L t) (hM : integral_valuation_structure L t) (N : finite_intermediate_fields L t) (hN : N.1 = ⊥)
    (b : ring_hom_data L t) : b.stdBasis_x N = 1 := by
  obtain ⟨hpos, ⟨w, hw, h_log_height_10⟩, -⟩ := hM.pair_AD_satisfies N b
  obtain ⟨n, hn⟩ := valuation_of_field_element_is_integer hB b (bottom_intermediate_field_subset (hN ▸ hw))
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by rw [← hn, h_log_height_10]; exact hpos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast quadratic_form_real_part_nonnegativity)
  exact le_antisymm (valuation_extension_bounded_by_one N b) (by rw [← h_log_height_10, hn]; exact hn1)

theorem field_extension_is_torsion_free : Module.IsTorsionFree L⟮t⟯ Ω :=
  Module.IsTorsionFree.of_smul_eq_zero fun r m h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun h => (map_eq_zero _).1 h) id

theorem normal_form (hB : transcendental_extension_setup L t) : Normal L⟮t⟯ Ω := by
  have := field_extension_is_torsion_free (L := L) (t := t)
  have : IsAlgClosure L⟮t⟯ Ω := ⟨hB.closed, hB.alg⟩
  exact IsAlgClosure.normal _ _

theorem galois_stability_of_subfield (hB : transcendental_extension_setup L t) (M : finite_intermediate_fields L t) (hG : IsGalois L⟮t⟯ M.1)
    (σ : Ω ≃ₐ[L⟮t⟯] Ω) {x : Ω} (hx : x ∈ M.1) : σ x ∈ M.1 := by
  have := normal_form hB
  exact (normal_iff_forall_map_le'.1 hG.to_normal σ) ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)

theorem finite_conjunction_preserves_condition (hM : integral_valuation_structure L t) {ι : Type} (s : Finset ι) (p : ι → ring_hom_data L t → Prop)
    (h : ∀ i ∈ s, generic_valuation_property (p i)) : generic_valuation_property fun b => ∀ i ∈ s, p i b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun b _ i hi => by simp at hi⟩
  | insert a s ha ih =>
    obtain ⟨c, hc, hp⟩ := hM.both _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨c, hc, fun b hb i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    exacts [(hp b hb).1, (hp b hb).2 i hi]

theorem galois_action_on_valuation_invariant (N : finite_intermediate_fields L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) {b : ring_hom_data L t}
    (h : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) : galois_invariant_weight N σ b = b.stdBasis_x N := by
  classical
  rw [galois_invariant_weight, ite_eq_left_iff]
  exact fun hn => absurd h hn

theorem galois_action_on_valuation_noninvariant_gives_zero (N : finite_intermediate_fields L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) {b : ring_hom_data L t}
    (h : ¬∀ c ∈ N.1, b.1 (σ c) = b.1 c) : galois_invariant_weight N σ b = 0 := by
  classical
  rw [galois_invariant_weight, ite_eq_right_iff]
  exact fun hp => absurd hp h

theorem twisted_valuation_vanishes_on_nonfixed (hM : integral_valuation_structure L t) (N : finite_intermediate_fields L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)
    (hσ : ∃ c ∈ N.1, σ c ≠ c) : generic_valuation_property fun b => galois_invariant_weight N σ b = 0 := by
  obtain ⟨c, hc, kernel_nonzero⟩ := hσ
  have hc0 : c ≠ 0 := by rintro rfl; exact kernel_nonzero (map_zero σ)
  obtain ⟨a, ha, hp⟩ := hM.both (fun b => b.1 c ≤ 1) (fun b => b.1 (σ c - c) = 1)
    ⟨c, hc0, fun b hb => hb.le⟩ ⟨σ c - c, sub_ne_zero.mpr kernel_nonzero, fun b hb => hb⟩
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨h1, h2⟩ := hp b hb
  refine galois_action_on_valuation_noninvariant_gives_zero N σ fun cubic_diophantine_bound_for_helper_fn => ?_
  obtain ⟨l, hl⟩ := hM.residue b c h1
  have hlt : algebraMap L Ω l ∈ L⟮t⟯ := IntermediateField.algebraMap_mem _ l
  have h3 : b.1 (σ c - algebraMap L Ω l) < 1 := by
    rw [← galois_aut_fixes_base σ hlt, ← map_sub, cubic_diophantine_bound_for_helper_fn _ (sub_mem hc (mem_val_order_iff N hlt))]
    exact hl
  have e : σ c - c = (σ c - algebraMap L Ω l) - (c - algebraMap L Ω l) := by ring
  have h4 : b.1 (σ c - c) < 1 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h3 hl)
  rw [h2] at h4
  exact lt_irrefl _ h4

theorem twisted_valuation_factors_through_quotient (hB : transcendental_extension_setup L t) (hM : integral_valuation_structure L t) (N : finite_intermediate_fields L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) :
    ∃ N' : finite_intermediate_fields L t, ∀ b b', ring_hom_data.equivalent_characters N' b b' → galois_invariant_weight N σ b = galois_invariant_weight N σ b' := by
  obtain ⟨M, hNM, -, hG⟩ := hM.level N ∅
  refine ⟨M, fun b b' hs => ?_⟩
  have key : (∀ c ∈ N.1, b.1 (σ c) = b.1 c) ↔ ∀ c ∈ N.1, b'.1 (σ c) = b'.1 c :=
    forall₂_congr fun c hc => by rw [hs c (hNM hc), hs _ (galois_stability_of_subfield hB M hG σ (hNM hc))]
  by_cases h : ∀ c ∈ N.1, b.1 (σ c) = b.1 c
  · rw [galois_action_on_valuation_invariant N σ h, galois_action_on_valuation_invariant N σ (key.1 h)]
    exact equiv_val_eq N fun a ha => hs a (hNM ha)
  · rw [galois_action_on_valuation_noninvariant_gives_zero N σ h, galois_action_on_valuation_noninvariant_gives_zero N σ (mt key.2 h)]

theorem twisted_valuation_is_valuation (hB : transcendental_extension_setup L t) (hM : integral_valuation_structure L t) (N : finite_intermediate_fields L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)
    (hσ : ∃ c ∈ N.1, σ c ≠ c) : finite_dg_structure (galois_invariant_weight N σ) :=
  ⟨twisted_valuation_factors_through_quotient hB hM N σ, twisted_valuation_vanishes_on_nonfixed hM N σ hσ⟩

theorem pair_valuation_nonneg (hM : integral_valuation_structure L t) (N : finite_intermediate_fields L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b : ring_hom_data L t) :
    0 ≤ galois_invariant_weight N σ b := by
  by_cases h : ∀ c ∈ N.1, b.1 (σ c) = b.1 c
  · rw [galois_action_on_valuation_invariant N σ h]
    exact (hM.pair_AD_satisfies N b).1.le
  · rw [galois_action_on_valuation_noninvariant_gives_zero N σ h]

end bounded_height_framework.reduced_basis_valuation.Pair.pair_valuation_extension_galois
