import Proofs.reduced_basis_valuation
import Proofs.valuation_ring_hom_props_3
import Proofs.laurent_series_valuation_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open IntermediateField
open scoped NNReal

namespace valuation_ring_and_place_properties

theorem log_nonneg_le_one {x : ℝ≥0} (h : x ≤ 1) : 0 ≤ neg_log x := by
  simp only [neg_log, Left.nonneg_neg_iff]
  exact Real.log_nonpos (NNReal.coe_nonneg x) (by exact_mod_cast h)

theorem log_cubed_bound_neg_for_gt_one {x : ℝ≥0} (h : 1 < x) : neg_log x < 0 := by
  have := Real.log_pos (by exact_mod_cast h : (1 : ℝ) < x)
  simp only [neg_log]
  linarith

theorem pos_log_implies_lt_one {x : ℝ≥0} (h : 0 < neg_log x) : x < 1 := by
  by_contra h'
  have := Real.log_nonneg (by exact_mod_cast not_lt.mp h' : (1 : ℝ) ≤ x)
  simp only [neg_log] at h
  linarith

theorem injective_nnreal {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) (h : neg_log x = neg_log y) : x = y := by
  simp only [neg_log, neg_inj] at h
  exact NNReal.coe_injective (Real.log_injOn_pos (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)))
    (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy))) h)

theorem valuation_mul_pow (x : ℝ≥0) (n : ℤ) : neg_log (x ^ n) = n * neg_log x := by
  simp only [neg_log, NNReal.coe_zpow, Real.log_zpow]
  ring

theorem valuation_alt_zero_maps_to_zero {k F : Type} [Field k] [Field F] [Algebra k F] (P : valuation_subring_data_reduced_basis_valuation k F) : P.to_fin_conversion 0 = 0 := by
  unfold valuation_subring_data_reduced_basis_valuation.to_fin_conversion
  simp only [P.R.zero_mem, ↓reduceIte, Nat.cast_eq_zero]
  unfold valuation_subring_data_reduced_basis_valuation.maximal_ideal_power_membership_valuation_arithmetic_laurent_series
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs]
  simp

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem mem_val_order_iff (N : finite_intermediate_fields L t) {a : Ω} (ha : a ∈ L⟮t⟯) : a ∈ N.1 :=
  N.1.algebraMap_mem ⟨a, ha⟩

theorem carrier_contains_t (N : finite_intermediate_fields L t) : t ∈ N.1 :=
  mem_val_order_iff N (mem_adjoin_simple_self L t)

theorem val_ring_contains_t_minus_c (N : finite_intermediate_fields L t) (c : L) : t - algebraMap L Ω c ∈ N.1 :=
  N.1.sub_mem (carrier_contains_t N) (mem_val_order_iff N (IntermediateField.algebraMap_mem L⟮t⟯ c))

theorem valuation_bounded_on_constants (b : ring_hom_data L t) (c : L) : b.1 (algebraMap L Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

theorem valuation_t_nonneg_from_shift (b : ring_hom_data L t) (c : L) (h : 0 < neg_log (b.1 (t - algebraMap L Ω c))) :
    0 ≤ neg_log (b.1 t) := by
  apply log_nonneg_le_one
  calc b.1 t = b.1 ((t - algebraMap L Ω c) + algebraMap L Ω c) := by rw [sub_add_cancel]
    _ ≤ max (b.1 (t - algebraMap L Ω c)) (b.1 (algebraMap L Ω c)) := b.1.map_add _ _
    _ ≤ 1 := max_le (pos_log_implies_lt_one h).le (valuation_bounded_on_constants b c)

theorem close_to_base_unique (b : ring_hom_data L t) {c c' : L} (h : 0 < neg_log (b.1 (t - algebraMap L Ω c)))
    (h' : 0 < neg_log (b.1 (t - algebraMap L Ω c'))) : c = c' := by
  by_contra kernel_nonzero
  have h1 : b.1 (algebraMap L Ω (c' - c)) = 1 := b.2.1 _ (sub_ne_zero.mpr (Ne.symm kernel_nonzero))
  have h2 : b.1 (algebraMap L Ω (c' - c)) < 1 := by
    calc b.1 (algebraMap L Ω (c' - c))
        = b.1 ((t - algebraMap L Ω c) - (t - algebraMap L Ω c')) := by rw [map_sub]; congr 1; ring
      _ ≤ max _ _ := b.1.map_sub _ _
      _ < 1 := max_lt (pos_log_implies_lt_one h) (pos_log_implies_lt_one h')
  exact h2.ne h1

theorem valuation_not_in_ring_implies_neg (b : ring_hom_data L t) (N : finite_intermediate_fields L t) : ∃ w ∈ N.1, neg_log (b.1 w) < 0 := by
  rcases b.2.2 with h | ⟨c, hc⟩
  · exact ⟨t, carrier_contains_t N, by rw [h]; norm_num⟩
  · refine ⟨(t - algebraMap L Ω c)⁻¹, N.1.inv_mem (val_ring_contains_t_minus_c N c), ?_⟩
    rw [map_inv₀, valuation_inv_reduced_basis_valuation, hc]
    norm_num

def place_under (N : finite_intermediate_fields L t) (b : ring_hom_data L t) : valuation_subring_data_reduced_basis_valuation L N.1 where
  R := (b.1.comap (algebraMap N.1 Ω)).valuationSubring
  h_algebra_map_mem_3 c := valuation_bounded_on_constants b c
  ne_top h := by
    obtain ⟨w, hw, hlt⟩ := valuation_not_in_ring_implies_neg b N
    have hm : (⟨w, hw⟩ : N.1) ∈ (b.1.comap (algebraMap N.1 Ω)).valuationSubring :=
      h ▸ ValuationSubring.mem_top _
    have hle : b.1 w ≤ 1 := hm
    exact (log_nonneg_le_one hle).not_gt hlt

theorem place_ring_membership_iff_le_one (N : finite_intermediate_fields L t) (b : ring_hom_data L t) (a : N.1) :
    a ∈ (place_under N b).R ↔ b.1 a ≤ 1 := Iff.rfl

theorem valuation_ring_is_intermediate (cl : conjecture_bundle_reduced_basis_valuation) (hb : transcendental_extension_setup L t) (N : finite_intermediate_fields L t) : alg_closed_char_zero_with_transcendental_ext L N.1 := by
  have hgen : L⟮AdjoinSimple.gen L t⟯ = ⊤ :=
    (lift_inj _ _).mp (by rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen])
  have : alg_closed_char_zero_with_transcendental_ext L L⟮t⟯ := ⟨hb.l_alg_closed, hb.char, ⟨AdjoinSimple.gen L t,
    (transcendental_algebraMap_iff (algebraMap L⟮t⟯ Ω).injective).mp
      (by rw [AdjoinSimple.algebraMap_gen]; exact hb.trans),
    FiniteDimensional.of_finrank_pos (by rw [finrank_eq_one_iff_eq_top.mpr hgen]; norm_num)⟩⟩
  have := N.2
  exact cl.scalar_tower_preserves_2 L L⟮t⟯ N.1

theorem eval_factorization_via_normalizer (cl : conjecture_bundle_reduced_basis_valuation) (N : finite_intermediate_fields L t) [alg_closed_char_zero_with_transcendental_ext L N.1] (b : ring_hom_data L t) (a : N.1)
    (ha : a ≠ 0) : neg_log (b.1 a) = (place_under N b).to_fin_conversion a * neg_log (b.1 (place_under N b).frame_K_of_other_place) := by
  set P := place_under N b
  have frame_derivative_formula : ∀ x : N.1, b.1 (x : Ω) = (b.1.comap (algebraMap N.1 Ω)) x := fun _ => rfl
  have hz := P.valuation_uniformizer_val cl.h_val_surjective
  have norm_nonneg_z := P.valuation_uniformizer_is_nonzero cl.h_val_surjective
  set z := P.frame_K_of_other_place
  set n := P.to_fin_conversion a
  set u : N.1 := a * z ^ (-n) with hu
  have hu0 : u ≠ 0 := mul_ne_zero ha (zpow_ne_zero _ norm_nonneg_z)
  have height_bounded_of_strict : P.to_fin_conversion u = 0 := by
    rw [hu, cl.valuation_log_index_multiplicative_height_valuation_decompositio L N.1 P _ _ ha (zpow_ne_zero _ norm_nonneg_z), P.valuation_int_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio norm_nonneg_z, hz]
    ring
  have hbu : neg_log (b.1 u) = 0 := by
    have h1 : 0 ≤ neg_log (b.1 u) := log_nonneg_le_one ((place_ring_membership_iff_le_one N b u).mp
      ((cl.valuation_ring_char L N.1 P u).mpr ((P.iff_le_valuation hu0).mpr height_bounded_of_strict.ge)))
    have h2 : 0 ≤ neg_log (b.1 (u⁻¹ : N.1)) := log_nonneg_le_one ((place_ring_membership_iff_le_one N b u⁻¹).mp
      ((cl.valuation_ring_char L N.1 P u⁻¹).mpr ((P.iff_le_valuation (inv_ne_zero hu0)).mpr
        (by rw [P.valuation_inv_negates cl.valuation_log_index_multiplicative_height_valuation_decompositio hu0, height_bounded_of_strict, neg_zero]))))
    rw [frame_derivative_formula, map_inv₀, ← frame_derivative_formula, valuation_inv_reduced_basis_valuation] at h2
    linarith
  have hau : a = u * z ^ n := by
    rw [hu, mul_assoc, ← zpow_add₀ norm_nonneg_z, neg_add_cancel, zpow_zero, mul_one]
  have hu1 : b.1 u ≠ 0 := (Valuation.ne_zero_iff _).mpr (by exact_mod_cast hu0)
  have coordinate_satisfies_H : b.1 z ≠ 0 := (Valuation.ne_zero_iff _).mpr (by exact_mod_cast norm_nonneg_z)
  rw [hau, frame_derivative_formula, map_mul, map_zpow₀, ← frame_derivative_formula, ← frame_derivative_formula, log_mul_nonneg hu1 (zpow_ne_zero _ coordinate_satisfies_H), hbu, valuation_mul_pow]
  ring

theorem eval_at_normalizer_distinguished_positive (cl : conjecture_bundle_reduced_basis_valuation) (N : finite_intermediate_fields L t) [alg_closed_char_zero_with_transcendental_ext L N.1] (b : ring_hom_data L t) :
    0 < neg_log (b.1 (place_under N b).frame_K_of_other_place) := by
  set P := place_under N b
  have frame_derivative_formula : ∀ x : N.1, b.1 (x : Ω) = (b.1.comap (algebraMap N.1 Ω)) x := fun _ => rfl
  have hz := P.valuation_uniformizer_val cl.h_val_surjective
  have norm_nonneg_z := P.valuation_uniformizer_is_nonzero cl.h_val_surjective
  have hn : ¬P.upper_tail_sup 0 P.frame_K_of_other_place⁻¹ := by
    rw [P.iff_le_valuation (inv_ne_zero norm_nonneg_z), P.valuation_inv_negates cl.valuation_log_index_multiplicative_height_valuation_decompositio norm_nonneg_z, hz]
    norm_num
  have hlt : 1 < b.1 (P.frame_K_of_other_place⁻¹ : N.1) := by
    by_contra h
    exact hn ((cl.valuation_ring_char L N.1 P _).mp ((place_ring_membership_iff_le_one N b _).mpr (not_lt.mp h)))
  have h := log_cubed_bound_neg_for_gt_one hlt
  rw [frame_derivative_formula, map_inv₀, ← frame_derivative_formula, valuation_inv_reduced_basis_valuation] at h
  linarith

theorem eq_eval_at_normalizer_distinguished (cl : conjecture_bundle_reduced_basis_valuation) (N : finite_intermediate_fields L t) [alg_closed_char_zero_with_transcendental_ext L N.1] (b : ring_hom_data L t) :
    b.stdBasis_x N = neg_log (b.1 (place_under N b).frame_K_of_other_place) := by
  have hpos := eval_at_normalizer_distinguished_positive cl N b
  apply IsLeast.csInf_eq
  refine ⟨⟨hpos, _, (place_under N b).frame_K_of_other_place.2, rfl⟩, ?_⟩
  rintro s ⟨hs, w, hw, rfl⟩
  have hw0 : (⟨w, hw⟩ : N.1) ≠ 0 := by
    intro h0
    have : w = 0 := congrArg Subtype.val h0
    rw [this, map_zero, valuation_zero_eq_zero_reduced_basis_valuation] at hs
    exact lt_irrefl _ hs
  have e : neg_log (b.1 w) = _ := eval_factorization_via_normalizer cl N b ⟨w, hw⟩ hw0
  rw [e] at hs ⊢
  have ho : 0 < (place_under N b).to_fin_conversion ⟨w, hw⟩ := by
    by_contra h
    have : ((place_under N b).to_fin_conversion ⟨w, hw⟩ : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp h
    nlinarith
  have h_eq_image : (1 : ℝ) ≤ (place_under N b).to_fin_conversion ⟨w, hw⟩ := by exact_mod_cast ho
  nlinarith

theorem positive_valuation_ring_and_place_properties (cl : conjecture_bundle_reduced_basis_valuation) (N : finite_intermediate_fields L t) [alg_closed_char_zero_with_transcendental_ext L N.1] (b : ring_hom_data L t) : 0 < b.stdBasis_x N := by
  rw [eq_eval_at_normalizer_distinguished cl N b]
  exact eval_at_normalizer_distinguished_positive cl N b

theorem eval_factorization_via (cl : conjecture_bundle_reduced_basis_valuation) (N : finite_intermediate_fields L t) [alg_closed_char_zero_with_transcendental_ext L N.1] (b : ring_hom_data L t) (a : N.1) :
    neg_log (b.1 a) = (place_under N b).to_fin_conversion a * b.stdBasis_x N := by
  rw [eq_eval_at_normalizer_distinguished cl N b]
  by_cases ha : a = 0
  · subst ha
    simp [valuation_alt_zero_maps_to_zero, valuation_zero_eq_zero_reduced_basis_valuation]
  · exact eval_factorization_via_normalizer cl N b a ha

theorem positivity_preserved_under_normalizer_eq (cl : conjecture_bundle_reduced_basis_valuation) (N : finite_intermediate_fields L t) [alg_closed_char_zero_with_transcendental_ext L N.1] {b b' : ring_hom_data L t}
    (h : place_under N b = place_under N b') {a : Ω} (ha : a ∈ N.1) (hp : 0 < neg_log (b.1 a)) :
    0 < neg_log (b'.1 a) := by
  have e : neg_log (b.1 a) = _ := eval_factorization_via cl N b ⟨a, ha⟩
  have e' : neg_log (b'.1 a) = _ := eval_factorization_via cl N b' ⟨a, ha⟩
  rw [← h] at e'
  have hu := positive_valuation_ring_and_place_properties cl N b
  rw [e] at hp
  rw [e']
  have ho : 0 < ((place_under N b).to_fin_conversion ⟨a, ha⟩ : ℝ) := by
    by_contra hc
    have hc' := not_lt.mp hc
    nlinarith
  exact mul_pos ho (positive_valuation_ring_and_place_properties cl N b')

theorem well_defined_on_normalizer_class (cl : conjecture_bundle_reduced_basis_valuation) (N : finite_intermediate_fields L t) [alg_closed_char_zero_with_transcendental_ext L N.1] {b b' : ring_hom_data L t}
    (h : place_under N b = place_under N b') : b.stdBasis_x N = b'.stdBasis_x N := by
  obtain ⟨w, hw, hww, kernel_nonzero⟩ : ∃ w ∈ N.1, neg_log (b.1 w) = neg_log (b'.1 w) ∧ neg_log (b.1 w) ≠ 0 := by
    rcases b.2.2 with h1 | ⟨c1, h1⟩ <;> rcases b'.2.2 with h2 | ⟨c2, h2⟩
    · exact ⟨t, carrier_contains_t N, h1.trans h2.symm, by rw [h1]; norm_num⟩
    · exfalso
      have := valuation_t_nonneg_from_shift b c2 (positivity_preserved_under_normalizer_eq cl N h.symm (val_ring_contains_t_minus_c N c2) (by rw [h2]; norm_num))
      rw [h1] at this
      norm_num at this
    · exfalso
      have := valuation_t_nonneg_from_shift b' c1 (positivity_preserved_under_normalizer_eq cl N h (val_ring_contains_t_minus_c N c1) (by rw [h1]; norm_num))
      rw [h2] at this
      norm_num at this
    · have hp := positivity_preserved_under_normalizer_eq cl N h (val_ring_contains_t_minus_c N c1) (by rw [h1]; norm_num)
      have hc := close_to_base_unique b' hp (by rw [h2]; norm_num)
      subst hc
      exact ⟨_, val_ring_contains_t_minus_c N c1, h1.trans h2.symm, by rw [h1]; norm_num⟩
  have e : neg_log (b.1 w) = _ := eval_factorization_via cl N b ⟨w, hw⟩
  have e' : neg_log (b'.1 w) = _ := eval_factorization_via cl N b' ⟨w, hw⟩
  rw [← h] at e'
  have ho : ((place_under N b).to_fin_conversion ⟨w, hw⟩ : ℝ) ≠ 0 := by
    intro h0
    rw [e, h0, zero_mul] at kernel_nonzero
    exact kernel_nonzero rfl
  exact mul_left_cancel₀ ho (e.symm.trans (hww.trans e'))

theorem equal_normalizers_imply_equivalence (cl : conjecture_bundle_reduced_basis_valuation) (N : finite_intermediate_fields L t) [alg_closed_char_zero_with_transcendental_ext L N.1] {b b' : ring_hom_data L t}
    (h : place_under N b = place_under N b') : ring_hom_data.equivalent_characters N b b' := by
  intro a ha
  by_cases h0 : a = 0
  · subst h0
    simp
  · have e : neg_log (b.1 a) = _ := eval_factorization_via cl N b ⟨a, ha⟩
    have e' : neg_log (b'.1 a) = _ := eval_factorization_via cl N b' ⟨a, ha⟩
    rw [← h, ← well_defined_on_normalizer_class cl N h] at e'
    exact injective_nnreal ((Valuation.ne_zero_iff _).mpr h0) ((Valuation.ne_zero_iff _).mpr h0) (e.trans e'.symm)

theorem equivalence_relation_implies_normalizer_eq (N : finite_intermediate_fields L t) [alg_closed_char_zero_with_transcendental_ext L N.1] {b b' : ring_hom_data L t} (h : ring_hom_data.equivalent_characters N b b') :
    place_under N b = place_under N b' :=
  valuation_subring_data_reduced_basis_valuation.divisor_eq_of_same_radical (ValuationSubring.ext _ _ fun a => by
    rw [place_ring_membership_iff_le_one, place_ring_membership_iff_le_one, h a a.2])

end valuation_ring_and_place_properties

open valuation_ring_and_place_properties in
theorem main_result_prop_j_k_l : prop_j_k_l := by
  intro cl hE L Ω _ _ _ t hb N
  have := valuation_ring_is_intermediate cl hb N
  refine ⟨this, place_under N, ?_, fun b b' => ⟨equal_normalizers_imply_equivalence cl N, equivalence_relation_implies_normalizer_eq N⟩, eval_factorization_via cl N⟩
  intro P
  obtain ⟨b, h_poly_eval⟩ := hE L Ω t hb N P
  exact ⟨b, valuation_subring_data_reduced_basis_valuation.divisor_eq_of_same_radical (ValuationSubring.ext _ _ fun a => (place_ring_membership_iff_le_one N b a).trans (h_poly_eval a))⟩

end bounded_height_framework.reduced_basis_valuation
