module
public import Proofs.elliptic_curve_singular_bound
public import Proofs.tower_periodicity_lemma
public import Proofs.finite_place_extension
public import Proofs.rational_points_height_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.Integral
open NumberField Height Module Polynomial bounded_height_framework.V diophantine_approximation_height_bounds valuation_height_bounds_3.heights_valuations_kahler

theorem adjoin_coe_preimage_eq_top {F : Type} [Field F] [NumberField F] (S : Set F) :
    IntermediateField.adjoin ℚ (((↑) : IntermediateField.adjoin ℚ S → F) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
  congr 1
  ext z
  exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun hz => ⟨⟨z, IntermediateField.subset_adjoin ℚ S hz⟩, hz, rfl⟩⟩

private theorem ht_nonneg_heights_valuations_kahler_3 {F : Type} [Field F] [NumberField F] (z : F) : 0 ≤ ht z :=
  div_nonneg (zero_le_logHeight₁ z) (Nat.cast_nonneg _)

private theorem bounded_card_nonvanishing_pairs (filtration_shift_parameters : height_properties_and_invariance) (facts : number_field_height_lemmas_height_bound_conjecture_chain_3)
    (sum : ∀ d, mordell_equation_integral_points_approximation {d} fun C L => L + C) (d c : ℕ) (hc : c ≠ 0) : ∃ L : ℕ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ a b : F, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      ∀ s : Finset (F × F), (∀ p ∈ s, p ∈ elliptic_curve_integral_points a b (c : F) ∧ p.1 * p.2 ≠ 0) →
        s.card ≤ d * (L + 1) := by
  obtain ⟨cover_data_lift_frame_transfer, h_module_ext, hh⟩ := id filtration_shift_parameters
  obtain ⟨L, hL⟩ := bounded_rational_points_count filtration_shift_parameters facts sum d c hc (cover_data_lift_frame_transfer + cover_data_lift_frame_transfer ^ 2)
  refine ⟨L, fun F _ _ hd a b hΔ s hs => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨P, h_injective, hPs, monotone_injective_enum⟩ := exists_monotone_injective_enumeration (fun p : F × F => normalized_log_height_integral_point_heights a b p.1) s
  have hn : 0 < s.card := by omega
  have h_poly_decomp_2 : ∀ i, (P i).2 ^ 2 = (P i).1 ^ 3 + a * (P i).1 + b := fun i => (hs _ (hPs i)).1.1
  have h_subset_span : ∀ i j, i ≤ j → normalized_log_height_integral_point_heights a b (P i).1 ≤ normalized_log_height_integral_point_heights a b (P j).1 :=
    fun i j hij => monotone_injective_enum hij
  set u := (P ⟨0, hn⟩).1 / (P ⟨0, hn⟩).2 with h_u_exists_2
  have hu : u ≠ 0 := by
    have h0 := (hs _ (hPs ⟨0, hn⟩)).2
    exact div_ne_zero (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
  set a' := u ^ 4 * a with h_a_prime_def
  set b' := u ^ 6 * b with b_prime_def
  have delta_ne_zero_3 : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0 := by
    have : 4 * a' ^ 3 + 27 * b' ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  let Q : Fin s.card → F × F := fun i => (u ^ 2 * (P i).1, u ^ 3 * (P i).2)
  have h_comap_eq_4 : ∀ i, (Q i).2 ^ 2 = (Q i).1 ^ 3 + a' * (Q i).1 + b' := fun i => by
    simp only [Q, a', b']
    linear_combination u ^ 6 * h_poly_decomp_2 i
  have h_lies_over : ∀ i, normalized_log_height_integral_point_heights a' b' (Q i).1 = normalized_log_height_integral_point_heights a b (P i).1 := fun i =>
    (hh F a b _ _ (h_poly_decomp_2 i) hΔ).2.2.1 u hu
  have height_bounds_all : ∀ H, normalized_log_height_integral_point_heights a b (P ⟨0, hn⟩).1 ≤ H → ht a' + ht b' ≤ cover_data_lift_frame_transfer * (1 + H) := by
    intro H hH
    calc ht a' + ht b' ≤ cover_data_lift_frame_transfer * (1 + normalized_log_height_integral_point_heights a b (P ⟨0, hn⟩).1) :=
          (hh F a b _ _ (h_poly_decomp_2 ⟨0, hn⟩) hΔ).2.2.2.1
      _ ≤ cover_data_lift_frame_transfer * (1 + H) := mul_le_mul_of_nonneg_left (by linarith) h_module_ext
  have h_height_bound_16 : ∀ i H, normalized_log_height_integral_point_heights a b (P ⟨0, hn⟩).1 ≤ H → normalized_log_height_integral_point_heights a b (P i).1 ≤ H →
      ht (Q i).1 + ht (Q i).2 ≤ (cover_data_lift_frame_transfer + cover_data_lift_frame_transfer ^ 2) * (1 + H) := by
    intro i H h0 hi
    have h := (hh F a' b' _ _ (h_comap_eq_4 i) delta_ne_zero_3).2.1
    rw [h_lies_over] at h
    have hm := height_bounds_all H h0
    calc ht (Q i).1 + ht (Q i).2 ≤ cover_data_lift_frame_transfer * (1 + ht a' + ht b' + normalized_log_height_integral_point_heights a b (P i).1) := h
      _ ≤ cover_data_lift_frame_transfer * (1 + cover_data_lift_frame_transfer * (1 + H) + H) := mul_le_mul_of_nonneg_left (by linarith) h_module_ext
      _ = (cover_data_lift_frame_transfer + cover_data_lift_frame_transfer ^ 2) * (1 + H) := by ring
  let S : ℕ → Set F := fun i => {a', b'} ∪ {z | ∃ j : Fin s.card, j.val < i ∧ (z = (Q j).1 ∨ z = (Q j).2)}
  let power_bound_property : ℕ → IntermediateField ℚ F := fun i => IntermediateField.adjoin ℚ (S i)
  have hmono : Monotone power_bound_property := by
    intro i i' hii'
    apply IntermediateField.adjoin.mono
    rintro z (hz | ⟨j, hj, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨j, lt_of_lt_of_le hj hii', hz⟩
  obtain ⟨j, hj, h_intersection_eq⟩ := tower_periodicity power_bound_property hmono (L + 1)
  rw [hd] at hj
  have h2 : j * (L + 1) + L + 1 = (j + 1) * (L + 1) := by ring
  have h1 : (j + 1) * (L + 1) ≤ d * (L + 1) := Nat.mul_le_mul_right _ hj
  set i₀ := j * (L + 1) with i0_def
  have hi₀ : i₀ + L < s.card := by omega
  set K := power_bound_property i₀ with h_k_def
  have h_homogeneous_aeval : ∀ i : Fin s.card, i.val ≤ i₀ + L → (Q i).1 ∈ K ∧ (Q i).2 ∈ K := by
    intro i hi
    have hlt : i.val < (j + 1) * (L + 1) := by omega
    have hm : (Q i).1 ∈ power_bound_property ((j + 1) * (L + 1)) ∧ (Q i).2 ∈ power_bound_property ((j + 1) * (L + 1)) :=
      ⟨IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, hlt, Or.inl rfl⟩),
        IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, hlt, Or.inr rfl⟩)⟩
    rw [← h_intersection_eq] at hm
    exact hm
  have h_mem_adjoin_3 : a' ∈ K := IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert _ _))
  have b_in_adjoin : b' ∈ K := IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert_of_mem _ rfl))
  let k_le_pred_submodule : K := ⟨a', h_mem_adjoin_3⟩
  let witt_frobenius_correction_poly : K := ⟨b', b_in_adjoin⟩
  let idx : Fin (L + 1) → Fin s.card := fun k => ⟨i₀ + k.val, by have := k.isLt; omega⟩
  have hidx : ∀ k, (idx k).val ≤ i₀ + L := fun k => by have := k.isLt; simp only [idx]; omega
  let pt : Fin (L + 1) → K × K := fun k =>
    (⟨(Q (idx k)).1, (h_homogeneous_aeval _ (hidx k)).1⟩, ⟨(Q (idx k)).2, (h_homogeneous_aeval _ (hidx k)).2⟩)
  have hinj : Function.Injective pt := by
    intro k k' h
    simp only [pt, Prod.mk.injEq, Subtype.mk.injEq, Q] at h
    have e1 : (P (idx k)).1 = (P (idx k')).1 := mul_left_cancel₀ (pow_ne_zero 2 hu) h.1
    have e2 : (P (idx k)).2 = (P (idx k')).2 := mul_left_cancel₀ (pow_ne_zero 3 hu) h.2
    have := congrArg Fin.val (h_injective (Prod.ext e1 e2))
    simp only [idx] at this
    exact Fin.ext (by omega)
  set H := normalized_log_height_integral_point_heights a b (P (idx 0)).1 with h_normalized_height
  have height_integral_bound : normalized_log_height_integral_point_heights a b (P ⟨0, hn⟩).1 ≤ H := h_subset_span _ _ (by simp [Fin.le_def, idx])
  have height_upper_bound : ∀ k, H ≤ normalized_log_height_integral_point_heights a b (P (idx k)).1 := fun k => h_subset_span _ _ (by simp [Fin.le_def, idx])
  have weighted_sum_bound_sieve_approximation_implications : ∀ z : K, ht z = ht (z : F) := fun z => (facts.2.2 K F (algebraMap K F) z).symm
  have hab : ht k_le_pred_submodule + ht witt_frobenius_correction_poly ≤ (cover_data_lift_frame_transfer + cover_data_lift_frame_transfer ^ 2) * (1 + H) := by
    rw [weighted_sum_bound_sieve_approximation_implications, weighted_sum_bound_sieve_approximation_implications]
    have := height_bounds_all H height_integral_bound
    nlinarith [sq_nonneg cover_data_lift_frame_transfer, ht_nonneg_heights_valuations_kahler_3 (F := F) a', (hh F a b _ _ (h_poly_decomp_2 (idx 0)) hΔ).1]
  have h_delta_ne_zero : 4 * k_le_pred_submodule ^ 3 + 27 * witt_frobenius_correction_poly ^ 2 ≠ 0 := by
    intro h
    apply delta_ne_zero_3
    have hnum (m : ℕ) [m.AtLeastTwo] : ((OfNat.ofNat m : K) : F) = OfNat.ofNat m :=
      map_ofNat (algebraMap K F) m
    have h' := congrArg (fun z : K => (z : F)) h
    push_cast at h'
    rw [hnum, hnum] at h'
    exact h'
  have key := hL K k_le_pred_submodule witt_frobenius_correction_poly (((↑) : K → F) ⁻¹' S i₀) (Set.range pt) H
    (hd ▸ Submodule.finrank_le K.toSubalgebra.toSubmodule) h_delta_ne_zero (adjoin_coe_preimage_eq_top (S i₀))
    (hh F a b _ _ (h_poly_decomp_2 (idx 0)) hΔ).1 ?_ hab ?_
  · rw [hinj.encard_range] at key
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at key
    norm_cast at key
    omega
  ·
    intro z hz
    rw [weighted_sum_bound_sieve_approximation_implications]
    rcases hz with hz | ⟨i, hi, hz | hz⟩
    · have hm := height_bounds_all H height_integral_bound
      have h_alg_indep_apply := (hh F a b _ _ (h_poly_decomp_2 (idx 0)) hΔ).1
      rcases hz with hz | hz <;> rw [hz] <;>
        nlinarith [sq_nonneg cover_data_lift_frame_transfer, ht_nonneg_heights_valuations_kahler_3 a', ht_nonneg_heights_valuations_kahler_3 b']
    · have hq := h_height_bound_16 i H height_integral_bound (h_subset_span _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [ht_nonneg_heights_valuations_kahler_3 (Q i).2]
    · have hq := h_height_bound_16 i H height_integral_bound (h_subset_span _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [ht_nonneg_heights_valuations_kahler_3 (Q i).1]
  ·
    rintro _ ⟨k, rfl⟩
    have h_nullstellensatz_eq : (pt k).2 ^ 2 = (pt k).1 ^ 3 + k_le_pred_submodule * (pt k).1 + witt_frobenius_correction_poly := by
      apply Subtype.ext
      simpa [pt, k_le_pred_submodule, witt_frobenius_correction_poly] using h_comap_eq_4 (idx k)
    refine ⟨h_nullstellensatz_eq, ?_, fun w reduction_coordinate_height_dichotomy h_aeval_eq_submodule ha hb h_delta_exp_bound => ?_⟩
    · have hw := (hh K k_le_pred_submodule witt_frobenius_correction_poly _ _ h_nullstellensatz_eq h_delta_ne_zero).2.2.2.2 F (algebraMap K F)
      rw [← hw]
      change H ≤ normalized_log_height_integral_point_heights a' b' (Q (idx k)).1
      rw [h_lies_over]
      exact height_upper_bound k
    · exact integral_point_valuation_bound K (hs _ (hPs (idx k))).1.2 (a' := k_le_pred_submodule) (b' := witt_frobenius_correction_poly) (x' := (pt k).1)
        rfl rfl (by simp) rfl w reduction_coordinate_height_dichotomy h_aeval_eq_submodule ha hb h_delta_exp_bound

theorem degreewise_approximation_implies_property_conclusion : degreewise_approximation_implies_property := by
  intro filtration_shift_parameters facts sum d c hc
  obtain ⟨L, hL⟩ := bounded_card_nonvanishing_pairs filtration_shift_parameters facts sum d c hc
  refine ⟨d * (L + 1) + 5, fun F _ _ hd a b hΔ => ?_⟩
  have hsub : elliptic_curve_integral_points a b (c : F) ⊆ {p ∈ elliptic_curve_integral_points a b (c : F) | p.1 * p.2 ≠ 0} ∪
      {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0} := by
    intro p hp
    by_cases h : p.1 * p.2 = 0
    · exact Or.inr ⟨hp.1, h⟩
    · exact Or.inl ⟨hp, h⟩
  have log_bound : {p ∈ elliptic_curve_integral_points a b (c : F) | p.1 * p.2 ≠ 0}.encard ≤ (d * (L + 1) : ℕ) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨t, height_one_spectrum_of_maximal, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have htf : t.Finite := Set.finite_of_encard_eq_coe htc
    have hcard := hL F hd a b hΔ htf.toFinset (fun p hp => height_one_spectrum_of_maximal ((Set.Finite.mem_toFinset htf).mp hp))
    have he : t.encard = (htf.toFinset.card : ℕ∞) := htf.encard_eq_coe_toFinset_card
    rw [htc] at he
    norm_cast at he
    omega
  calc (elliptic_curve_integral_points a b (c : F)).encard
      ≤ ({p ∈ elliptic_curve_integral_points a b (c : F) | p.1 * p.2 ≠ 0} ∪
          {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0}).encard := Set.encard_mono hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (d * (L + 1) : ℕ) + 5 := add_le_add log_bound (elliptic_curve_singular_points_bound a b)
    _ = ((d * (L + 1) + 5 : ℕ) : ℕ∞) := by push_cast; ring

end valuation_height_bounds_3.Integral
