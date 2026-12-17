module
public import Proofs.height_ring_hom_invariance
public import Proofs.elliptic_integral_point_bound
public import Proofs.number_field_height_approx

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.Integral
open NumberField Height Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_3.matrix_filtration_data valuation_height_bounds_3.heights_valuations_kahler

private theorem card_bound_for_solution_set (filtration_shift_parameters : height_properties_and_invariance) (h_point_height : point_height_inequality)
    (sum : small_height_point_existence) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (facts : discriminant_and_height_bound G) (fibre : degree_constrained_height_bound G)
    {F : Type} [Field F] [NumberField F] (a b c : F) (H : ℕ) (hc : c ≠ 0) (h_card_mul_le : ht c ≤ H)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (s : Finset (F × F))
    (hs : ∀ p ∈ s, p ∈ elliptic_curve_integral_points a b c ∧ p.1 * p.2 ≠ 0) :
    s.card ≤ finrank ℚ F * (integral_bound_function G (finrank ℚ F) H + 1) := by
  obtain ⟨cover_data_lift_frame_transfer, h_module_ext, hh⟩ := id filtration_shift_parameters
  set d := finrank ℚ F with hd
  set L := integral_bound_function G d H with hL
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
  have hnn : ∀ z : F, 0 ≤ ht z := fun z => div_nonneg (zero_le_logHeight₁ z) (Nat.cast_nonneg _)
  have height_bounds_all : ∀ W, normalized_log_height_integral_point_heights a b (P ⟨0, hn⟩).1 ≤ W → ht a' + ht b' ≤ 100 * (1 + W) := by
    intro W hW
    calc ht a' + ht b' ≤ 100 * (1 + normalized_log_height_integral_point_heights a b (P ⟨0, hn⟩).1) :=
          (h_point_height F a b _ _ (h_poly_decomp_2 ⟨0, hn⟩) hΔ).2
      _ ≤ 100 * (1 + W) := by linarith
  have h_height_bound_16 : ∀ i W, normalized_log_height_integral_point_heights a b (P ⟨0, hn⟩).1 ≤ W → normalized_log_height_integral_point_heights a b (P i).1 ≤ W →
      ht (Q i).1 + ht (Q i).2 ≤ 10100 * (1 + W) := by
    intro i W h0 hi
    have h := (h_point_height F a' b' _ _ (h_comap_eq_4 i) delta_ne_zero_3).1
    rw [h_lies_over] at h
    have hm := height_bounds_all W h0
    linarith
  let S : ℕ → Set F := fun i => {a', b', c} ∪ {z | ∃ j : Fin s.card, j.val < i ∧ (z = (Q j).1 ∨ z = (Q j).2)}
  let power_bound_property : ℕ → IntermediateField ℚ F := fun i => IntermediateField.adjoin ℚ (S i)
  have hmono : Monotone power_bound_property := by
    intro i i' hii'
    apply IntermediateField.adjoin.mono
    rintro z (hz | ⟨j, hj, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨j, lt_of_lt_of_le hj hii', hz⟩
  obtain ⟨j, hj, h_intersection_eq⟩ := tower_periodicity power_bound_property hmono (L + 1)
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
  have b_in_adjoin : b' ∈ K :=
    IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have h_alg_map_in_e : c ∈ K :=
    IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  let k_le_pred_submodule : K := ⟨a', h_mem_adjoin_3⟩
  let witt_frobenius_correction_poly : K := ⟨b', b_in_adjoin⟩
  let large_bound_formula : K := ⟨c, h_alg_map_in_e⟩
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
  set W := normalized_log_height_integral_point_heights a b (P (idx 0)).1 with h_weight_def
  have h_w_nonneg : 0 ≤ W := (hh F a b _ _ (h_poly_decomp_2 (idx 0)) hΔ).1
  have h_height_le_w : normalized_log_height_integral_point_heights a b (P ⟨0, hn⟩).1 ≤ W := h_subset_span _ _ (by simp [Fin.le_def, idx])
  have h_all_heights_le : ∀ k, W ≤ normalized_log_height_integral_point_heights a b (P (idx k)).1 := fun k => h_subset_span _ _ (by simp [Fin.le_def, idx])
  have weighted_sum_bound_sieve_approximation_implications : ∀ z : K, ht z = ht (z : F) := fun z => (ht_invariant_under_ring_hom_general filtration_shift_parameters (algebraMap K F) z).symm
  have hm := height_bounds_all W h_height_le_w
  have hab : ht k_le_pred_submodule + ht witt_frobenius_correction_poly ≤ 10100 * (1 + W) := by
    rw [weighted_sum_bound_sieve_approximation_implications, weighted_sum_bound_sieve_approximation_implications]
    change ht a' + ht b' ≤ _
    linarith
  have h_delta_ne_zero : 4 * k_le_pred_submodule ^ 3 + 27 * witt_frobenius_correction_poly ^ 2 ≠ 0 := by
    intro h
    apply delta_ne_zero_3
    have hnum (m : ℕ) [m.AtLeastTwo] : ((OfNat.ofNat m : K) : F) = OfNat.ofNat m :=
      map_ofNat (algebraMap K F) m
    have h' := congrArg (fun z : K => (z : F)) h
    push_cast at h'
    rw [hnum, hnum] at h'
    exact h'
  have c_ne_zero_2 : large_bound_formula ≠ 0 := fun h => hc (congrArg Subtype.val h)
  have large_bound_le_h : ht large_bound_formula ≤ H := by rw [weighted_sum_bound_sieve_approximation_implications]; exact h_card_mul_le
  have key := elliptic_curve_integral_point_bound h_point_height sum hG facts fibre d H k_le_pred_submodule witt_frobenius_correction_poly large_bound_formula (((↑) : K → F) ⁻¹' S i₀)
    (Set.range pt) W (Submodule.finrank_le K.toSubalgebra.toSubmodule) c_ne_zero_2 large_bound_le_h h_delta_ne_zero
    (adjoin_coe_preimage_eq_top (S i₀)) h_w_nonneg ?_ hab ?_
  · rw [hinj.encard_range] at key
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at key
    norm_cast at key
    omega
  ·
    intro z hz
    rw [weighted_sum_bound_sieve_approximation_implications]
    have h_alg_indep_apply : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    rcases hz with hz | ⟨i, hi, hz | hz⟩
    · rcases hz with hz | hz | hz <;> rw [hz]
      · linarith [hnn b']
      · linarith [hnn a']
      · linarith
    · have hq := h_height_bound_16 i W h_height_le_w (h_subset_span _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [hnn (Q i).2]
    · have hq := h_height_bound_16 i W h_height_le_w (h_subset_span _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [hnn (Q i).1]
  ·
    rintro _ ⟨k, rfl⟩
    have h_nullstellensatz_eq : (pt k).2 ^ 2 = (pt k).1 ^ 3 + k_le_pred_submodule * (pt k).1 + witt_frobenius_correction_poly := by
      apply Subtype.ext
      simpa [pt, k_le_pred_submodule, witt_frobenius_correction_poly] using h_comap_eq_4 (idx k)
    refine ⟨h_nullstellensatz_eq, ?_, fun w reduction_coordinate_height_dichotomy h_aeval_eq_submodule ha hb h_delta_exp_bound => ?_⟩
    · have hw := (hh K k_le_pred_submodule witt_frobenius_correction_poly _ _ h_nullstellensatz_eq h_delta_ne_zero).2.2.2.2 F (algebraMap K F)
      rw [← hw]
      change W ≤ normalized_log_height_integral_point_heights a' b' (Q (idx k)).1
      rw [h_lies_over]
      exact h_all_heights_le k
    · exact integral_point_valuation_bound K (hs _ (hPs (idx k))).1.2 (a' := k_le_pred_submodule) (b' := witt_frobenius_correction_poly) (c' := large_bound_formula)
        (x' := (pt k).1) rfl rfl rfl rfl w reduction_coordinate_height_dichotomy h_aeval_eq_submodule ha hb h_delta_exp_bound

theorem integral_points_transfer_lifting : lift_field_integral_points_transfer := by
  intro filtration_shift_parameters h_point_height sum G G' hGG' facts fibre F _ _ a b c H hc h_card_mul_le hΔ
  set L := integral_bound_function G (finrank ℚ F) H with hL
  have hsub : elliptic_curve_integral_points a b c ⊆ {p ∈ elliptic_curve_integral_points a b c | p.1 * p.2 ≠ 0} ∪
      {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0} := by
    intro p hp
    by_cases h : p.1 * p.2 = 0
    · exact Or.inr ⟨hp.1, h⟩
    · exact Or.inl ⟨hp, h⟩
  have log_bound : {p ∈ elliptic_curve_integral_points a b c | p.1 * p.2 ≠ 0}.encard ≤ (finrank ℚ F * (L + 1) : ℕ) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨t, height_one_spectrum_of_maximal, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have htf : t.Finite := Set.finite_of_encard_eq_coe htc
    have hcard : htf.toFinset.card ≤ finrank ℚ F * (L + 1) := card_bound_for_solution_set filtration_shift_parameters h_point_height sum hGG'.1 facts fibre a b c H hc h_card_mul_le hΔ htf.toFinset
      (fun p hp => height_one_spectrum_of_maximal ((Set.Finite.mem_toFinset htf).mp hp))
    have he : t.encard = (htf.toFinset.card : ℕ∞) := htf.encard_eq_coe_toFinset_card
    rw [htc] at he
    norm_cast at he
    omega
  calc (elliptic_curve_integral_points a b c).encard
      ≤ ({p ∈ elliptic_curve_integral_points a b c | p.1 * p.2 ≠ 0} ∪
          {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0}).encard := Set.encard_mono hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (finrank ℚ F * (L + 1) : ℕ) + 5 := add_le_add log_bound (elliptic_curve_singular_points_bound a b)
    _ = ((finrank ℚ F * (L + 1) + 5 : ℕ) : ℕ∞) := by push_cast; ring
    _ ≤ (G' (finrank ℚ F + H) : ℕ∞) := Nat.cast_le.mpr (lift_bound_inequality_integral_point_heights hGG' _ H)

end valuation_height_bounds_3.Integral
