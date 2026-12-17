module
public import Proofs.artin_hasse_witt_vectors

public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2

variable {ι L : Type} [Field L] (v : AbsoluteValue L ℝ) {a : ι → L}

private theorem exists_max_valuation_difference (ha : Function.Injective a) {T : Finset ι} (hT : 2 ≤ T.card) :
    ∃ i₀ ∈ T, ∃ j₀ ∈ T, ∃ D, 0 < D ∧ v (a j₀ - a i₀) = D ∧
      ∀ m ∈ T, ∀ m' ∈ T, v (a m - a m') ≤ D := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hT
  obtain ⟨⟨i₀, j₀⟩, hp, hmax⟩ := (T ×ˢ T).exists_max_image (fun p => v (a p.2 - a p.1))
    ⟨(x, y), Finset.mk_mem_product hx hy⟩
  rw [Finset.mem_product] at hp
  refine ⟨i₀, hp.1, j₀, hp.2, _, ?_, rfl,
    fun m hm m' hm' => hmax (m', m) (Finset.mk_mem_product hm' hm)⟩
  exact (v.pos (sub_ne_zero.2 (ha.ne hxy.symm))).trans_le
    (hmax (x, y) (Finset.mk_mem_product hx hy))

variable [DecidableEq ι]

private theorem nonarchimedean_valuation_property (ha : Function.Injective a) (boolean_component_weight : IsNonarchimedean v) :
    ultrametric_partition_property v a 1 := by
  intro T hT
  obtain ⟨i₀, hi₀, j₀, sieve_bound, D, hD, h_val_diff, hmax⟩ := exists_max_valuation_difference v ha hT
  refine ⟨T.filter (fun l => v (a l - a i₀) < D), Finset.filter_subset _ _,
    ⟨i₀, by simp [hi₀, hD]⟩, ⟨j₀, by simp [sieve_bound, h_val_diff]⟩, ?_⟩
  intro l hl l' hl' m hm m' hm'
  simp only [Finset.mem_filter, Finset.mem_sdiff, not_and, not_lt] at hl hl'
  rw [one_mul, v.map_sub (a l)]
  refine (hmax m hm m' hm').trans (not_lt.1 fun hlt => ?_)
  have h := boolean_component_weight (a l' - a l) (a l - a i₀)
  rw [sub_add_sub_cancel] at h
  exact ((hl'.2 hl'.1).trans h).not_gt (sup_lt_iff.2 ⟨hlt, hl.2⟩)

private theorem injective_implies [Fintype ι] (ha : Function.Injective a) :
    ultrametric_partition_property v a (Fintype.card ι) := by
  intro T hT
  obtain ⟨i₀, hi₀, j₀, sieve_bound, D, hD, h_val_diff, hmax⟩ := exists_max_valuation_difference v ha hT
  have hn : (0 : ℝ) < T.card := by exact_mod_cast (by omega : 0 < T.card)
  have hlt : ∀ k : ℕ, k < T.card → (k : ℝ) * D / T.card < D := fun k hk => by
    rw [div_lt_iff₀ hn, mul_comm D]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hk) hD
  have sieve_nonzero_cond : ∃ m < T.card - 1, ∀ l ∈ T, v (a l - a i₀) ≤ m * D / T.card ∨
      (m + 1) * D / T.card < v (a l - a i₀) := by
    by_contra! h
    have : Nonempty ι := ⟨i₀⟩
    choose! g h_cutoff_estimate h_chosen_witness_2 choose_g_fun using h
    have hmaps : Set.MapsTo g (Finset.range (T.card - 1)) ((T.erase i₀).erase j₀) := by
      intro k hk
      rw [Finset.coe_range, Set.mem_Iio] at hk
      refine Finset.mem_erase.2 ⟨fun he => ?_, Finset.mem_erase.2 ⟨fun he => ?_, h_cutoff_estimate k hk⟩⟩
      · have := choose_g_fun k hk
        rw [he, h_val_diff] at this
        exact this.not_gt (by exact_mod_cast hlt (k + 1) (by omega))
      · have := h_chosen_witness_2 k hk
        rw [he, sub_self, map_zero] at this
        exact this.not_ge (div_nonneg (mul_nonneg k.cast_nonneg hD.le) hn.le)
    have h_neq_2 : j₀ ≠ i₀ := fun he =>
      hD.ne' (by rw [← h_val_diff, he, sub_self, map_zero])
    have hcard : ((T.erase i₀).erase j₀).card < (Finset.range (T.card - 1)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h_neq_2, sieve_bound⟩),
        Finset.card_erase_of_mem hi₀, Finset.card_range]
      omega
    obtain ⟨x, hx, y, hy, hxy, h_ne_map_eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    rw [Finset.mem_range] at hx hy
    have reduced_matrix_construction : ∀ x y, x < y → y < T.card - 1 → g x ≠ g y := fun x y hxy hy he => by
      have h1 := choose_g_fun x (by omega)
      have h2 := h_chosen_witness_2 y hy
      rw [← he] at h2
      have h3 : ((x : ℝ) + 1) * D / T.card ≤ y * D / T.card :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.succ_le_of_lt hxy) hD.le) hn.le
      linarith
    rcases hxy.lt_or_gt with h | h
    · exact reduced_matrix_construction x y h hy h_ne_map_eq
    · exact reduced_matrix_construction y x h hx h_ne_map_eq.symm
  obtain ⟨m, hm, sieve_nonzero_cond⟩ := sieve_nonzero_cond
  refine ⟨T.filter (fun l => v (a l - a i₀) ≤ m * D / T.card), Finset.filter_subset _ _,
    ⟨i₀, by simpa [hi₀] using div_nonneg (mul_nonneg m.cast_nonneg hD.le) hn.le⟩,
    ⟨j₀, by simpa [sieve_bound, h_val_diff] using hlt m (by omega)⟩, ?_⟩
  intro l hl l' hl' k hk k' hk'
  simp only [Finset.mem_filter, Finset.mem_sdiff, not_and, not_le] at hl hl'
  have h_integrable_4 := (sieve_nonzero_cond l' hl'.1).resolve_left (not_le.2 (hl'.2 hl'.1))
  have distance_triangle_ineq := v.sub_le (a l') (a l) (a i₀)
  have hsplit : ((m : ℝ) + 1) * D / T.card = m * D / T.card + D / T.card := by ring
  have box_extension_bound : D < v (a l - a l') * T.card := by
    rw [← div_lt_iff₀ hn, v.map_sub]
    linarith [hl.2]
  have triple_sum_card_le : (T.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast T.card_le_univ
  nlinarith [hmax k hk k' hk', v.nonneg (a l - a l')]

theorem absolute_value_separation_polynomial_filtration_monotone_multiplicative_group_3 : absolute_value_separation_polynomial_filtration_monotone_multiplicative_group_2 := by
  intro ι _ _ L _ v a ha
  exact ⟨injective_implies v ha, nonarchimedean_valuation_property v ha⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2
