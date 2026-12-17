import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem loc_main_result : loc_prop_9 := by
  intro T h_alg_indep_basis hW h_cond_3 L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS E hE
  have hC := T.extended_scheme_structure_instance.def_X
  have hP := hM.pre
  have sk := T.loc.skel L S
  have full_step_window_sub := T.extended_scheme_structure_instance.form.gen_val_props L Ω F t hB X b S M hP
  have interleaved_element_construction := (h_alg_indep_basis L Ω F t hB X b S M hP 15).1
  have wr := (hW L Ω F t hB X b S M hP).1
  have en : ∀ {β}, β ∈ S.two_element_finset ↔ β ∈ S.count_in_N ∧ 0 < S.d β.1 := Finset.mem_filter
  have val_nonzero_of_map_zero : ∀ (γ : S.dependent_pair_type) (y : S.K γ.1), y ≠ 0 → γ.2.to_fin_conversion y = 0 → γ.2.val y ≠ 0 := fun γ y h0 h =>
    (γ.2.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC h0 ((γ.2.iff_le_valuation h0).mpr h.ge)).mpr h
  have key : ∀ q ∈ bounded_degree_set X b.1 15, ∀ γ : S.dependent_pair_type, ∃ u : S.K γ.1, u ≠ 0 ∧ γ.2.to_fin_conversion u = 0 ∧
      construct_germ X M 15 γ q = M.scaled_reduction X ((15 : ℕ) : ℤ) q γ.1 * S.gen γ ^ ((15 : ℕ) : ℤ) * u := by
    intro q hq γ
    obtain ⟨u, u0, u1, -, hu⟩ := (full_step_window_sub γ ((15 : ℕ) : ℤ) q).2.2.2
    have e1 := (full_step_window_sub γ ((15 : ℕ) : ℤ) q).1
    rw [zpow_natCast] at e1 hu
    exact ⟨u, u0, u1, hu (e1 ▸ ((interleaved_element_construction q).mp hq γ).2.1)⟩
  have h_zeta_norm_ne_zero : ∀ q ∈ bounded_degree_set X b.1 15, ∀ γ : S.dependent_pair_type, construct_germ X M 15 γ q ≠ 0 → M.scaled_reduction X ((15 : ℕ) : ℤ) q γ.1 ≠ 0 := by
    intro q hq γ h h0
    obtain ⟨u, -, -, e⟩ := key q hq γ
    exact h (by rw [e, h0, zero_mul, zero_mul])
  let pt : S.ι → S.dependent_pair_type := fun i => ⟨i, (S.non_ramified_polynomials_infinite hC.infinitely_many_valuations_2 i).nonempty.some⟩
  have equiv_relation_scaled_compat : ∀ i, pt i ∉ S.count_in_N := fun i => (S.non_ramified_polynomials_infinite hC.infinitely_many_valuations_2 i).nonempty.some_mem
  let Z₁ : Finset S.dependent_pair_type := S.two_element_finset ∪ (Finset.univ.filter fun i => 0 < S.d i).image pt
  have pt₁ : ∀ i, 0 < S.d i → pt i ∈ Z₁ := fun i hi =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem pt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
  have finite_reindex_prop : ∀ γ ∈ Z₁, 0 < S.d γ.1 := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h | h
    · exact (en.mp h).2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
  obtain ⟨s, hs, hs1, -⟩ := h_cond_3 L Ω F t hB hg X b S M hM hS Z₁ finite_reindex_prop
  have wr_first := (wr s hs).1
  have h_zeta_norm_ne_zero_2 : ∀ i, 0 < S.d i → M.scaled_reduction X ((15 : ℕ) : ℤ) s i ≠ 0 := fun i hi =>
    h_zeta_norm_ne_zero s wr_first (pt i) (hs1 (pt i) (pt₁ i hi)).1
  let A : ∀ i, Set (valuation_subring_data_reduced_basis_valuation L (S.K i)) := fun i =>
    {P | 0 < S.d i ∧ (P.to_fin_conversion (M.scaled_reduction X ((15 : ℕ) : ℤ) s i) ≠ 0 ∨ ((S.X i).K + S.indicator_divisor i) P ≠ 0)}
  have hA : ∀ i, (A i).Finite := by
    intro i
    by_cases hi : 0 < S.d i
    · refine ((hC.valuation_finite_support_3 L (S.K i) _ (h_zeta_norm_ne_zero_2 i hi)).union
        ((S.X i).K + S.indicator_divisor i).support.finite_toSet).subset ?_
      rintro P ⟨-, h | h⟩
      · exact Or.inl h
      · exact Or.inr (Finsupp.mem_support_iff.mpr h)
    · exact Set.finite_empty.subset fun P hP => hi hP.1
  let definable_by_bounded_degree_polynomials : Set S.dependent_pair_type := {γ | γ ∉ S.count_in_N ∧ 0 < S.d γ.1 ∧ γ.2.val (construct_germ X M 15 γ s) = 0}
  have h_coeff_bounded_3 : definable_by_bounded_degree_polynomials.Finite := by
    refine (Set.finite_iUnion fun i => (hA i).image (Sigma.mk i)).subset ?_
    rintro ⟨i, P⟩ ⟨-, hd, frame_derivative_formula⟩
    refine Set.mem_iUnion.mpr ⟨i, P, ⟨hd, ?_⟩, rfl⟩
    by_contra hc
    push Not at hc
    obtain ⟨u, u0, u1, e⟩ := key s wr_first ⟨i, P⟩
    obtain ⟨g_at_base, g1⟩ := sk.2.2.1 ⟨i, P⟩
    have poly_f := h_zeta_norm_ne_zero_2 i hd
    have h2 : (S.X i).K P + S.indicator_divisor i P = 0 := by simpa using hc.2
    have m0 : M.scaled_reduction X ((15 : ℕ) : ℤ) s i * S.gen ⟨i, P⟩ ^ ((15 : ℕ) : ℤ) ≠ 0 :=
      mul_ne_zero poly_f (zpow_ne_zero _ g_at_base)
    refine val_nonzero_of_map_zero ⟨i, P⟩ _ ?_ ?_ frame_derivative_formula
    · rw [e]
      exact mul_ne_zero m0 u0
    · rw [e, hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ P _ _ m0 u0, hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ P _ _ poly_f (zpow_ne_zero _ g_at_base),
        P.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio g_at_base]
      simp only at g1
      rw [g1, h2, u1, hc.1]
      simp
  let Z₂ : Finset S.dependent_pair_type := (S.two_element_finset \ E) ∪ h_coeff_bounded_3.toFinset
  have h_decay : ∀ γ ∈ Z₂, 0 < S.d γ.1 := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h | h
    · exact (en.mp (Finset.mem_sdiff.mp h).1).2
    · exact ((h_coeff_bounded_3.mem_toFinset).mp h).2.1
  obtain ⟨r, hr, hr1, norm_inv_two_real_le_one⟩ := h_cond_3 L Ω F t hB hg X b S M hM hS Z₂ h_decay
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < S.d i := by
    by_contra h
    push Not at h
    have h1 := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
    rw [T.loc.degree L Ω F t hB X b S M hP] at h1
    omega
  have s0 : s ≠ 0 := by
    rintro rfl
    apply (hs1 (pt i₀) (pt₁ i₀ hi₀)).1
    simp only [construct_germ, zero_mul]
    exact hM.tocompatible_valuation_axioms.red_zero_eq_zero _
  have valuation_int_part : ∀ β ∈ S.two_element_finset, ∀ y : S.K β.1, adelic_transcendence_setup β y → β.2.to_fin_conversion y = 1 := fun β hβ y h => by
    simpa [(en.mp hβ).1] using h.2
  refine ⟨s, hs, r, hr, ⟨⟨wr_first, (wr r hr).1, s0⟩, fun β hβ => ⟨(wr s hs).2 β hβ, (wr r hr).2 β hβ⟩,
    fun β hβ => ⟨?_, ?_⟩, fun β hβ h_k_exists => ⟨?_, ?_⟩, fun β hn hd => ?_⟩⟩
  · exact valuation_int_part β (hE hβ) _ (hs1 β (Finset.mem_union_left _ (hE hβ)))
  · refine norm_inv_two_real_le_one β (en.mp (hE hβ)).1 fun h => ?_
    rcases Finset.mem_union.mp h with h | h
    · exact (Finset.mem_sdiff.mp h).2 hβ
    · exact ((h_coeff_bounded_3.mem_toFinset).mp h).1 (en.mp (hE hβ)).1
  · exact valuation_int_part β hβ _ (hs1 β (Finset.mem_union_left _ hβ))
  · exact valuation_int_part β hβ _ (hr1 β (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hβ, h_k_exists⟩)))
  · by_cases frame_derivative_formula : β.2.val (construct_germ X M 15 β s) = 0
    · right
      have h := hr1 β (Finset.mem_union_right _ ((h_coeff_bounded_3.mem_toFinset).mpr ⟨hn, hd, frame_derivative_formula⟩))
      exact val_nonzero_of_map_zero β _ h.1 (by simpa [hn] using h.2)
    · exact Or.inl frame_derivative_formula

end bounded_height_framework.scheme_height_bounds.Loc
