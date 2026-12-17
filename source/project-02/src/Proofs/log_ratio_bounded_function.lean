import Proofs.nonarch_valuation_classes

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.binary_tree

open Filter

namespace log_valuation_ratio_properties

variable {K : Type} [Field K] {A : Subfield K}

theorem congruence_log_ratio_integrability {f g : valuation_data_valuation_norm_height_bounds K → ℝ} (hf : is_log_ratio_of_suprema A f) (hfg : ∀ᶠ τ in gen K, f τ = g τ) : is_log_ratio_of_suprema A g := by
  obtain ⟨S, T, hSA, h_mem_4, hS, hT, hf⟩ := hf
  refine ⟨S, T, hSA, h_mem_4, hS, hT, ?_⟩
  filter_upwards [hf, hfg] with τ h1 h2
  rw [← h2, h1]

theorem zero_satisfies_bounded : is_log_ratio_of_suprema A fun _ => 0 :=
  ⟨{1}, {1}, by simp, by simp, ⟨1, by simp, one_ne_zero⟩,
    ⟨1, by simp, one_ne_zero⟩, Eventually.of_forall fun τ => by simp⟩

theorem log_preserves_property (hS : finite_set_valuation_properties_valuation_norm_height_bounds_3) {f : valuation_data_valuation_norm_height_bounds K → ℝ} (hf : grid_index_type A f) : is_log_ratio_of_suprema A fun τ => Real.log (f τ) := by
  obtain ⟨S, T, hSA, h_mem_4, ⟨t, ht, height_of_finite_family_nonneg⟩, hf⟩ := hf
  by_cases hs : ∃ s ∈ S, s ≠ 0
  · refine ⟨S, T, hSA, h_mem_4, hs, ⟨t, ht, height_of_finite_family_nonneg⟩, ?_⟩
    filter_upwards [(hS K S T).2, (hS K T S).2, hf] with τ h1 h2 h3
    rw [h3, Real.log_div (h1.2.mpr hs).ne' (h2.2.mpr ⟨t, ht, height_of_finite_family_nonneg⟩).ne']
  · refine congruence_log_ratio_integrability zero_satisfies_bounded ?_
    filter_upwards [(hS K S T).2, hf] with τ h1 h2
    have h0 : τ.sup_2 S = 0 := le_antisymm (not_lt.mp fun h => hs (h1.2.mp h)) ((hS K S T).1 τ).1
    rw [h2, h0, zero_div, Real.log_zero]

theorem bounded_implies_log_representation (hS : finite_set_valuation_properties_valuation_norm_height_bounds_3) {f : valuation_data_valuation_norm_height_bounds K → ℝ} (hf : is_log_ratio_of_suprema A f) :
    ∃ g, grid_index_type A g ∧ ∀ᶠ τ in gen K, 0 < g τ ∧ f τ = Real.log (g τ) := by
  obtain ⟨S, T, hSA, h_mem_4, ⟨s, hs, hs0⟩, ⟨t, ht, height_of_finite_family_nonneg⟩, hf⟩ := hf
  refine ⟨fun τ => τ.sup_2 S / τ.sup_2 T, ⟨S, T, hSA, h_mem_4, ⟨t, ht, height_of_finite_family_nonneg⟩, Eventually.of_forall fun _ => rfl⟩, ?_⟩
  filter_upwards [(hS K S T).2, (hS K T S).2, hf] with τ h1 h2 h3
  have p1 : 0 < τ.sup_2 S := h1.2.mpr ⟨s, hs, hs0⟩
  have p2 : 0 < τ.sup_2 T := h2.2.mpr ⟨t, ht, height_of_finite_family_nonneg⟩
  exact ⟨div_pos p1 p2, by rw [h3, Real.log_div p1.ne' p2.ne']⟩

theorem log_of_positive_type_is_bounded (hS : finite_set_valuation_properties_valuation_norm_height_bounds_3) {f g : valuation_data_valuation_norm_height_bounds K → ℝ} (hg : grid_index_type A g)
    (h : ∀ᶠ τ in gen K, f τ = Real.log (g τ)) : is_log_ratio_of_suprema A f :=
  congruence_log_ratio_integrability (log_preserves_property hS hg) (h.mono fun _ h => h.symm)

theorem log_max_eq_max_log_log_ratio_integrability {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log (max x y) = max (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hx h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hy h)]

theorem log_min_eq_min_log_log_valuation_ratio_properties {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log (min x y) = min (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (Real.log_le_log hx h)]
  · rw [min_eq_right h, min_eq_right (Real.log_le_log hy h)]

theorem log_iInf_eq_iInf_log_log_valuation_ratio_properties {ι : Type} [Finite ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    Real.log (⨅ i, x i) = ⨅ i, Real.log (x i) := by
  cases isEmpty_or_nonempty ι
  · simp
  · obtain ⟨i, hi⟩ := Finite.exists_min x
    have e1 : ⨅ j, x j = x i := le_antisymm (ciInf_le (Set.finite_range x).bddBelow i) (le_ciInf hi)
    have e2 : ⨅ j, Real.log (x j) = Real.log (x i) :=
      le_antisymm (ciInf_le (Set.finite_range _).bddBelow i)
        (le_ciInf fun j => Real.log_le_log (hx i) (hi j))
    rw [e1, e2]

theorem scalar_mult_preserves_property_log_valuation_ratio_properties (hS : finite_set_valuation_properties_valuation_norm_height_bounds_3) (hM : multiplicative_valuation_class A) {f : valuation_data_valuation_norm_height_bounds K → ℝ} (hf : is_log_ratio_of_suprema A f) (n : ℕ) :
    is_log_ratio_of_suprema A fun τ => (n : ℝ) * f τ := by
  obtain ⟨g, hg, hgf⟩ := bounded_implies_log_representation hS hf
  refine log_of_positive_type_is_bounded hS (hM.pow g n hg) ?_
  filter_upwards [hgf] with τ h
  rw [h.2, Real.log_pow]

end log_valuation_ratio_properties

open log_valuation_ratio_properties in
theorem valuation_properties_imply_log_valuations : statement_e_implies_f_implies_g_valuation_norm_height_bounds := by
  intro hS hM K _ A
  have hM := hM K A
  have neg : ∀ f, is_log_ratio_of_suprema A f → is_log_ratio_of_suprema A fun τ => -f τ := fun f hf => by
    obtain ⟨g, hg, hgf⟩ := bounded_implies_log_representation hS hf
    refine log_of_positive_type_is_bounded hS (hM.inv g hg) ?_
    filter_upwards [hgf] with τ h
    rw [h.2, Real.log_inv]
  refine ⟨fun f g hf hfg => congruence_log_ratio_integrability hf hfg, fun f hf => log_preserves_property hS hf, zero_satisfies_bounded, ?_, neg, ?_, ?_, ?_, ?_⟩
  · intro f f' hf hf'
    obtain ⟨g, hg, hgf⟩ := bounded_implies_log_representation hS hf
    obtain ⟨g', hg', product_le_total_sum⟩ := bounded_implies_log_representation hS hf'
    refine log_of_positive_type_is_bounded hS (hM.mul g g' hg hg') ?_
    filter_upwards [hgf, product_le_total_sum] with τ h h'
    rw [h.2, h'.2, Real.log_mul h.1.ne' h'.1.ne']
  · intro f n hf
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · exact congruence_log_ratio_integrability (scalar_mult_preserves_property_log_valuation_ratio_properties hS hM hf m) (Eventually.of_forall fun τ => by push_cast; rfl)
    · exact congruence_log_ratio_integrability (neg _ (scalar_mult_preserves_property_log_valuation_ratio_properties hS hM hf m)) (Eventually.of_forall fun τ => by push_cast; ring)
  · intro f f' hf hf'
    obtain ⟨g, hg, hgf⟩ := bounded_implies_log_representation hS hf
    obtain ⟨g', hg', product_le_total_sum⟩ := bounded_implies_log_representation hS hf'
    refine log_of_positive_type_is_bounded hS (hM.max g g' hg hg') ?_
    filter_upwards [hgf, product_le_total_sum] with τ h h'
    rw [h.2, h'.2, log_max_eq_max_log_log_ratio_integrability h.1 h'.1]
  · intro f f' hf hf'
    obtain ⟨g, hg, hgf⟩ := bounded_implies_log_representation hS hf
    obtain ⟨g', hg', product_le_total_sum⟩ := bounded_implies_log_representation hS hf'
    refine log_of_positive_type_is_bounded hS (hM.min g g' hg hg') ?_
    filter_upwards [hgf, product_le_total_sum] with τ h h'
    rw [h.2, h'.2, log_min_eq_min_log_log_valuation_ratio_properties h.1 h'.1]
  · intro ι _ f hf
    choose g hg hgf using fun i => bounded_implies_log_representation hS (hf i)
    refine log_of_positive_type_is_bounded hS (hM.inf ι g hg) ?_
    filter_upwards [eventually_all.mpr hgf] with τ h
    rw [log_iInf_eq_iInf_log_log_valuation_ratio_properties fun i => (h i).1]
    exact iInf_congr fun i => (h i).2

end bounded_height_framework.scheme_height_bounds.binary_tree
