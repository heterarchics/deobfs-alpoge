import Proofs.valuation_extension_lift

namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V WithZero
open scoped LaurentSeries

namespace hahn_series_poly_valuation

theorem hahn_series_algebra_map_is_constant {S R : Type} [Field S] [Field R] [Algebra S R] (x : S) :
    algebraMap S R⸨X⸩ x = HahnSeries.C (algebraMap S R x) := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C, PowerSeries.algebraMap_apply]

section
variable {E K : Type} [Field E] [Field K] (σ : E →+* K)

theorem exists_map_indexed : ∃ ρ : E⸨X⸩ →+* K⸨X⸩, ∀ f n, (ρ f).coeff n = σ (f.coeff n) :=
  ⟨{ toFun f := f.map σ
     map_one' := HahnSeries.map_one σ.toMonoidWithZeroHom
     map_mul' _ _ := HahnSeries.map_mul σ.toNonUnitalRingHom
     map_zero' := HahnSeries.map_zero σ.toZeroHom
     map_add' _ _ := HahnSeries.map_add σ.toAddMonoidHom }, fun _ _ => rfl⟩

theorem hahn_order_preserved {f : E⸨X⸩} {g : K⸨X⸩} (h : ∀ n, g.coeff n = σ (f.coeff n)) : f.order = g.order := by
  by_cases pair_zero_eq_encode_decode_state : f = 0
  · have : g = 0 := by ext n; simp [h, pair_zero_eq_encode_decode_state]
    simp [pair_zero_eq_encode_decode_state, this]
  have p : g.coeff f.order ≠ 0 := by rw [h, map_ne_zero]; exact mt HahnSeries.coeff_order_eq_zero.1 pair_zero_eq_encode_decode_state
  have g_at_base : g ≠ 0 := fun e => p (by simp [e])
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) (HahnSeries.order_le_of_coeff_ne_zero p)
  rw [← map_ne_zero σ, ← h]
  exact mt HahnSeries.coeff_order_eq_zero.1 g_at_base

theorem hahn_coeff_surjective {g : K⸨X⸩} (h : ∀ n, g.coeff n ∈ σ.fieldRange) : ∃ f : E⸨X⸩, ∀ n, σ (f.coeff n) = g.coeff n := by
  choose c hc using h
  refine ⟨⟨c, g.isPWO_support.mono fun n m e => m (σ.injective ?_)⟩, hc⟩
  exact (hc n).trans (e.trans (map_zero σ).symm)

end

variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [transcendence_cone_data K L]

theorem poly_val_nonzero_and_power (P : place_type_measure_minkowski_constructions K L) {w : L} (h : P.1 w = 1) (n : ℤ) : P.ev w ≠ 0 ∧ P.ev (w ^ n) = P.ev w ^ n := by
  have kronecker_delta_index : w ≠ 0 := fun e => by simp [e] at h
  have e0 : P.ev w ≠ 0 := fun e => ((P.residue_map_eq_zero_iff h.le).1 e).ne h
  have s : ∀ n : ℤ, P.ev (w ^ (n + 1)) = P.ev (w ^ n) * P.ev w := fun n => by
    rw [zpow_add_one₀ kronecker_delta_index, P.val_X_multiplicative (by simp [h]) h.le]
  refine ⟨e0, ?_⟩
  induction n using Int.induction_on with
  | zero => exact P.valuation_residue_unique (by simp)
  | succ n ih => rw [s, ih, zpow_add_one₀ e0]
  | pred n ih =>
    refine mul_right_cancel₀ e0 ?_
    rw [← s, ← zpow_add_one₀ e0, sub_add_cancel, ih]

omit [IsAlgClosed K] [transcendence_cone_data K L] in
theorem scaled_val_bound (P : place_type_measure_minkowski_constructions K L) (w : L) : P.1 w ≤ exp (-P.to_fin_conversion w) := by
  by_cases e : P.1 w = 0
  · simp [e]
  · rw [place_type_measure_minkowski_constructions.to_fin_conversion, neg_neg, exp_log e]

omit [IsAlgClosed K] [transcendence_cone_data K L] in
theorem poly_val_eq_exp_neg_one (P : place_type_measure_minkowski_constructions K L) {w : L} (h : P.to_fin_conversion w = 1) : P.1 w = exp (-1 : ℤ) := by
  have e : P.1 w ≠ 0 := fun e => by simp [place_type_measure_minkowski_constructions.to_fin_conversion, e] at h
  rw [← h, place_type_measure_minkowski_constructions.to_fin_conversion, neg_neg, exp_log e]

theorem poly_val_ratio_identity (P : place_type_measure_minkowski_constructions K L) {τ t : L} (hτ : P.to_fin_conversion τ = 1) (ht : P.to_fin_conversion t = 1) (w : L) : P.ev (τ / t) ≠ 0 ∧
    P.ev (w * t ^ (-P.to_fin_conversion w)) = P.ev (τ / t) ^ P.to_fin_conversion w * P.ev (w / τ ^ P.to_fin_conversion w) := by
  have u : P.1 (τ / t) = 1 := by rw [map_div₀, poly_val_eq_exp_neg_one P hτ, poly_val_eq_exp_neg_one P ht, div_self exp_ne_zero]
  have h_intro_64 : τ ≠ 0 := fun e => by simp [e] at u
  refine ⟨(poly_val_nonzero_and_power P u 0).1, ?_⟩
  rw [← (poly_val_nonzero_and_power P u _).2, ← P.val_X_multiplicative (by rw [map_zpow₀, u, one_zpow])]
  · congr 1
    have := zpow_ne_zero (P.to_fin_conversion w) h_intro_64
    rw [div_zpow, zpow_neg]
    field_simp
  · rw [map_div₀, map_zpow₀, poly_val_eq_exp_neg_one P hτ, ← exp_zsmul]
    exact div_le_one_of_le₀ (by simpa using scaled_val_bound P w) zero_le

omit [IsAlgClosed K] [transcendence_cone_data K L] in
theorem algHom_coeff_linear {A : Type} (J : L →ₐ[K] K⸨X⸩) (w : A → L) (c : A → K) (s : Finset A) (n : ℤ) :
    (J (∑ a ∈ s, c a • w a)).coeff n = ∑ a ∈ s, c a * (J (w a)).coeff n := by
  rw [map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Algebra.smul_def, map_mul, J.commutes, hahn_series_algebra_map_is_constant, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
  rfl

end hahn_series_poly_valuation
open hahn_series_poly_valuation valuation_evaluation_extension

theorem level_seven_implies_valuation_bound_existence (h : prop_level_7_valuation_approximation_hierarchy_3) : valuation_approximation_hierarchy.valuation_bound_existence_valuation_approximation_hierarchy := by
  intro K L _ _ _ _ _ _ F _ _ _ _ A ψ g m x y τ t z R ap ht
  classical
  have ne : ∀ j, y j ≠ x := fun j e => ap.1 ⟨j, e⟩
  obtain ⟨s, hs⟩ := R.finite.out
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := (h.has_laurent_expansion K L x t).1.1 ht
  have X := (h.has_laurent_expansion K L x t).2 J left_kernel_of_one_minus_eps
  choose S hS using h.norm_axiom_prop K L x t J left_kernel_of_one_minus_eps
  have H : ∀ k : ℕ, ∃ c : A →₀ K, z k ∈ bounded_element_submodule (k • scaled_y0 x) → (c.sum fun a e => e • ψ a) = z k := fun k => by
    by_cases p : z k ∈ bounded_element_submodule (k • scaled_y0 x)
    · exact (Finsupp.mem_span_range_iff_exists_finsupp.1 (R.span k p)).imp fun _ e _ => e
    · exact ⟨0, fun q => (p q).elim⟩
  choose c hc using H
  refine ⟨(s.biUnion fun a => S (ψ a)) ∪ (Finset.Icc (2 * g) (4 * g)).biUnion fun k => (c k).support.image (c k),
    fun E _ _ σ χ v μ b hσ hχ hμ hb U => ?_⟩
  obtain ⟨ρ, hρ⟩ := exists_map_indexed (σ : E →+* K)
  obtain ⟨ι, hι⟩ := local_ring_lift (F := F) ((J : L →+* K⸨X⸩).comp ψ) ρ ρ.injective (fun a => by
      change J (ψ _) = _
      ext n
      rw [R.const, J.commutes, hρ, hahn_series_algebra_map_is_constant, hahn_series_algebra_map_is_constant]
      by_cases e : n = 0 <;> simp [e]) hs fun a p => by
    obtain ⟨f, e⟩ := hahn_coeff_surjective (σ : E →+* K) (g := J (ψ a)) fun n => Subfield.closure_le.2
      (fun r q => hσ (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, p, q⟩)))) (hS (ψ a) n)
    exact ⟨f, by ext n; exact (hρ f n).trans (e n)⟩
  replace hι : ∀ a n, (J (ψ a)).coeff n = σ ((ι a).coeff n) := fun a n => by
    refine Eq.trans ?_ (hρ _ n); rw [hι]; rfl
  refine ⟨ι, fun e => (poly_val_ratio_identity x R.param ht 0).1 (by rw [← hμ, e, map_zero]), fun a => ?_, fun k mk => ?_⟩
  · have o : (ι a).order = x.to_fin_conversion (ψ a) := (hahn_order_preserved (σ : E →+* K) (hι a)).trans (left_kernel_of_one_minus_eps.2 _)
    refine ⟨o.trans (R.lead a).1, σ.injective ?_⟩
    have := (X (ψ a)).2.1 _ (scaled_val_bound x (ψ a))
    rw [neg_neg, (poly_val_ratio_identity x R.param ht _).2, hι, ← hμ] at this
    change σ _ = σ _
    rw [HahnSeries.leadingCoeff_eq, o, this, map_mul, map_zpow₀, σ.commutes, ← (R.lead a).2, (R.lead a).1]
  obtain ⟨derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure, four_vector_interleave⟩ := U J left_kernel_of_one_minus_eps k mk
  have H : ∀ a, ∃ e, σ e = c k a := fun a => by
    by_cases p : a ∈ (c k).support
    · exact hσ (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨k, Finset.mem_Icc.2 mk, Finset.mem_image_of_mem _ p⟩)))
    · exact ⟨0, by rw [map_zero, Finsupp.notMem_support_iff.1 p]⟩
  choose e he using H
  have q : ∀ n, (J (z k)).coeff n = σ ((∑ a ∈ (c k).support, e a • ι a).coeff n) := fun n => by
    rw [← hc k derivation_pair_in_closure, Finsupp.sum, hahn_series_poly_valuation.algHom_coeff_linear, HahnSeries.coeff_sum, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [HahnSeries.coeff_smul, smul_eq_mul, map_mul, he, hι]
  have o : (∑ a ∈ (c k).support, e a • ι a).order = -(k : ℤ) := by
    rw [hahn_order_preserved (σ : E →+* K) q]
    have z0 : J (z k) ≠ 0 := fun r => by simp [r] at total_scale
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (total_scale.trans_ne one_ne_zero)) (not_lt.1 fun l => ?_)
    exact z0 (HahnSeries.coeff_order_eq_zero.1 (((X (z k)).1 k).1 (by simpa using mem_bounded_iff_valuation_bound.1 derivation_pair_in_closure x) _ l))
  refine ⟨⟨(c k).support, e, fun a => by rw [Finsupp.mem_support_iff, ← he, map_ne_zero]⟩, _, rfl, o,
    σ.injective ?_, fun n => hb _ ?_, fun i => hb _ ?_⟩
  · change σ (∑ a ∈ (c k).support, e a • ι a).leadingCoeff = σ 1
    rw [HahnSeries.leadingCoeff_eq, o, ← q, total_scale, map_one]
  · exact Set.mem_of_eq_of_mem (q n).symm (power_p_minus_one_in_closure n)
  · refine Set.mem_of_eq_of_mem ?_ (four_vector_interleave i)
    change σ (∑ a ∈ (c k).support, e a * χ i a) = _
    rw [← hc k derivation_pair_in_closure, Finsupp.sum, (residue_map_finsum (y i) ψ (fun a => R.reg a _ (ne i)) _ _).2, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, he, hχ]

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
