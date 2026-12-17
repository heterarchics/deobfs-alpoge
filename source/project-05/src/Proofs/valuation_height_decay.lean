module
public import Proofs.valuation_height_properties

@[expose] public section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain diophantine_approximation_height_bounds

variable {F : Type} [Field F] [NumberField F]

private theorem height_le_sum_valuations_valuation_height_bounds_5 {x : F} (U : Finset (HeightOneSpectrum (𝓞 F)))
    (hU : ∀ v, (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) → v ∈ U) :
    normalized_varying_places_height x ≤ sum_log_abs_norm_valuation_height_bounds_5 U := by
  have hs : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite :=
    U.finite_toSet.subset fun v boolean_component_weight => hU v boolean_component_weight
  have hsum : (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨
      v.valuation F (x - 1) ≠ 1), Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
      ∑ v ∈ hs.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    finsum_mem_eq_finite_toFinset_sum _ hs
  unfold normalized_varying_places_height sum_log_abs_norm_valuation_height_bounds_5
  rw [hsum]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun v boolean_component_weight => hU v (hs.mem_toFinset.1 boolean_component_weight))
    fun _ _ _ => Real.log_natCast_nonneg _

theorem height_le_sum_valuations_compl {x : F} (T : Finset (HeightOneSpectrum (𝓞 F)))
    (h : ∀ v ∉ T, v.valuation F x = 1 ∧ v.valuation F (x - 1) = 1) : normalized_varying_places_height x ≤ sum_log_abs_norm_valuation_height_bounds_5 T := by
  refine height_le_sum_valuations_valuation_height_bounds_5 T fun v boolean_component_weight => ?_
  by_contra h_intro_63
  obtain ⟨h1, h2⟩ := h v h_intro_63
  exact boolean_component_weight.elim (· h1) (· h2)

theorem height_bound_with_valuation_decay {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ v ∉ T, v.valuation F x < 1 → v.valuation F x ≤ WithZero.exp (-(p : ℤ)))
    (degree_bound_eq_2 : ∀ v ∉ T, 1 < v.valuation F x → WithZero.exp (r : ℤ) ≤ v.valuation F x)
    (house_one_le_one_house_function_and_theta_polynomials : ∀ v ∉ T, v.valuation F (x - 1) < 1 → v.valuation F (x - 1) ≤ WithZero.exp (-(q : ℤ))) :
    normalized_varying_places_height x ≤ sum_log_abs_norm_valuation_height_bounds_5 T + ht x / p + ht x / r + ht (x - 1) / q := by
  classical
  have j_inv_variant_div : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  set Z := (support_finset x).filter fun v => v ∉ T ∧ v.valuation F x < 1
  set P := (support_finset x).filter fun v => v ∉ T ∧ 1 < v.valuation F x
  set O := (support_finset (x - 1)).filter fun v => v ∉ T ∧ v.valuation F (x - 1) < 1
  have hsub : normalized_varying_places_height x ≤ sum_log_abs_norm_valuation_height_bounds_5 (T ∪ Z ∪ P ∪ O) := by
    refine height_le_sum_valuations_valuation_height_bounds_5 _ fun v boolean_component_weight => ?_
    by_cases h_intro_63 : v ∈ T
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h_intro_63))
    rcases ne_or_eq (v.valuation F x) 1 with h | h
    · rcases h.lt_or_gt with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨(mem_support_iff_valuation_ne_one hx0).2 h.ne, h_intro_63, h⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨(mem_support_iff_valuation_ne_one hx0).2 h.ne', h_intro_63, h⟩))
    · have kernel_nonzero : v.valuation F (x - 1) ≠ 1 := boolean_component_weight.resolve_left (not_not.2 h)
      have hle : v.valuation F (x - 1) ≤ 1 :=
        (v.valuation F).map_sub_le h.le (map_one (v.valuation F)).le
      exact Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨(mem_support_iff_valuation_ne_one j_inv_variant_div).2 kernel_nonzero, h_intro_63, lt_of_le_of_ne hle kernel_nonzero⟩)
  have morphism_evaluation_at_points : (p : ℝ) * sum_log_abs_norm_valuation_height_bounds_5 Z ≤ ht x := card_support_times_m_le_height hx0 Z p fun v boolean_component_weight => by
    obtain ⟨-, h_intro_63, hlt⟩ := Finset.mem_filter.1 boolean_component_weight
    exact house_zero_eq_zero_house_function_and_theta_polynomials v h_intro_63 hlt
  have hP : (r : ℝ) * sum_log_abs_norm_valuation_height_bounds_5 P ≤ ht x := by
    rw [← height_inv_eq_height_bound_algebraic_independence]
    refine card_support_times_m_le_height (inv_ne_zero hx0) P r fun v boolean_component_weight => ?_
    obtain ⟨-, h_intro_63, hlt⟩ := Finset.mem_filter.1 boolean_component_weight
    rw [map_inv₀, WithZero.exp_neg]
    exact inv_anti₀ WithZero.exp_pos (degree_bound_eq_2 v h_intro_63 hlt)
  have hO : (q : ℝ) * sum_log_abs_norm_valuation_height_bounds_5 O ≤ ht (x - 1) := card_support_times_m_le_height j_inv_variant_div O q fun v boolean_component_weight => by
    obtain ⟨-, h_intro_63, hlt⟩ := Finset.mem_filter.1 boolean_component_weight
    exact house_one_le_one_house_function_and_theta_polynomials v h_intro_63 hlt
  have hZ' : sum_log_abs_norm_valuation_height_bounds_5 Z ≤ ht x / p := (le_div_iff₀' (by exact_mod_cast hp)).2 morphism_evaluation_at_points
  have hP' : sum_log_abs_norm_valuation_height_bounds_5 P ≤ ht x / r := (le_div_iff₀' (by exact_mod_cast hr)).2 hP
  have h_comap_bound : sum_log_abs_norm_valuation_height_bounds_5 O ≤ ht (x - 1) / q := (le_div_iff₀' (by exact_mod_cast hq)).2 hO
  have h1 := union_le_x (T ∪ Z ∪ P) O
  have h2 := union_le_x (T ∪ Z) P
  have h3 := union_le_x T Z
  linarith

end valuation_height_bounds_4
