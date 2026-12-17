import Proofs.transcendence_height_bounds_5
import Proofs.valuation_subring_transcendence_3
import Proofs.lift_height_bounds

namespace bounded_height_framework.transcendence_height_bounds_2

open MvPolynomial NumberField Height Module V.algebraic_independence_bounding transcendence_height_bounds

def growth_param_conditions (G : ℕ → ℕ) (Q : ∀ {M r : ℕ}, ℕ → transcendence_data_transcendence_height_bounds_2 M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop) : Prop :=
  ∀ (g s M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : transcendence_data_transcendence_height_bounds_2 M), g ≤ s → bounded_degree_polynomial_system s B e ![] →
    X.size_bound_class s → (∃ j, aeval X.x (B j) ≠ 0) → 0 < X.n → Q g X B → ∃ a ≤ G s, X.reduction_axioms B a 0 X.x

theorem modular_function_height_reduction {G G' : ℕ → ℕ} {Q : ∀ {M r : ℕ}, ℕ → transcendence_data_transcendence_height_bounds_2 M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop}
    (hL : Lift G G') (integer_weight_existence : combined_bound_implies_predicate) (adjoin_trdeg_dependence : upper_bound_from_generation G)
    (many : ∀ (g s M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : transcendence_data_transcendence_height_bounds_2 M), g ≤ s →
      bounded_degree_polynomial_system s B e ![] → X.size_bound_class s → (∃ j, aeval X.x (B j) ≠ 0) → 0 < X.n → Q g X B → ∃ v ≤ G^[4] s, linear_independence_bound_property_transcendence_height_bounds_3 X B v) :
    growth_param_conditions G' Q := by
  intro g s M r B e X log2_color_count hd hX ne pos hQ
  obtain ⟨v, fatou_component, hm⟩ := many g s M r B e X log2_color_count hd hX ne pos hQ
  refine ⟨_, ?_, integer_weight_existence M r _ v B X hm (adjoin_trdeg_dependence s M r B e X hd hX ne)⟩
  have hG := hL.1
  have hM := hd.1
  have hn := X.pair_size_bound
  have two : s + 2 ≤ G^[1] s := hG.grows_at_least_b_plus_two s
  have four : 2 * s + 4 ≤ G^[2] s := le_trans (by omega) (hG.c_plus_8_le_C two two)
  have a : (M + 1) * G s ≤ G^[2] s := hG.entropy_subadditive (le_trans (by omega) two) le_rfl
  have b : 3 ^ X.n ≤ G^[3] s := hG.two_pow_q_le_C (le_trans (by omega) four) (le_trans (by omega) four)
  have c := hG.entropy_subadditive (hG.entropy_subadditive (hG.up a (by norm_num)) fatou_component) (hG.up b (by norm_num))
  have d := hG.c_plus_8_le_C c (hG.up (show 1 ≤ G^[1] s by omega) (by norm_num))
  exact hL.le (hG.entropy_subadditive (hG.up (show 2 ≤ G^[1] s by omega) (by norm_num))
    (hG.two_pow_q_le_C (hG.up (show 2 * M + 3 ≤ G^[2] s by omega) (by norm_num)) d)) (by norm_num)

theorem transfer_property_across_lift {G G₁ G' : ℕ → ℕ} {Q : ∀ {M r : ℕ}, ℕ → transcendence_data_transcendence_height_bounds_2 M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop}
    (hG : good_function_structure_probabilistic_independence_bounds G) (hL : Lift G₁ G') (f_is_additive : size_bound_class.entropy_admissibility G) (reduce_to_single_pivot : transcendence_height_bounds.dual_extension_main_theorem G G₁) (dominance_via_pointwise_bounds : height_bound_via_transfer_transcendence_height_bounds_2 G)
    (sigma_tendsto_at_top : growth_param_conditions G Q) : height_bound_predicate_transcendence_height_bounds_3 G' Q := by
  intro g M r B e hd F _ _ y hy ne hyp
  set d := finrank ℚ F
  have hM := hd.1
  obtain ⟨s, X, a, b, hX, sp, free⟩ := reduce_to_single_pivot (2 * g + d + 2) M F y (by omega) hy
  have h₁ := hL.1
  have top : G^[9] s ≤ G' (g + d) := by
    have two : g + d + 2 ≤ G₁^[1] (g + d) := h₁.grows_at_least_b_plus_two _
    exact b.trans (hL.le (h₁.iterate_bound_apply_g (le_trans (by omega) (h₁.c_plus_8_le_C two two))) (by norm_num))
  have hc := height_discriminant_lower_bound (B := B) (e := e) y
  have hh := logHeight_nonneg y
  have log2_color_count : g ≤ s := by omega
  have ne' : ∃ j, aeval X.x (B j) ≠ 0 := ne.imp fun l hl h => hl (sp _ h)
  have two : s + 2 ≤ G s := hG.grows_at_least_b_plus_two s
  obtain ⟨m, hm, equivalence_implies_property_transfer⟩ : ∃ m ≤ G s, X.reduction_axioms B m 0 X.x := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · exact ⟨0, Nat.zero_le _, 1, 1, one_pos, one_ne_zero, fun i O _ hO => absurd (X.regulated_empty_breakpoints_implies_top n₀ O hO.1) hO.2.1⟩
    refine sigma_tendsto_at_top g s M r B e X log2_color_count ⟨by omega, fun j => ⟨(hd.2.1 j).1, poly_degree_monotone_algebraic_independence_bounding log2_color_count (hd.2.1 j).2⟩, (·.elim0)⟩ hX ne' n₀
      (hyp X n₀ sp fun ρ hρ zero => ?_)
    by_contra h
    obtain ⟨H, H₀, H₁, H₂⟩ := f_is_additive.2.2.2.2.2.2.2.2.1 X.cone_mk s _ X.x X.T ρ rfl hX (poly_degree_monotone_algebraic_independence_bounding log2_color_count hρ) h
    exact free ⟨H, H₀, poly_degree_monotone_algebraic_independence_bounding (hG.up (i := 1) le_rfl (by norm_num)) H₁, H₂ F y sp zero⟩
  have hb : G (G s + d) ≤ G^[3] s := hG.iterate_bound_apply_g (hG.c_plus_8_le_C (i := 1) le_rfl (show d ≤ G s by omega))
  have key := (dominance_via_pointwise_bounds (G s) M r (M + 1) m 0 B e MvPolynomial.X X ⟨by omega,
    fun j => ⟨(hd.2.1 j).1, poly_degree_monotone_algebraic_independence_bounding (by omega) (hd.2.1 j).2⟩, fun i => poly_degree_monotone_algebraic_independence_bounding (by omega) (poly_variable_degree_bound i)⟩
    (hX.mono (by omega)) hm ne' (by simpa using equivalence_implies_property_transfer.implies_transcendence_height_bounds_2) F y sp).resolve_left
    fun h => free (eval_vanishes_monotone (hG.up hb (by norm_num)) h)
  simp only [aeval_X, Nat.cast_zero, zero_add] at key
  have t₁ : G (G s + d) + G (G s + d) ≤ G' (g + d) := (hG.up (hG.c_plus_8_le_C hb hb) (by norm_num)).trans top
  have t₂ : G s + d + 2 ≤ G (G s + d) := hG.grows_at_least_b_plus_two _
  have r₁ : 2 * (G (G s + d) : ℝ) ≤ G' (g + d) := by exact_mod_cast (two_mul _).trans_le t₁
  have r₂ : 2 * ((m : ℝ) + 1) ≤ G' (g + d) := by exact_mod_cast (by omega : 2 * (m + 1) ≤ G' (g + d))
  have sup_icIci_family : (1 / ((G s : ℕ) + 1) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by exact_mod_cast (by omega : 2 ≤ G s + 1))
  change logHeight y ≤ _ at key
  nlinarith [mul_le_mul_of_nonneg_right r₂ hc, mul_le_mul_of_nonneg_right sup_icIci_family hc, mul_le_mul_of_nonneg_right sup_icIci_family hh]

end bounded_height_framework.transcendence_height_bounds_2
