module
public import Proofs.lattice_coset_invariants
public import Proofs.period_pair_lattice_scaling
public import Proofs.intermediate_period_lattice
public import Proofs.torsion_algebraicity

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve WeierstrassCurve.Affine

private theorem number_field_embedding_is_algebraic_valuation_height_bounds_5 {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ)
    (a : F) : σ a ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic a).algHom σ.toRatAlgHom)

private theorem weierstrass_p_value_is_algebraic (hU : existence_of_period_pair_valuation_height_bounds_5_2)
    (hF : weierstrass_p_surjectivity_and_fiber_structure) {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (σ : F →+* ℂ) (hΔ : W.Δ ≠ 0) {L : PeriodPair} (hL : period_pair_matches_invariants (W.map σ) L) {n : ℕ}
    (hn : 0 < n) {t : ℂ} (ht : t ∉ L.lattice) (hnt : (n : ℂ) * t ∈ L.lattice) :
    L.weierstrassP t ∈ algebraicClosure ℚ ℂ := by
  obtain ⟨h, hP⟩ := nonzero_image_off_lattice hF hL ht
  have hmul : weierstrass_point_map (W.map σ) L ((n : ℂ) * t) = n • weierstrass_point_map (W.map σ) L t := by
    rw [← nsmul_eq_mul]
    exact map_nsmul (add_monoid_hom_to_points hF hL) n t
  have h0 : n • (Point.some _ _ h : (W.map σ).toAffine.Point) = 0 := by
    rw [← hP, ← hmul]
    exact (kernel_equals_lattice hF hL _).2 hnt
  have hx := (torsion_points_are_algebraic_over_Q hU hF W σ hΔ hn h h0).1
  have hP' : L.weierstrassP t = weierstrass_x_coord_valuation_height_bounds_5_2 (W.map σ) L t + σ W.b₂ / 12 := by
    rw [weierstrass_x_coord_valuation_height_bounds_5_2, map_b₂]
    ring
  rw [hP']
  exact add_mem (mem_algebraicClosure_iff.2 hx)
    (div_mem (number_field_embedding_is_algebraic_valuation_height_bounds_5 σ _) (ofNat_mem _ 12))

theorem schanuel_conjecture_lattice_algebraicity_valuation_height_bounds_5_2 (hU : existence_of_period_pair_valuation_height_bounds_5_2) (hF : weierstrass_p_surjectivity_and_fiber_structure) :
    schanuel_conjecture_lattice_algebraicity_valuation_height_bounds_5_3 := by
  intro F _ _ W₁ W₂ σ α hΔ₁ delta_ne_zero ⟨L₁, L₂, hL₁, hL₂, hα⟩
  rcases eq_or_ne α 0 with rfl | hα0
  · exact isAlgebraic_zero
  obtain ⟨L', hL', hg₂, hg₃, -⟩ := period_pair_scaling_existence L₂ hα0
  have hle : L₁.lattice ≤ L'.lattice := fun z hz => (hL' z).2 (hα z hz)
  obtain ⟨s, hs⟩ := lattice_inclusion_finite_decomp hle
  obtain ⟨n, hn, scaled_bound_lower⟩ := lattice_containment_index_valuation_height_bounds_5 hle
  have hP : ∀ t ∈ s, L₁.weierstrassP t ∈ algebraicClosure ℚ ℂ := fun t ht =>
    weierstrass_p_value_is_algebraic hU hF W₁ σ hΔ₁ hL₁ hn (hs.2.1 t ht).2
      (scaled_bound_lower t (hs.2.1 t ht).1)
  have adjoin_property : L₁.g₂ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₁.1, map_c₄]
    exact div_mem (number_field_embedding_is_algebraic_valuation_height_bounds_5 σ _) (ofNat_mem _ 12)
  have h_lambda_prop : L₁.g₃ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₁.2, map_c₆]
    exact div_mem (number_field_embedding_is_algebraic_valuation_height_bounds_5 σ _) (ofNat_mem _ 216)
  have g2_in_alg_closure : L₂.g₂ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₂.1, map_c₄]
    exact div_mem (number_field_embedding_is_algebraic_valuation_height_bounds_5 σ _) (ofNat_mem _ 12)
  have g3_in_algebraic_closure : L₂.g₃ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₂.2, map_c₆]
    exact div_mem (number_field_embedding_is_algebraic_valuation_height_bounds_5 σ _) (ofNat_mem _ 216)
  have h4 : α ^ 4 * L₂.g₂ ∈ algebraicClosure ℚ ℂ := by
    rw [← hg₂, g2_shift_formula hs]
    exact add_mem adjoin_property (sum_mem fun t ht =>
      sub_mem (mul_mem (ofNat_mem _ 60) (pow_mem (hP t ht) 2)) (mul_mem (ofNat_mem _ 5) adjoin_property))
  have reduction_coordinate_height_dichotomy : α ^ 6 * L₂.g₃ ∈ algebraicClosure ℚ ℂ := by
    rw [← hg₃, g3_shift_formula hs]
    exact add_mem h_lambda_prop (sum_mem fun t ht => sub_mem (sub_mem
      (mul_mem (ofNat_mem _ 140) (pow_mem (hP t ht) 3))
      (mul_mem (mul_mem (ofNat_mem _ 21) adjoin_property) (hP t ht))) (mul_mem (ofNat_mem _ 14) h_lambda_prop))
  by_cases h2 : L₂.g₂ = 0
  · have h3 : L₂.g₃ ≠ 0 := by
      intro h3
      apply delta_ne_zero
      rw [hL₂.1] at h2
      rw [hL₂.2] at h3
      have hc := (W₂.map σ).c_relation
      have hc₄ : (W₂.map σ).c₄ = 0 := by linear_combination 12 * h2
      have c6_ne_zero_2 : (W₂.map σ).c₆ = 0 := by linear_combination 216 * h3
      rw [hc₄, c6_ne_zero_2, map_Δ] at hc
      exact (map_eq_zero σ).1 (by linear_combination hc / 1728)
    refine IsAlgebraic.of_pow (n := 6) (by norm_num) (mem_algebraicClosure_iff.1 ?_)
    rw [show α ^ 6 = α ^ 6 * L₂.g₃ / L₂.g₃ by field_simp]
    exact div_mem reduction_coordinate_height_dichotomy g3_in_algebraic_closure
  · refine IsAlgebraic.of_pow (n := 4) (by norm_num) (mem_algebraicClosure_iff.1 ?_)
    rw [show α ^ 4 = α ^ 4 * L₂.g₂ / L₂.g₂ by field_simp]
    exact div_mem h4 g2_in_alg_closure

end valuation_height_bounds_4
