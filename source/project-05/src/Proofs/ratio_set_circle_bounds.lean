module
public import Proofs.sextic_lift_chain
public import Proofs.fast_growing_iterate_bounds
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open bounded_height_framework.V.algebraic_independence_bounding

private def rat_approx_set (b : ℕ) : Finset ℝ :=
  (Finset.range (b + 1) ×ˢ Finset.range (b + 1)).image fun nd => (nd.1 : ℝ) / nd.2

private theorem ratio_finite_set_card_bound (b : ℕ) :
    (rat_approx_set b).card ≤ (b + 1) * (b + 1) :=
  Finset.card_image_le.trans (by simp)

private theorem nonneg_rational_in_ratio_set {b : ℕ} {t : ℚ} (ht : prop_rational_bounded_by_g b t) (h₀ : 0 ≤ t) :
    (t : ℝ) ∈ rat_approx_set b := by
  refine Finset.mem_image.mpr ⟨(t.num.natAbs, t.den), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht.1), Finset.mem_range.mpr (Nat.lt_succ_of_le ht.2)⟩,
    ?_⟩
  have hnum : ((t.num.natAbs : ℤ) : ℝ) = t.num := by
    rw [Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h₀)]
  simpa [Rat.cast_def] using congrArg (· / (t.den : ℝ)) hnum

private theorem two_circles_intersect_at_most_twice_algebraic_height_bounds_2_3 {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} (hc : c₁ ≠ c₂) (r₁ r₂ : ℝ) :
    {z | dist z c₁ = r₁ ∧ dist z c₂ = r₂}.encard ≤ 2 := by
  by_cases h : ∃ x ∈ {z | dist z c₁ = r₁ ∧ dist z c₂ = r₂},
      ∃ y ∈ {z | dist z c₁ = r₁ ∧ dist z c₂ = r₂}, x ≠ y
  · obtain ⟨x, hx, y, hy, hxy⟩ := h
    refine (Set.encard_le_encard fun z hz => ?_).trans (Set.encard_pair hxy).le
    exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin
      hc hxy hx.1 hy.1 hz.1 hx.2 hy.2 hz.2
  · push Not at h
    exact (Set.encard_le_one_iff.mpr fun x y hx hy => h x hx y hy).trans one_le_two

theorem all_points_satisfy_pairwise_property.finite_2 {n b : ℕ} {T : Set (EuclideanSpace ℝ (Fin 2))}
    {p : Fin n → EuclideanSpace ℝ (Fin 2)} (h : all_points_satisfy_pairwise_property b T p) {i j : Fin n} (hij : p i ≠ p j) :
    T.Finite := by
  set D := rat_approx_set b
  have hsub : T ⊆ ⋃ r ∈ D ×ˢ D, {z | dist z (p i) = r.1 ∧ dist z (p j) = r.2} := by
    intro z hz
    obtain ⟨t₀, ht₀, h₀⟩ := h z hz i
    obtain ⟨t₁, ht₁, h₁⟩ := h z hz j
    have hmem : ((t₀ : ℝ), (t₁ : ℝ)) ∈ D ×ˢ D := Finset.mem_product.mpr
      ⟨nonneg_rational_in_ratio_set ht₀ (Rat.cast_nonneg.mp (h₀ ▸ dist_nonneg)),
        nonneg_rational_in_ratio_set ht₁ (Rat.cast_nonneg.mp (h₁ ▸ dist_nonneg))⟩
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h₀, h₁⟩
  refine Set.Finite.subset ((D ×ˢ D).finite_toSet.biUnion fun r _ => ?_) hsub
  exact Set.finite_of_encard_le_coe (two_circles_intersect_at_most_twice_algebraic_height_bounds_2_3 hij _ _)

theorem main_result_13 : lift_preserves_algebraic_height_bounds_2 := by
  intro G G' hL hF g S p hS
  refine (hF g S p hS).imp id fun hN => ?_
  have hG := hL.1
  set D := rat_approx_set (G g)
  have hp : p 0 ≠ p 1 := hS.2.1.1.ne (by decide)
  have hsub : S ⊆ ⋃ r ∈ D ×ˢ D, {z | dist z (p 0) = r.1 ∧ dist z (p 1) = r.2} := by
    intro z hz
    obtain ⟨t₀, ht₀, h₀⟩ := hN z hz 0
    obtain ⟨t₁, ht₁, h₁⟩ := hN z hz 1
    have hmem : ((t₀ : ℝ), (t₁ : ℝ)) ∈ D ×ˢ D := Finset.mem_product.mpr
      ⟨nonneg_rational_in_ratio_set ht₀ (Rat.cast_nonneg.mp (h₀ ▸ dist_nonneg)),
        nonneg_rational_in_ratio_set ht₁ (Rat.cast_nonneg.mp (h₁ ▸ dist_nonneg))⟩
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h₀, h₁⟩
  have h_factorization_7 : S.encard ≤ ((D.card * D.card * 2 : ℕ) : ℕ∞) := by
    refine (Set.encard_le_encard hsub).trans ((Finset.set_encard_biUnion_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ 2 fun r _ => two_circles_intersect_at_most_twice_algebraic_height_bounds_2_3 hp _ _).trans ?_
    simp [Finset.card_product]
  have hb : G g + 1 ≤ G^[2] g := by
    have h₁ := hG.iterate_growth_bound_growing_function_iteration_bounds 1 g
    exact hG.c_plus_8_le_C (by rw [Function.iterate_one]) (by omega)
  have hD : D.card ≤ G^[3] g := (ratio_finite_set_card_bound _).trans (hG.entropy_subadditive hb hb)
  have h₂ : 2 ≤ G^[4] g := hG.up (le_trans (by norm_num) (hG.thousand_le_double_iterate g)) (by norm_num)
  exact h_factorization_7.trans (Nat.cast_le.mpr (hL.le (hG.entropy_subadditive (hG.entropy_subadditive hD hD) h₂) (by norm_num)))

end valuation_height_bounds_4.algebraic_height_bounds
