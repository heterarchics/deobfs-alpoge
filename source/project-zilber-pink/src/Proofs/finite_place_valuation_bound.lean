import Proofs.charpoly_trace_height_bound

namespace bounded_height_framework.diophantine_approximation_bounds.number_field_height.height_bound_main_2

open NumberField Module Polynomial IsDedekindDomain

private lemma finite_place_le_one_iff_valuation_le_one_height_bound_main_3 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a : F) :
    w a ≤ 1 ↔ (FinitePlace.maximalIdeal w).valuation F a ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem finite_place_trace_bound_holds : finite_place_trace_bound := by
  intro F E _ _ _ _ _ _ w n m x ω e f he hf hω hx
  set v := (FinitePlace.maximalIdeal w).valuation F
  have hO : Valuation.Integers v v.integer := Valuation.integer.integers v
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ {y : E}, IsIntegral ℤ y → IsIntegral v.integer y := fun hy => hy.tower_top
  have valuation_lt_one : ∀ k j, IsIntegral v.integer (algebraMap F E (f k j)) := fun k j => by
    have hmem : f k j ∈ v.integer := (finite_place_le_one_iff_valuation_le_one_height_bound_main_3 w _).1 (hf k j)
    have := isIntegral_algebraMap (R := v.integer) (A := E) (x := ⟨f k j, hmem⟩)
    rw [IsScalarTower.algebraMap_apply v.integer F E] at this
    exact this
  have hc : ∀ k, IsIntegral v.integer (∑ j, e k j * algebraMap F E (f k j)) := fun k =>
    IsIntegral.sum _ fun j _ => (one_point_weighted_sum_probabilistic_independence_bounds (he k j)).mul (valuation_lt_one k j)
  have h_x_ne_zero : IsIntegral v.integer x := by
    let c : Fin n → integralClosure v.integer E := fun k => ⟨_, hc k⟩
    have h_nat_degree_bound_3 : (X ^ n + ∑ k : Fin n, C (c k) * X ^ (k : ℕ)).Monic :=
      monic_X_pow_add (degree_sum_fin_lt _)
    have hxA : IsIntegral (integralClosure v.integer E) x :=
      ⟨_, h_nat_degree_bound_3, by simpa [eval₂_finsetSum, c] using hx⟩
    exact isIntegral_trans x hxA
  have pred_trace := Algebra.isIntegral_trace (L := F) ((one_point_weighted_sum_probabilistic_independence_bounds hω).mul h_x_ne_zero)
  exact (finite_place_le_one_iff_valuation_le_one_height_bound_main_3 w _).2 (hO.isIntegral_iff_v_le_one.1 pred_trace)

end bounded_height_framework.diophantine_approximation_bounds.number_field_height.height_bound_main_2
