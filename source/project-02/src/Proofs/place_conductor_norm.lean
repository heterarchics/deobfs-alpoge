module
public import Proofs.valuation_wronskian_properties

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open NumberField Module

namespace place_conductor_norm_2

private def place_conductor_norm {k : Type} [Field k] [NumberField k] : valuation_subring_data_reduced_basis_valuation k → ℕ
  | .inl _ => 1
  | .inr v => Ideal.absNorm v.maximalIdeal.asIdeal

private lemma place_conductor_norm_pos {k : Type} [Field k] [NumberField k] (v : valuation_subring_data_reduced_basis_valuation k) : 0 < place_conductor_norm v := by
  cases v with
  | inl _ => exact one_pos
  | inr v => exact one_pos.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)

private lemma max_a_inv_ne_one {a : ℝ} (ha : a < 1) : max a a⁻¹ ≠ 1 := by
  rcases le_or_gt a 0 with h | h
  · exact ne_of_lt (max_lt (by linarith) (by linarith [inv_nonpos.mpr h]))
  · exact ne_of_gt (lt_max_of_lt_right ((one_lt_inv₀ h).mpr ha))

private lemma finite_place_rational_bound {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℕ) :
    w (n : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 F) F) n]
  exact FinitePlace.norm_le_one F _ _

private lemma norm_product_lt_one {k : Type} [Field k] [NumberField k] (S : Finset (valuation_subring_data_reduced_basis_valuation k)) (v : FinitePlace k)
    (frame_derivative_formula : (.inr v : valuation_subring_data_reduced_basis_valuation k) ∈ S) : valuation_subring_data_reduced_basis_valuation.norm (.inr v) ((∏ u ∈ S, place_conductor_norm u : ℕ) : k) < 1 := by
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem place_conductor_norm frame_derivative_formula
  change v _ < 1
  rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 k) k), FinitePlace.norm_lt_one_iff_mem, hm,
    Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)

private lemma finite_infinite_place_not_equivalent {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (w : FinitePlace F) (v : InfinitePlace k) : ¬ valuation_subring_data_reduced_basis_valuation.place_compatible (.inr w) (.inl v) := by
  intro h
  have frame_derivative_formula : valuation_subring_data_reduced_basis_valuation.norm (.inl v) ((2 : ℕ) : k)⁻¹ < 1 := by
    change v _ ^ v.mult < 1
    rw [map_inv₀, InfinitePlace.map_natCast]
    exact pow_lt_one₀ (by positivity) (by norm_num) InfinitePlace.mult_ne_zero
  have hw := (h _).mpr frame_derivative_formula
  change w _ < 1 at hw
  rw [map_inv₀, map_natCast, map_inv₀] at hw
  have h2 : 0 < w ((2 : ℕ) : F) := FinitePlace.pos_iff.mpr (by norm_num)
  have := finite_place_rational_bound w 2
  rw [inv_lt_one₀ h2] at hw
  linarith

end place_conductor_norm_2

open place_conductor_norm_2 in
theorem implication_single_d_main : place_conductor_norm_2 := by
  classical
  intro hL k _ _ S
  let R : ℕ+ := ⟨∏ v ∈ S, place_conductor_norm v, Finset.prod_pos fun v _ => place_conductor_norm_pos v⟩
  refine ⟨2 * finrank ℚ k * Real.log ((R : ℕ) : ℝ), fun F _ _ _ T hT => ?_⟩
  obtain ⟨-, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hfin, hsum, -⟩ := hL F
  have house_nonneg_house_function_and_theta_polynomials : ∀ w : valuation_subring_data_reduced_basis_valuation F, 0 ≤ Real.log (w.bound R) := fun w => Real.log_nonneg (homogeneous_poly_eval_bound_galois_valuation_analytic_structure w R R).1
  have log_height_bound : ∀ w ∈ T, w.cone_height ≤ Real.log (w.bound R) := by
    intro w hw
    cases w with
    | inl w => exact house_nonneg_house_function_and_theta_polynomials _
    | inr w =>
      refine (homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ R R).2.2.2 ?_
      obtain ⟨v, h_mem_set_6, frame_derivative_formula⟩ := hT _ hw
      cases v with
      | inl v => exact absurd frame_derivative_formula (finite_infinite_place_not_equivalent w v)
      | inr v =>
        have hlt := (frame_derivative_formula _).mpr (norm_product_lt_one S v h_mem_set_6)
        rw [map_natCast] at hlt
        exact max_a_inv_ne_one hlt
  have hR : ((R : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr R.ne_zero
  have hsupp : (fun w : valuation_subring_data_reduced_basis_valuation F => Real.log (w.bound R)).support ⊆ ↑((hfin _ hR).1.toFinset ∪ T) := by
    intro w hw
    refine Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ?_))
    intro h1
    apply hw
    simp [valuation_subring_data_reduced_basis_valuation.bound, h1]
  calc ∑ w ∈ T, w.cone_height ≤ ∑ w ∈ T, Real.log (w.bound R) := Finset.sum_le_sum log_height_bound
    _ ≤ ∑ w ∈ (hfin _ hR).1.toFinset ∪ T, Real.log (w.bound R) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun w _ _ => house_nonneg_house_function_and_theta_polynomials w
    _ = ∑ᶠ w : valuation_subring_data_reduced_basis_valuation F, Real.log (w.bound R) := (finsum_eq_sum_of_support_subset _ hsupp).symm
    _ = 2 * finrank ℚ k * Real.log ((R : ℕ) : ℝ) * finrank k F := by
        rw [hsum, ← Module.finrank_mul_finrank ℚ k F]
        push_cast
        ring

end bounded_height_framework.distance_completeness
