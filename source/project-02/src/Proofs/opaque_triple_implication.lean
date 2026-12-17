import Proofs.quadratic_form_valuation
import Proofs.bounded_submodule_norm

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem opaque_triple_implies_main_theorem : chain_to_main_theorem_one := by
  intro hF hX hS L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc μ δ T hμ hδ δ0 valuation_subring_integral hlt
  have := hx.closed
  obtain ⟨d_dx2, -, vanishing_condition_set, -, -⟩ := hF L Ω K t x ht hx B hB
  rcases isEmpty_or_nonempty σ with h | h
  · simp at hlt
  have HH : 0 ≤ B (norm_of_finset K ({1, x} : Finset K)) (norm_of_finset K ({1, x} : Finset K)) := valuation_nonneg_on_bounded_set hB (finset_pair_satisfies_predicate x) (integral_closure_is_integral_valuation_module_main_theorems (finset_pair_satisfies_predicate x))
  set Z := δ • norm_of_finset K ({1, x} : Finset K) - T • ef K t with morphism_evaluation_at_points
  obtain ⟨C, hC⟩ := hS L Ω K t x ht hx B hB W σ o G e M hc h (Z - μ)
  have denominator_bound_bound_expression_positivity : (fun i => M i + (Z - μ)) = fun i => M i - μ + Z := funext fun i => by abel
  rw [denominator_bound_bound_expression_positivity] at hC
  have h_measurable_3 : B (ef K t) Z = δ := by simp [morphism_evaluation_at_points, d_dx2, vanishing_condition_set, Rat.smul_def]
  have three_way_index_sum_type : -(2 * δ * T) ≤ B Z Z := by
    have : B Z Z = δ ^ 2 * B (norm_of_finset K ({1, x} : Finset K)) (norm_of_finset K ({1, x} : Finset K)) - 2 * δ * T := by
      simp only [morphism_evaluation_at_points, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def, d_dx2, vanishing_condition_set,
        hB.symm _ (ef K t)]
      ring
    nlinarith [mul_nonneg (sq_nonneg (δ : ℝ)) HH]
  have covering_property_fast_growing_bounds_algebraic : ∑ i, (M i - μ) = 0 := by simp [hμ, Nat.cast_smul_eq_nsmul]
  have product_triple_homomorphism : (0 : ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
  set ρ := (Fintype.card σ : ℝ) with hρ
  set S := ∑ i, B (M i - μ) (M i - μ) with hS'
  have s1 : ∑ i, B (M i - μ + Z) (M i - μ + Z) = S + ρ * B Z Z := by
    have : ∑ i, B Z (M i - μ) = 0 := by rw [← map_sum, covering_property_fast_growing_bounds_algebraic, map_zero]
    simp only [map_add, LinearMap.add_apply, hB.symm _ Z, Finset.sum_add_distrib, this, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  have s2 : ∑ i, ∑ j, B (M i - μ + Z) (M j - μ + Z) = ρ ^ 2 * B Z Z := by
    have : ∑ i, (M i - μ + Z) = Fintype.card σ • Z := by simp [Finset.sum_add_distrib, covering_property_fast_growing_bounds_algebraic, -Finset.sum_sub_distrib]
    simp only [← map_sum]
    rw [← LinearMap.map_sum₂, this]
    simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
    ring
  have S0 : 0 < S := lt_of_le_of_lt (by positivity) hlt
  have kappa_witness : 0 < S + ρ * (ρ + 1) * B Z Z := by nlinarith [mul_le_mul_of_nonneg_left three_way_index_sum_type (by positivity : 0 ≤ ρ * (ρ + 1))]
  obtain ⟨i₀, -, hi₀⟩ := Finset.univ.exists_min_image (fun i => B (ef K t) (M i - μ) + δ) Finset.univ_nonempty
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (max (C / (B (ef K t) (M i₀ - μ) + δ))
    (2 * |C| * (ρ * (ρ + 1)) / (S + ρ * (ρ + 1) * B Z Z))))
  simp only [max_lt_iff, div_lt_iff₀ kappa_witness, div_lt_iff₀ (hδ i₀)] at hm
  obtain ⟨m1, double_poly_map, implication_chain_7⟩ := hm
  have hI : ∀ α : σ →₀ ℕ, α ∈ Finset.univ.finsuppAntidiag m ↔ ∑ i, α i = m := fun α => by
    simp [Finset.mem_finsuppAntidiag]
  refine ⟨m, by exact_mod_cast zero_lt_one.trans m1, hC m _ (fun α hα => ⟨(hI α).1 hα, fun β hβ _ => (hI β).2 hβ⟩)
    (fun α hα => double_poly_map.le.trans ?_) ?_⟩
  · rw [← (hI α).1 hα, Nat.cast_sum, Finset.sum_mul, mono, map_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_smul, map_add, h_measurable_3, Rat.smul_def, Rat.cast_natCast]
    exact mul_le_mul_of_nonneg_left (hi₀ i (Finset.mem_univ i)) (Nat.cast_nonneg _)
  have bilinear_deriv_lift : ∀ α : σ →₀ ℕ, B (mono (fun i => M i - μ + Z) α) (mono (fun i => M i - μ + Z) α) =
      ∑ i, ∑ j, α i * α j * B (M i - μ + Z) (M j - μ + Z) := fun α => by
    simp only [mono, LinearMap.map_sum₂, map_sum (B _), map_smul, LinearMap.smul_apply, Rat.smul_def, Rat.cast_natCast,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hB.symm]
  have key := hX σ m _ hI (fun i j => B (M i - μ + Z) (M j - μ + Z)) ρ rfl
  have c0 : (0 : ℝ) < (Finset.univ.finsuppAntidiag m : Finset (σ →₀ ℕ)).card := by
    exact_mod_cast Finset.card_pos.2 ⟨Finsupp.single i₀ m, (hI _).2 (by simp)⟩
  rw [Finset.sum_congr rfl fun α _ => bilinear_deriv_lift α]
  refine lt_of_mul_lt_mul_left ?_ (by positivity : 0 ≤ ρ * (ρ + 1))
  rw [key, s1, s2, ← mul_assoc, mul_comm]
  refine mul_lt_mul_of_pos_left ?_ c0
  have a1 : C * (m + 1) ≤ 2 * |C| * m := by nlinarith [le_abs_self C, abs_nonneg C]
  have a2 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ ρ * (ρ + 1))
  have a3 := mul_lt_mul_of_pos_left implication_chain_7 (zero_lt_one.trans m1)
  have a_le_t_minus_invR_times_J_with_Q : 0 ≤ m * ρ * S := by positivity
  nlinarith

end bounded_height_framework.scheme_height_bounds.integral_element_structure
