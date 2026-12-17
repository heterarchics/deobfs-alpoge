module
public import Proofs.subspace_theorem_height
public import Proofs.degree_bound_growth_iterate
public import Proofs.approximation_predicate_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.frames_log_sum_bounds
open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds bounded_height_framework.height_bound_counting_lift

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

def frames (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Set (Fin P.n → P.K) :=
  {u | (∀ i, bounded_dependence_with_constant g (P.x ∘ T) (u i)) ∧ P.determinant_ratio u ≠ 0}

private theorem frame_card_bound (hP : pair_good_condition g P T) : P.n ≤ g + 1 := by
  have hT : Function.Injective T := Function.Injective.of_comp hP.2.1.injective
  have h := Fintype.card_le_of_injective T hT
  simp only [Fintype.card_fin] at h
  have := hP.1
  omega

private theorem val_nonzero_when_unit_and_inverse_in_A {F : Type} [Field F] (z : pointed_stalk_hom P.K F) {a : P.K} (ha : a ∈ z.A)
    (hai : a⁻¹ ∈ z.A) (h : a ≠ 0) : z.val a ≠ 0 := by
  intro h0
  have h1 : z.val (1 : P.K) = 1 := by
    rw [height_bound_growth_estimates.valuation_agrees_with_phi z z.A.one_mem]
    exact map_one z.φ
  have hm := height_bound_growth_estimates.valuation_preserves_multiplication_algebraic_independence_derivations_2 z ha hai
  rw [mul_inv_cancel₀ h, h1, h0, zero_mul] at hm
  exact one_ne_zero hm

theorem frames_finite_and_bounded (hG : good_function_structure_probabilistic_independence_bounds G) (hC : finite_coefficients_bound G) (hP : pair_good_condition g P T) :
    (frames g P T).Finite ∧ (frames g P T).ncard ≤ G (g + 1) ^ (g + 1) := by
  classical
  have hn := frame_card_bound hP
  have bounded_dep_finite : {f : P.K | bounded_dependence_with_constant (g + 1) (P.x ∘ T) f}.Finite ∧
      {f : P.K | bounded_dependence_with_constant (g + 1) (P.x ∘ T) f}.ncard ≤ G (g + 1) :=
    hC (lift_preserves_main_bound.alg_indep_from_pair P T hP.2.1) (g + 1)
      (by change Fintype.card (Fin P.n) ≤ g + 1; rw [Fintype.card_fin]; exact hn)
  obtain ⟨hfin, hcard⟩ := bounded_dep_finite
  have hsub : frames g P T ⊆ (Fintype.piFinset fun _ : Fin P.n => hfin.toFinset : Set (Fin P.n → P.K)) := by
    intro u hu
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Set.Finite.mem_toFinset]
    exact height_bound_growth_estimates.evaluation_divisibility_monotone (Nat.le_succ g) (hu.1 i)
  refine ⟨(Finset.finite_toSet _).subset hsub, (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have htc : hfin.toFinset.card ≤ G (g + 1) := by rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard
  have hpos : 0 < G (g + 1) := lt_of_lt_of_le (by omega) (height_bound_growth_estimates.grows_at_least_b_plus_two hG (g + 1))
  exact (Nat.pow_le_pow_left htc _).trans (Nat.pow_le_pow_right hpos hn)

theorem frame_element_satisfies_property (hS : size_bound_class.entropy_admissibility G) (hP : pair_good_condition g P T) {f : P.K}
    (hf : bounded_dependence_with_constant g (P.x ∘ T) f) : bounded_rational_expression (G (g + 1)) P.x f := by
  have hn := frame_card_bound hP
  have hM := hP.1
  refine hS.2.2.2.2.1 (lift_preserves_main_bound.alg_indep_from_pair P T hP.2.1) (g + 1) (Fin (P.M + 1)) P.x f
    ⟨?_, ?_, fun l => height_bound_growth_estimates.evaluation_divisibility_monotone (Nat.le_succ g) (hP.2.2.1 l)⟩
    (height_bound_growth_estimates.evaluation_divisibility_monotone (Nat.le_succ g) hf) ?_
  · change Fintype.card (Fin P.n) ≤ g + 1
    rw [Fintype.card_fin]
    exact hn
  · rw [Fintype.card_fin]
    omega
  · change f ∈ IntermediateField.adjoin ℚ (Set.range P.x)
    rw [P.adjoin_eq_top_4]
    exact IntermediateField.mem_top

theorem frame_nonvanishing_and_transformed_nonzero (hG : good_function_structure_probabilistic_independence_bounds G) (hS : size_bound_class.entropy_admissibility G) (hP : pair_good_condition g P T) (hD : height_bound_implication_chain.pair_orthogonality_condition P T)
    {u : Fin P.n → P.K} (hu : u ∈ frames g P T) {F : Type} [Field F] (z : pointed_stalk_hom P.K F)
    (hz : exponent_bound_membership (G^[7] (g + 1)) (P.x ∘ T) z) : (∀ i, z.val (u i) ≠ 0) ∧ z.val (P.determinant_ratio u) ≠ 0 := by
  have hg : g ≤ G (g + 1) := by have := height_bound_growth_estimates.grows_at_least_b_plus_two hG (g + 1); omega
  have hu' : ∀ l, bounded_rational_expression (G (g + 1)) P.x (u l) := fun l => frame_element_satisfies_property hS hP (hu.1 l)
  have h_condition := lift_preserves_main_bound.iterated_map_valuation_membership hG hS (height_bound_growth_estimates.pair_bound_monotone hg hP) hD u hu'
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ l, u l ≠ 0 := by
    intro l hl
    apply hu.2
    refine Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_
    simp [hl]
  refine ⟨fun l => val_nonzero_when_unit_and_inverse_in_A z (hz _ (h_condition.2.2.1 l).1) (hz _ (h_condition.2.2.1 l).2) (house_zero_eq_zero_house_function_and_theta_polynomials l), ?_⟩
  have hj := h_condition.2.2.2.1 id id
  rw [Function.comp_id] at hj
  exact val_nonzero_when_unit_and_inverse_in_A z (hz _ hj.1) (hz _ hj.2.1) hu.2

end bounded_height_framework.distance_completeness.frames_log_sum_bounds
