module
public import Proofs.counting_bound_height
public import Proofs.bivariate_approx_divisibility

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds.number_field_p_adic_transfer
open Polynomial IntermediateField valuation_height_bounds_4.heights_valuations_kahler valuation_height_bounds_4.diophantine_counting_height_bounds valuation_height_bounds_4.diophantine_counting_height_bounds.approximation_and_divisibility

namespace valuation_submodule_rank_bound

theorem eval_eval_commutes_with_algebra_map {L : Type} [Field L] [Algebra ℚ L] (A : ℚ[X][X]) (B : ℚ[X]) (a b : ℚ) :
    (A.map (mapRingHom (algebraMap ℚ L))).evalEval (a : L) (b : L) / (B.map (algebraMap ℚ L)).eval (a : L) =
      algebraMap ℚ L (A.evalEval a b / B.eval a) := by
  rw [← eq_ratCast (algebraMap ℚ L) a, ← eq_ratCast (algebraMap ℚ L) b, eval_eval_mul_const, eval_map, eval₂_at_apply,
    map_div₀]

theorem exists_submodule_with_bounded_rank (submodule_order_ge : valuation_submodule_existence) {K : Type} [Field K] [Algebra ℚ K] {P : ℚ[X][X]} {x y : K}
    {x₀ y₀ : ℚ} {ι : K →ₐ[ℚ] LaurentSeries ℚ} (hP : P.Monic) (hm : entropy_axioms_full P x y) (h0 : P.evalEval x₀ y₀ = 0)
    (h1 : (derivative P).evalEval x₀ y₀ ≠ 0) (hK : transcendental_extension_with_trivial_residues_heights_valuations_kahler ℚ K) (hb : hensel_lift_condition_diophantine_counting_height_bounds ι x y x₀ y₀)
    (hg : kaehler_differential_rank ℚ K = 1) (j : ℕ) : ∃ V : Submodule ℚ K, j ≤ Module.finrank ℚ V ∧ ∀ f ∈ V, valuation_ring_order_condition ι j f := by
  obtain ⟨V, hV, hf⟩ := submodule_order_ge K P x y x₀ y₀ ι hP hm h0 h1 hK hb j
  exact ⟨V, by omega, hf⟩

end valuation_submodule_rank_bound

open valuation_submodule_rank_bound in
theorem nondegenerate_root_factorization_monic_lift_counting_bound_3 (branch : power_series_hahn_embedding) (submodule_order_ge : valuation_submodule_existence) (main_result_15 : order_ge_submodule)
    (fraction : integral_dependence_and_valuation) (line : transcendence_degree_zero_condition) : valuation_submodule_rank_bound := by
  intro K _ _ P x y x₀ y₀ n J T hP hm hg total_coeff_degree h0 h1 hT
  obtain ⟨hK, ι, hb⟩ := branch K P x y x₀ y₀ hP hm h0 h1
  rcases main_result_15 K ι hK (exists_submodule_with_bounded_rank submodule_order_ge hP hm h0 h1 hK hb hg) with
    ⟨s, -, -, hs⟩ | ⟨u, v, c, hu, boolean_component_weight, height_bounded_of_strict, preservation, hc3, hcs, huv⟩
  · have := line K s hK hs
    omega
  have hu3 : valuation_ring_order_condition ι 3 u := ⟨by have := hu.1; push_cast at this ⊢; omega, hu.2⟩
  obtain ⟨A₁, B₁, hA₁, hB₁⟩ := fraction K P x y _ n hP hm hK total_coeff_degree (vf_level_m_submodule_bound hb hu3)
  obtain ⟨A₂, B₂, hA₂, hB₂⟩ := fraction K P x y _ n hP hm hK total_coeff_degree (vf_level_m_submodule_bound hb boolean_component_weight)
  have hn : 1 ≤ n := hm.natDegree_pos.trans_le total_coeff_degree.1
  have hN : (n + 2) ^ 3 + (n + 2) ^ 3 + 3 ≤ (n + 2) ^ 4 := by
    have h_exp_lower_bound : 3 ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : 3 * (n + 2) ^ 3 ≤ (n + 2) ^ 4 := by
      rw [show (n + 2) ^ 4 = (n + 2) * (n + 2) ^ 3 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  set B := B₁ * B₂ * (X - C x₀) ^ 3 with b_def
  set A := A₁ * C B₂ with ha_def_2
  set A' := A₂ * C B₁ with def_a_prime
  have hfA : bounded_degree_poly_pair (fun _ => True) P.natDegree ((n + 2) ^ 4) A B :=
    approx_condition_multiply_by_C hA₁ hA₂.2.2.1 hA₂.2.2.2.1 hN
  have h_integral_6 : bounded_degree_poly_pair (fun _ => True) P.natDegree ((n + 2) ^ 4) A' B := by
    have h := approx_condition_multiply_by_C (x₀ := x₀) hA₂ hA₁.2.2.1 hA₁.2.2.2.1 hN
    rwa [mul_comm B₂ B₁] at h
  have hB0 : B ≠ 0 := hfA.2.2.1
  have hAx : aevalAeval x y A = aevalAeval x y (C B) * u := by
    rw [ha_def_2, map_mul, ← hB₁, aevalAeval_C, aevalAeval_C, b_def]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
    ring
  have aeval_eq_prod : aevalAeval x y A' = aevalAeval x y (C B) * v := by
    rw [def_a_prime, map_mul, ← hB₂, aevalAeval_C, aevalAeval_C, b_def]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
    ring
  have intro_hypothesis_5 : ∀ r : ℚ, (aevalAeval x y : ℚ[X][X] →ₐ[ℚ] K).toRingHom (C (C r)) = algebraMap ℚ K r := fun r => by
    simp
  have hQ : aevalAeval x y (auxiliary_bivariate_expression A A' B c) = 0 := by
    have h := auxiliary_bivariate_ring_hom_evaluation _ intro_hypothesis_5 hc3 hAx aeval_eq_prod
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    rw [h, huv, sub_self, mul_zero]
  have log_height_division_bound := monic_divisibility_from_root hP hm hQ
  obtain ⟨e, he, H_product_rule⟩ := monic_separable_cubic_factorization preservation hc3 hcs
  set f := algebraMap ℚ (AlgebraicClosure ℚ)
  let E : Finset ℚ := (T.image Prod.fst).filter (fun r => B.eval r = 0)
  refine ⟨A.map (mapRingHom f), A'.map (mapRingHom f), B.map f, e, E, approx_condition_map_field_extension hfA, approx_condition_map_field_extension h_integral_6, ?_,
    he, fun _ => trivial, ?_, ?_⟩
  · intro c' h
    have hlc : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hB0
    have hc' : c' = f ((A.coeff 0).coeff B.natDegree / B.leadingCoeff) := by
      have h' := congrArg (fun p : (AlgebraicClosure ℚ)[X][X] => (p.coeff 0).coeff B.natDegree) h
      simp only [coeff_map, coe_mapRingHom, coeff_C_zero, coeff_C_mul] at h'
      rw [map_div₀, h', ← leadingCoeff, mul_div_cancel_right₀ _ ((map_ne_zero f).2 hlc)]
    set q := (A.coeff 0).coeff B.natDegree / B.leadingCoeff
    have h_a_le_bound : A = C (C q * B) := by
      apply Polynomial.map_injective (mapRingHom f) (Polynomial.map_injective f f.injective)
      rw [h, hc']
      simp [Polynomial.map_mul]
    have hb_ne_zero : aeval x B ≠ 0 := fun h0 => hm.transcendental ⟨B, hB0, h0⟩
    have hu' : u = algebraMap ℚ K q := by
      have h' := hAx
      rw [h_a_le_bound, aevalAeval_C, aevalAeval_C, map_mul, aeval_C, mul_comm] at h'
      exact (mul_left_cancel₀ hb_ne_zero h').symm
    have hC : algebraMap ℚ (LaurentSeries ℚ) q = HahnSeries.C q :=
      DFunLike.congr_fun (RingHom.ext_rat (algebraMap ℚ (LaurentSeries ℚ)) (HahnSeries.C : ℚ →+* LaurentSeries ℚ)) q
    rw [hu', AlgHom.commutes, hC, HahnSeries.order_C] at height_bounded_of_strict
    omega
  · calc E.card ≤ B.roots.toFinset.card := Finset.card_le_card fun r hr => by
          have hr' := (Finset.mem_filter.1 hr).2
          simpa [Multiset.mem_toFinset, mem_roots hB0] using hr'
      _ ≤ B.roots.card := Multiset.toFinset_card_le _
      _ ≤ B.natDegree := card_roots' B
      _ ≤ (n + 2) ^ 4 := hfA.2.2.2.1
  · intro z hz h_z_bounded
    have h_indexed_eq : B.eval z.1 ≠ 0 := fun h => h_z_bounded (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hz, h⟩)
    refine ⟨?_, ?_⟩
    · rw [← eq_ratCast f, eval_map, eval₂_at_apply]
      exact (map_ne_zero f).2 h_indexed_eq
    · rw [eval_eval_commutes_with_algebra_map, eval_eval_commutes_with_algebra_map, ← H_product_rule, eval_map, eval₂_at_apply, ← map_pow]
      congr 1
      have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ r : ℚ, evalEvalRingHom z.1 z.2 (C (C r)) = algebraMap ℚ ℚ r := fun r => by simp
      have hCB : evalEvalRingHom z.1 z.2 (C B) = B.eval z.1 := by simp
      have h_exists_poly : ∀ D : ℚ[X][X], evalEvalRingHom z.1 z.2 D =
          evalEvalRingHom z.1 z.2 (C B) * (D.evalEval z.1 z.2 / B.eval z.1) := fun D => by
        rw [hCB, coe_evalEvalRingHom, mul_div_cancel₀ _ h_indexed_eq]
      have h := auxiliary_bivariate_ring_hom_evaluation _ homogeneous_form_eval_diophantine_approximation_main_2 hc3 (h_exists_poly A) (h_exists_poly A')
      rw [← modByMonic_add_div (auxiliary_bivariate_expression A A' B c) P, log_height_division_bound, zero_add, map_mul, coe_evalEvalRingHom,
        (hT z hz).2.2, zero_mul, evalEval_C] at h
      have h3 := (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero 3 h_indexed_eq)
      rw [sub_eq_zero] at h3
      rw [h3, coe_aeval_eq_eval]

end valuation_height_bounds_4.diophantine_counting_height_bounds.number_field_p_adic_transfer
