module
public import Proofs.wronskian_divisibility_bound
public import Proofs.stalk_definedness_generic_point
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds bounded_height_framework.V.extended_scheme_height_properties
open bound_function_properties

private theorem divisibility_monotone_in_degree_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, fatou_component⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, fatou_component⟩

private theorem alg_hom_coeval_eq {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {a : K} (ha : a ∈ z.A) :
    z.val a = z.φ ⟨a, ha⟩ := by
  simp [pointed_stalk_hom.val, ha]

private theorem valuation_is_multiplicative_approximation_valuation_monotonicity {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {a c : K} (ha : a ∈ z.A)
    (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [alg_hom_coeval_eq z ha, alg_hom_coeval_eq z hc, alg_hom_coeval_eq z (z.A.mul_mem ha hc)]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem val_zero_valuation_derivation_defect {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) : z.val 0 = 0 := by
  rw [alg_hom_coeval_eq z z.A.zero_mem]
  exact map_zero z.φ

private theorem bound_monotone_in_exponent_height_bound_valuation_framework (hPL : norm_axioms) {F : Type} [Field F] [NumberField F] (w : surjective_valuation_structure F) {a c : ℕ}
    (h : a ≤ c) : w.bound (factorial_as_pos_nat_cone_fundamental_theory a) ≤ w.bound (factorial_as_pos_nat_cone_fundamental_theory c) := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : factorial_as_pos_nat_cone_fundamental_theory c = factorial_as_pos_nat_cone_fundamental_theory a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (hPL F).2.1 w
  rw [he, (hl (factorial_as_pos_nat_cone_fundamental_theory a) ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (hl (factorial_as_pos_nat_cone_fundamental_theory a) 1).1) (hl ⟨m, hm0⟩ 1).1

theorem implication_e_holds_valuation_wronskian_derivation_main : bound_function_properties := by
  intro hPL G G' h_inj_result hL hC wronskian_vanishing_membership g P T s t b hP hT hs ht hb hF F _ _ z w hz hw
  have hG := h_inj_result.1
  let E : alg_indep_data_algebraic_independence_bounding := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hn := pair_size_bounded_by_degree hP
  obtain ⟨h_finite_3, hSc⟩ := hC E g (show Fintype.card (Fin P.n) ≤ g by simpa using hn)
  let S : Set P.K := {f | bounded_dependence_with_constant g (P.x ∘ T) f}
  have : Fintype S := h_finite_3.fintype
  have h_card_sum_3 : Fintype.card S ≤ G g := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hSc
  let g₁ := G^[4] g
  have h_g_leq : g ≤ g₁ := hG.le_iterate_self 4 g
  have h_iterate_le_2 : G g₁ ≤ G' g := h_inj_result.le (i := 5) (Function.iterate_succ_apply' G 4 g).ge (by norm_num)
  have hsize : ∀ u : Fin P.n → S, bounded_dependence_with_constant (G^[3] g) (P.x ∘ T) (P.determinant_ratio fun i => (u i : P.K)) ∧
      bounded_dependence_with_constant (G^[4] g) (P.x ∘ T) (b * P.determinant_ratio fun i => (u i : P.K)) :=
    fun u => approximation_quadruple_iterate hG hL hP hT hb fun i => (u i).2
  have hcard : Fintype.card (Fin P.n → S) ≤ g₁ := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.up (hG.two_pow_q_le_C (i := 1) (by simpa using h_card_sum_3) (hn.trans (hG.le_iterate_self 1 g))) (by norm_num)
  have chi_in_weighted_set : E.good_tuple_structure_truncated_gauge_approximation g₁ t :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using hn.trans h_g_leq, by simpa using hs.trans h_g_leq,
      fun l => divisibility_monotone_in_degree_divisibility_degree_wronskian_bound h_g_leq (ht l)⟩
  have hFc : E.good_tuple_structure_truncated_gauge_approximation g₁ fun u : Fin P.n → S => b * P.determinant_ratio fun i => (u i : P.K) :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using hn.trans h_g_leq, hcard, fun u => (hsize u).2⟩
  have complex_sign_to_zmod2 : ∀ O : ValuationSubring E.K, rationals_and_elements_in_valuation_subring O t →
      ∃ u : Fin P.n → S, 1 ≤ O.valuation (b * P.determinant_ratio fun i => (u i : P.K)) := by
    intro O hO
    obtain ⟨u, hu, h1⟩ := hF O hO
    exact ⟨fun i => ⟨u i, hu i⟩, h1⟩
  have hgen : exponent_bound_membership (G g₁) E.y z := fun f hf => hz f (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound h_iterate_le_2 hf)
  obtain ⟨j, hj⟩ := wronskian_vanishing_membership E g₁ (Fin s) (Fin P.n → S) t _ chi_in_weighted_set hFc complex_sign_to_zmod2 F z w hgen
    fun l => (hw l).trans (bound_monotone_in_exponent_height_bound_valuation_framework hPL w h_g_leq)
  set u : Fin P.n → P.K := fun i => (j i : P.K)
  have bound_le_t : b ∈ z.A := hz b (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (h_inj_result.le (i := 0) le_rfl (by norm_num)) hb)
  have comap_eq_p : P.determinant_ratio u ∈ z.A := hz _ (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (h_inj_result.le (i := 3) le_rfl (by norm_num)) (hsize j).1)
  have l_ne_one := (hPL F).1 w
  have linear_le_tower := (hPL F).2.1 w
  have hj' : 1 ≤ w.bound (factorial_as_pos_nat_cone_fundamental_theory (G g₁)) * (w.norm (z.val b) * w.norm (z.val (P.determinant_ratio u))) := by
    rw [← (l_ne_one _ _).1, ← valuation_is_multiplicative_approximation_valuation_monotonicity z bound_le_t comap_eq_p]
    exact hj
  have hB1 : 1 ≤ w.bound (factorial_as_pos_nat_cone_fundamental_theory (G g₁)) := (linear_le_tower _ 1).1
  have hnb := (l_ne_one (z.val b) 1).2.2.1
  have disjoint_not_mem := (l_ne_one (z.val (P.determinant_ratio u)) 1).2.2.1
  have hpos : 0 < w.norm (z.val b) * w.norm (z.val (P.determinant_ratio u)) := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have corollary_Q : 0 < w.norm (z.val b) := lt_of_le_of_ne hnb fun h => by rw [← h, zero_mul] at hpos; exact lt_irrefl _ hpos
  have j_squared_eq_neg_one : 0 < w.norm (z.val (P.determinant_ratio u)) :=
    lt_of_le_of_ne disjoint_not_mem fun h => by rw [← h, mul_zero] at hpos; exact lt_irrefl _ hpos
  refine ⟨u, fun i => (j i).2, fun h0 => ?_, ?_⟩
  · rw [h0, val_zero_valuation_derivation_defect, ((l_ne_one 0 1).2.2.2.1).2 rfl] at j_squared_eq_neg_one
    exact lt_irrefl _ j_squared_eq_neg_one
  · have nonvanishing_log_representation : 0 ≤ Real.log (w.bound (factorial_as_pos_nat_cone_fundamental_theory (G g₁))) + Real.log (w.norm (z.val b)) +
        Real.log (w.norm (z.val (P.determinant_ratio u))) := by
      rw [← Real.log_mul (by positivity) corollary_Q.ne', ← Real.log_mul (by positivity) j_squared_eq_neg_one.ne']
      exact Real.log_nonneg (by rw [mul_assoc]; exact hj')
    have h_lin_form_bound := Real.log_le_log (by positivity) (bound_monotone_in_exponent_height_bound_valuation_framework hPL w h_iterate_le_2)
    linarith

end bounded_height_framework.distance_completeness
