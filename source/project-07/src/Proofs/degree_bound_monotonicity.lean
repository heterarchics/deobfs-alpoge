module
public import Proofs.counting_bound_height

public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds.number_field_p_adic_transfer
open Polynomial Real IntermediateField bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.heights_valuations_kahler

namespace degree_bounds_and_monotonicity

private theorem degree_bound_from_root {k K : Type} [Field k] [Field K] [Algebra k K] {P q : k[X][X]} {x y : K}
    (h : entropy_axioms_full P x y) (hq : q.Monic) (hy : q.eval₂ (aeval x : k[X] →ₐ[k] K).toRingHom y = 0) :
    P.natDegree ≤ q.natDegree := by
  let ψ : k[X] →+* k⟮x⟯ := (aeval (AdjoinSimple.gen k x)).toRingHom
  have hψ : (algebraMap k⟮x⟯ K).comp ψ = (aeval x : k[X] →ₐ[k] K).toRingHom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [ψ]
    · simp [ψ]
  have hq' : (q.map ψ).Monic := hq.map ψ
  have bounded_integral_power_and_root : aeval y (q.map ψ) = 0 := by rw [aeval_def, eval₂_map, hψ]; exact hy
  have hint : IsIntegral k⟮x⟯ y := ⟨q.map ψ, hq', bounded_integral_power_and_root⟩
  have hle : (minpoly k⟮x⟯ y).natDegree ≤ q.natDegree := by
    rw [← hq.natDegree_map ψ]
    exact natDegree_le_of_dvd (minpoly.dvd _ y bounded_integral_power_and_root) hq'.ne_zero
  have htop : k⟮x⟯⟮y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ (k⟮x⟯⟮y⟯).restrictScalars k := by
      rw [adjoin_simple_adjoin_simple, h.adjoin_eq]
      trivial
    exact hz
  have hfin := adjoin.finrank hint
  rw [htop, IntermediateField.finrank_top'] at hfin
  rw [h.natDegree_eq, hfin]
  exact hle

private theorem irreducible {k K : Type} [Field k] [Field K] [Algebra k K] {P : k[X][X]} {x y : K} (hP : P.Monic)
    (h : entropy_axioms_full P x y) : Irreducible P := by
  rw [hP.irreducible_iff_natDegree]
  refine ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · have := h.natDegree_pos
    rw [h1, natDegree_one] at this
    omega
  · have hsum : f.natDegree + g.natDegree = P.natDegree := by rw [← hfg, hf.natDegree_mul hg]
    have bounded_integral_power_and_root := h.root
    rw [← hfg, eval₂_mul, mul_eq_zero] at bounded_integral_power_and_root
    rcases bounded_integral_power_and_root with hr | hr
    · have := degree_bound_from_root h hf hr
      omega
    · have := degree_bound_from_root h hg hr
      omega

private theorem bound_monotone_in_J {P : ℚ[X][X]} {J J' : ℝ} {T : Finset (ℚ × ℚ)} (h : bounded_height_rational_points P J T) (left_kernel_of_one_minus_eps : J ≤ J') :
    bounded_height_rational_points P J' T :=
  fun z hz => ⟨(h z hz).1.trans left_kernel_of_one_minus_eps, (h z hz).2.1.trans left_kernel_of_one_minus_eps, (h z hz).2.2⟩

private theorem natDegree_le_of_le {P : ℚ[X][X]} {n m : ℕ} (h : bounded_bivariate_polynomial P n) (hnm : n ≤ m) : bounded_bivariate_polynomial P m :=
  ⟨h.1.trans hnm, fun i => (h.2 i).trans hnm⟩

private theorem condition_monotone_in_degree_degree_bounds_and_monotonicity {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {A : k[X][X]} {B : k[X]}
    (hab : a ≤ b) (h : bounded_degree_poly_pair S d a A B) : bounded_degree_poly_pair S d b A B :=
  ⟨h.1, fun i => (h.2.1 i).trans hab, h.2.2.1, h.2.2.2.1.trans hab, h.2.2.2.2⟩

private theorem condition_monotone_in_bound_degree_bounds_and_monotonicity {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (ℚ × ℚ)}
    (hab : a ≤ b) (h : square_factorization_property S d a T) : square_factorization_property S d b T := by
  obtain ⟨A, A', B, e, E, hf, hf', h1, h2, h3, h4, h5⟩ := h
  exact ⟨A, A', B, e, E, condition_monotone_in_degree_degree_bounds_and_monotonicity hab hf, condition_monotone_in_degree_degree_bounds_and_monotonicity hab hf', h1, h2, h3, h4.trans hab, h5⟩

private theorem pow_pow_two_le (n : ℕ) : n ≤ (n + 2) ^ 4 :=
  (Nat.le_add_right n 2).trans (Nat.le_self_pow (by norm_num) _)

private theorem power_bounded_by_iterate {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (n : ℕ) : (n + 2) ^ 4 ≤ G^[2] n :=
  hG.iterate_grow_power_bound (i := 1) (by simpa using (hG.lower_tail_sup n).le)
    (by have := hG.frame_growth_lower_bound n; simp only [Function.iterate_one]; omega)

private theorem g_cubic_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (n : ℕ) : 16 * n ^ 3 ≤ G^[2] n := by
  have h0 : (16 * n ^ 3 : ℤ) ≤ ((n : ℤ) + 2) ^ 4 := by
    nlinarith [sq_nonneg ((n : ℤ) * ((n : ℤ) - 4)), sq_nonneg (n : ℤ), (Int.natCast_nonneg n)]
  have h1 : 16 * n ^ 3 ≤ (n + 2) ^ 4 := by exact_mod_cast h0
  exact h1.trans (power_bounded_by_iterate hG n)

private theorem iterate_monotone_exponent {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (n : ℕ) : G ((n + 2) ^ 4) * (n + 1) ≤ G^[4] n := by
  have a2 : G ((n + 2) ^ 4) ≤ G^[3] n := hG.iterate_bound_apply_g (power_bounded_by_iterate hG n)
  have a3 : n + 1 ≤ G^[3] n := by have := hG.sum_le_iterate_bound 3 n; omega
  exact hG.entropy_subadditive a2 a3

private theorem lift_triple_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (n : ℕ) : 3 * G (G ((n + 2) ^ 4) * (n + 1)) ≤ G^[6] n := by
  have ackermann_bound_by_A : G (G ((n + 2) ^ 4) * (n + 1)) ≤ G^[5] n := hG.iterate_bound_apply_g (iterate_monotone_exponent hG n)
  have a3 : 3 ≤ G^[5] n := by have := hG.sum_le_iterate_bound 5 n; omega
  exact hG.entropy_subadditive a3 ackermann_bound_by_A

private theorem exp_max_ratio_bound {a J : ℝ} (n : ℕ) (ha : 1 ≤ a) (left_kernel_of_one_minus_eps : 0 ≤ J) :
    exp (a * max 1 J / (a * (n + 1) + 1)) ≤ 3 * exp (J / (n + 1)) := by
  have hJ' : 0 < max 1 J := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmax : max 1 J ≤ J + 1 := max_le (by linarith) (by linarith)
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : a * max 1 J / (a * (n + 1) + 1) ≤ max 1 J / (n + 1) := by
    rw [div_le_div_iff₀ (by positivity) hn]
    nlinarith
  have h2 : max 1 J / (n + 1) ≤ J / (n + 1) + 1 := by
    rw [div_add_one hn.ne', div_le_div_iff_of_pos_right hn]
    have : (1 : ℝ) ≤ n + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    linarith
  calc exp (a * max 1 J / (a * (n + 1) + 1)) ≤ exp (J / (n + 1) + 1) := exp_le_exp.2 (h1.trans h2)
    _ = exp 1 * exp (J / (n + 1)) := by rw [exp_add, mul_comm]
    _ ≤ 3 * exp (J / (n + 1)) := mul_le_mul_of_nonneg_right exp_one_lt_three.le (exp_pos _).le

private theorem cardinality_exponential_bound_2 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (uniformly_bounded_implies_bounded_on_product : vanishing_weight_condition G) (lift_preserves_zero_set_cardinality_bound_monic_lift_counting_bound : height_and_cardinality_bounds G) {n : ℕ} {J : ℝ}
    (left_kernel_of_one_minus_eps : 0 ≤ J) {P : ℚ[X][X]} {T : Finset (ℚ × ℚ)} (hm : P.Monic) (hi : Irreducible P) (hd : bounded_bivariate_polynomial P n)
    (hz : bounded_height_rational_points P J T) (hD : square_factorization_property (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T) :
    (T.card : ℝ) ≤ (3 * G (G ((n + 2) ^ 4) * (n + 1)) : ℕ) * exp (J / (n + 1)) := by
  have hJ1 : (1 : ℝ) ≤ max 1 J := le_max_left _ _
  obtain ⟨F, _, _, hF, hDF⟩ := uniformly_bounded_implies_bounded_on_product P.natDegree ((n + 2) ^ 4) (max 1 J) T (hd.1.trans (pow_pow_two_le n)) hJ1
    (fun z hypothesis_z => ⟨(hz z hypothesis_z).1.trans (le_max_right _ _), (hz z hypothesis_z).2.1.trans (le_max_right _ _)⟩) hD
  have h_snd_eq_zero : (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) := (hG.lower_tail_sup _).le
  have hF' : G ((n + 2) ^ 4) ≤ G ((n + 2) ^ 4) * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have h_abs_bound_3 : 2 * (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) := by
    have := hG.c_plus_8_le_C (i := 0) (b := (n + 2) ^ 4) (x := (n + 2) ^ 4) (y := (n + 2) ^ 4) le_rfl le_rfl
    exact (by omega : 2 * (n + 2) ^ 4 = (n + 2) ^ 4 + (n + 2) ^ 4) ▸ this
  have h1 : (1 : ℝ) ≤ G ((n + 2) ^ 4) := by
    have := hG.frame_growth_lower_bound ((n + 2) ^ 4)
    exact_mod_cast (by omega : 1 ≤ G ((n + 2) ^ 4))
  have h_lower_bound_5 : (1 : ℝ) ≤ G ((n + 2) ^ 4) * max 1 J := by nlinarith
  have h_period_domain_exists : J ≤ G ((n + 2) ^ 4) * max 1 J := by nlinarith [le_max_right 1 J]
  have hn : n ≤ G ((n + 2) ^ 4) * (n + 1) := ((pow_pow_two_le n).trans h_snd_eq_zero).trans hF'
  have hc := lift_preserves_zero_set_cardinality_bound_monic_lift_counting_bound (G ((n + 2) ^ 4) * (n + 1)) (G ((n + 2) ^ 4) * max 1 J) P T F h_lower_bound_5 hm hi
    (natDegree_le_of_le hd hn) (bound_monotone_in_J hz h_period_domain_exists) ⟨hF.1.trans hF', hF.2⟩ (condition_monotone_in_bound_degree_bounds_and_monotonicity (h_abs_bound_3.trans hF') hDF)
  have he := exp_max_ratio_bound n h1 left_kernel_of_one_minus_eps
  push_cast at hc ⊢
  calc (T.card : ℝ) ≤ _ := hc
    _ ≤ G (G ((n + 2) ^ 4) * (n + 1)) * (3 * exp (J / (n + 1))) :=
        mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
    _ = _ := by ring

end degree_bounds_and_monotonicity

open degree_bounds_and_monotonicity in
theorem lift_monic_polynomial (model : valuation_submodule_rank_bound) (common : common_zeros_bound) (G G' : ℕ → ℕ) (hG : bounded_height_framework.V.algebraic_independence_bounding.Lift G G')
    (high : valuation_height_bounds_4.heights_valuations_kahler.zero_set_cardinality_bound_heights_valuations_kahler G) (uniformly_bounded_implies_bounded_on_product : valuation_height_bounds_4.diophantine_counting_height_bounds.number_field_p_adic_transfer.vanishing_weight_condition G)
    (lift_preserves_zero_set_cardinality_bound_monic_lift_counting_bound : height_and_cardinality_bounds G) : counting_bound_property_monic_lift_counting_bound Polynomial.Monic G' := by
  intro n J K _ _ P x y T left_kernel_of_one_minus_eps h_separation gen_bound infimum_related_value hd hprim hm hz
  have hi : Irreducible P := irreducible hm infimum_related_value
  have exp_nilpotent_intertiner : 1 ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
  have lower_bound_on_true_count : ∀ B : ℕ, T.card ≤ B → B ≤ G' n → (T.card : ℝ) ≤ G' n * exp (J / (n + 1)) := fun B h1 h2 =>
    calc (T.card : ℝ) ≤ G' n := by exact_mod_cast h1.trans h2
      _ ≤ G' n * exp (J / (n + 1)) := le_mul_of_one_le_right (Nat.cast_nonneg _) exp_nilpotent_intertiner
  by_cases hg : 2 ≤ kaehler_differential_rank ℚ K
  · refine lower_bound_on_true_count (G (n + 1)) ?_ (hG.le (hG.1.iterate_bound_apply_g (i := 1) (by simpa using hG.1.sum_le_iterate_bound 1 n)) (by norm_num))
    have h_set_eq_singleton := high n ℚ K P x y h_separation hg infimum_related_value hd hprim
    rw [Module.finrank_self] at h_set_eq_singleton
    have hsub : (↑T : Set (ℚ × ℚ)) ⊆ {p : ℚ × ℚ | P.evalEval p.1 p.2 = 0} := fun z hypothesis_z => (hz z hypothesis_z).2.2
    have h := (Set.encard_le_encard hsub).trans h_set_eq_singleton
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  have hg1 : kaehler_differential_rank ℚ K = 1 := by omega
  have hpos : 0 < P.natDegree := infimum_related_value.natDegree_pos
  by_cases h_extra_15 : ∀ z ∈ T, (derivative P).evalEval z.1 z.2 = 0
  · refine lower_bound_on_true_count (16 * n ^ 3) ?_ (hG.le (g_cubic_lower_bound hG.1 n) (by norm_num))
    have kernel_nonzero : derivative P ≠ 0 := fun h => hpos.ne' (derivative_eq_zero.1 h)
    have hlt : (derivative P).natDegree < P.natDegree := natDegree_derivative_lt hpos.ne'
    have hcoeff : ∀ i, ((derivative P).coeff i).natDegree ≤ n := by
      intro i
      rw [coeff_derivative, show ((i : ℚ[X]) + 1) = C ((i : ℚ) + 1) by simp]
      exact (natDegree_mul_C_le _ _).trans (hd.2 (i + 1))
    have hsub : (↑T : Set (ℚ × ℚ)) ⊆ {z : ℚ × ℚ | P.evalEval z.1 z.2 = 0 ∧
        (derivative P).evalEval (z.1 : ℚ) (z.2 : ℚ) = 0} := fun z hypothesis_z => ⟨(hz z hypothesis_z).2.2, by simpa using h_extra_15 z hypothesis_z⟩
    have h := (Set.encard_le_encard hsub).trans (common ℚ n P (derivative P) hm hi hd kernel_nonzero hlt hcoeff)
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  simp only [not_forall] at h_extra_15
  obtain ⟨z, hypothesis_z, norm_nonneg_z⟩ := h_extra_15
  have hD := model K P x y z.1 z.2 n J T hm infimum_related_value hg1 hd (hz z hypothesis_z).2.2 norm_nonneg_z hz
  refine (cardinality_exponential_bound_2 hG.1 uniformly_bounded_implies_bounded_on_product lift_preserves_zero_set_cardinality_bound_monic_lift_counting_bound left_kernel_of_one_minus_eps hm hi hd hz hD).trans
    (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  exact_mod_cast hG.le (lift_triple_bound hG.1 n) (by norm_num)

end valuation_height_bounds_4.diophantine_counting_height_bounds.number_field_p_adic_transfer
