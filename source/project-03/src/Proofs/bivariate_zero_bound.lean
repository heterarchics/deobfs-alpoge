module

public import Proofs.quadratic_field_height_bounds_4

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

open NumberField Module Polynomial
open valuation_height_bounds_3.heights_valuations_kahler valuation_height_bounds_3.collinear_cospherical_decomposition

variable {K : Type} [Field K]

private lemma eval_degree_one_polynomial_quadratic_field_height_bounds {R : Type*} [CommSemiring R] {p : R[X]}
    (h : p.natDegree ≤ 1) (x : R) :
    p.eval x = p.coeff 1 * x + p.coeff 0 := by
  rw [eval_eq_sum_range' (n := 2) (by omega), Finset.sum_range_succ, Finset.sum_range_one]
  ring

private lemma evalEval_bilinear_expansion {Q : K[X][X]} (hQ : bounded_bivariate_polynomial Q 1) (x y : K) :
    Q.evalEval x y = (Q.coeff 1).coeff 1 * x * y + (Q.coeff 0).coeff 1 * x +
      (Q.coeff 1).coeff 0 * y + (Q.coeff 0).coeff 0 := by
  rw [evalEval, eval_degree_one_polynomial_quadratic_field_height_bounds hQ.1, eval_add, eval_mul, eval_C,
    eval_degree_one_polynomial_quadratic_field_height_bounds (hQ.2 1), eval_degree_one_polynomial_quadratic_field_height_bounds (hQ.2 0)]
  ring

private lemma nonzero_bilinear_coefficients {Q : K[X][X]} (hQ : bounded_bivariate_polynomial Q 1) (h0 : Q ≠ 0) :
    ((Q.coeff 1).coeff 1, (Q.coeff 0).coeff 1, (Q.coeff 1).coeff 0, (Q.coeff 0).coeff 0) ≠
      (0, 0, 0, 0) := by
  intro h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hd_one_one, height_zero_one_bound, eval_sum_result, h_val_bound_10⟩ := h
  refine h0 (Polynomial.ext fun i ↦ Polynomial.ext fun j ↦ ?_)
  rw [coeff_zero, coeff_zero]
  rcases lt_or_ge 1 i with hi | hi
  · rw [coeff_eq_zero_of_natDegree_lt (hQ.1.trans_lt hi), coeff_zero]
  rcases lt_or_ge 1 j with hj | hj
  · exact coeff_eq_zero_of_natDegree_lt ((hQ.2 i).trans_lt hj)
  interval_cases i <;> interval_cases j <;> assumption

variable [NumberField K]

private lemma encard_graph_of_automorphism (σ : K ≃ₐ[ℚ] K) (S : Set K) (R : K × K → Prop) :
    {p ∈ (fun z ↦ (z, σ z)) '' S | R p}.encard = {z ∈ S | R (z, σ z)}.encard := by
  have hinj : Function.Injective fun z : K ↦ (z, σ z) := fun _ _ h ↦ congrArg Prod.fst h
  rw [← hinj.encard_image]
  congr 1
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hR⟩
    exact ⟨z, ⟨hz, hR⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hR⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hR⟩

private lemma product_diff_is_square_on_graph {σ : K ≃ₐ[ℚ] K} {S : Set K} (hS : is_square_conjugate_pair σ S)
    {p q : K × K} (hp : p ∈ (fun z ↦ (z, σ z)) '' S) (hq : q ∈ (fun z ↦ (z, σ z)) '' S) :
    IsSquare ((p.1 - q.1) * (p.2 - q.2)) := by
  obtain ⟨z, hz, rfl⟩ := hp
  obtain ⟨w, hw, rfl⟩ := hq
  obtain ⟨r, hr⟩ := hS z hz w hw
  exact ⟨r, by rw [← map_sub, hr, sq]⟩

private lemma zeros_on_graph_bounded (hswap : bivariate_swap_properties) {B n N' : ℕ}
    (h_card_avoidance : square_product_set_bound n 2 N') {σ : K ≃ₐ[ℚ] K} {S : Set K} (hK : finrank ℚ K = 2)
    (hS : is_square_conjugate_pair σ S) (hB : bounded_quadratic_roots σ S B) {Q : K[X][X]} (hQ : Irreducible Q)
    (total_coeff_degree : bounded_bivariate_polynomial Q n) :
    {p ∈ (fun z ↦ (z, σ z)) '' S | Q.evalEval p.1 p.2 = 0}.encard ≤ (B + N' : ℕ) := by
  set T := {p ∈ (fun z ↦ (z, σ z)) '' S | Q.evalEval p.1 p.2 = 0}
  obtain ⟨hiff, hss, hirr, heval⟩ := hswap K Q
  have hN' : ((N' : ℕ) : ℕ∞) ≤ (B + N' : ℕ) := by exact_mod_cast Nat.le_add_left N' B
  by_cases h2 : 2 ≤ Q.natDegree
  · exact (h_card_avoidance K Q T hK hQ h2 total_coeff_degree (fun p hp ↦ hp.2)
      fun p hp q hq ↦ product_diff_is_square_on_graph hS hp.1 hq.1).trans hN'
  by_cases h2' : 2 ≤ (Bivariate.swap Q).natDegree
  · have h_deriv_degree_le : bounded_bivariate_polynomial (Bivariate.swap Q) n := ((hswap K _).1 n).2
      ⟨((hiff n).1 total_coeff_degree).2, by rw [hss]; exact ((hiff n).1 total_coeff_degree).1⟩
    have hT := h_card_avoidance K _ (Prod.swap '' T) hK (hirr hQ) h2' h_deriv_degree_le
      (by rintro _ ⟨p, hp, rfl⟩; rw [Prod.fst_swap, Prod.snd_swap, heval]; exact hp.2)
      (by
        rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
        rw [Prod.fst_swap, Prod.snd_swap, Prod.fst_swap, Prod.snd_swap, mul_comm]
        exact product_diff_is_square_on_graph hS hp.1 hq.1)
    rw [Prod.swap_injective.encard_image] at hT
    exact hT.trans hN'
  have h_q_plus_one_bound : bounded_bivariate_polynomial Q 1 := ((hiff 1).2 ⟨by omega, by omega⟩)
  refine (le_of_eq (encard_graph_of_automorphism σ S _)).trans ?_
  refine le_trans ?_ ((hB _ _ _ _ (nonzero_bilinear_coefficients h_q_plus_one_bound hQ.ne_zero)).trans
    (by exact_mod_cast Nat.le_add_right B N'))
  refine Set.encard_le_encard fun z hz ↦ ⟨hz.1, ?_⟩
  rw [← hz.2, evalEval_bilinear_expansion h_q_plus_one_bound]

theorem main_combinatorial_implication_quadratic_field_height_bounds_2 : lift_preserves_cardinality_bound := by
  intro h_shift_degree_eq hswap height_bounds_all eval_depth_eq B n N N' h_separation_3 h_card_avoidance K _ _ σ S hK hS hB
  have hle : ((N : ℕ) : ℕ∞) + (2 * n * (B + N') : ℕ) + 1 = (N + 2 * n * (B + N') + 1 : ℕ) := by
    push_cast; rfl
  rcases le_or_gt S.encard N with hN | hN
  · exact hN.trans (by exact_mod_cast (by omega : N ≤ N + 2 * n * (B + N') + 1))
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, P, hP0, hPdeg, hoff⟩ := h_separation_3 K σ S hK hS hB hN
  obtain ⟨hinj, -, lift_exists, h_inj_component⟩ := h_shift_degree_eq K σ S a b c hab hac hbc
  set S' := row_update_pair a b c '' (S \ {c})
  have hS' : is_square_conjugate_pair σ S' := lift_exists ha hb hc hS
  obtain ⟨G, h_min_spec, find_spec_prop, all_evals_vanish⟩ := height_bounds_all K P n hP0 hPdeg
  have hon : {z ∈ S' | MvPolynomial.aeval ![z, σ z] P = 0}.encard ≤ (2 * n * (B + N') : ℕ) := by
    have h := eval_depth_eq K ((fun z ↦ (z, σ z)) '' S') n (B + N')
      (fun Q hQ total_coeff_degree ↦ zeros_on_graph_bounded hswap h_card_avoidance hK hS' (h_inj_component B hB) hQ total_coeff_degree) G h_min_spec find_spec_prop
    rw [encard_graph_of_automorphism] at h
    simpa only [all_evals_vanish] using h
  have hsplit : S' ⊆ {z ∈ S' | MvPolynomial.aeval ![z, σ z] P ≠ 0} ∪
      {z ∈ S' | MvPolynomial.aeval ![z, σ z] P = 0} := fun z hz ↦
    (em (MvPolynomial.aeval ![z, σ z] P = 0)).elim (fun h ↦ Or.inr ⟨hz, h⟩)
      fun h ↦ Or.inl ⟨hz, h⟩
  calc S.encard = (S \ {c}).encard + 1 := (Set.encard_sdiff_singleton_add_one hc).symm
    _ = S'.encard + 1 := by rw [(hinj.mono fun _ hz ↦ hz.2).encard_image]
    _ ≤ N + (2 * n * (B + N') : ℕ) + 1 := by
      gcongr
      exact (Set.encard_le_encard hsplit).trans
        ((Set.encard_union_le _ _).trans (add_le_add hoff hon))
    _ = (N + 2 * n * (B + N') + 1 : ℕ) := hle

end valuation_height_bounds_3.quadratic_field_height_bounds
