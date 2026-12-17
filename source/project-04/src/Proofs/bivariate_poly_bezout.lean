import Mathlib
import Proofs.bivariate_poly_degree
import Proofs.bivariate_swap_degree
import Proofs.poly_eval_span_filtration

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_comparison_framework

open Polynomial

variable {L : Type} [Field L]

namespace C

theorem bivariate_eval_swap (G : L[X][X]) (y : L) :
    G.eval (Polynomial.C y) = (Bivariate.swap G).map (evalRingHom y) := by
  have hc : (evalRingHom y).comp (Polynomial.C : L →+* L[X]) = RingHom.id L :=
    RingHom.ext fun a => by simp
  induction G using Polynomial.induction_on' with
  | add p q hp hq => rw [eval_add, map_add, Polynomial.map_add, hp, hq]
  | monomial n f =>
    rw [Bivariate.swap_monomial, Polynomial.map_mul, Polynomial.map_map, hc, Polynomial.map_id,
      eval_monomial, Polynomial.map_C]
    simp

theorem natDegree_eval_const_le (G : L[X][X]) (y : L) :
    (G.eval (Polynomial.C y)).natDegree ≤ bivariate_swap_nat_degree G := by
  rw [bivariate_eval_swap]
  exact natDegree_map_le

theorem eval_const_ne_zero {m : ℕ} {product_finite_type : L[X][X]} (h : transcendental_extension_class_derivation_conductor_valuation m product_finite_type) (y : L) :
    product_finite_type.eval (Polynomial.C y) ≠ 0 := by
  rw [bivariate_eval_swap]
  exact primitive_map_nonzero (bivariate_swap_irreducible.mpr h) y

theorem roots_factorization {p : L[X]} (hp : p ≠ 0) {S : Finset L} (hS : ∀ a, a ∈ S ↔ p.eval a = 0)
    (total_coeff_degree : p.natDegree ≤ S.card) :
    p.natDegree = S.card ∧ p = Polynomial.C p.leadingCoeff * ∏ a ∈ S, (X - Polynomial.C a) := by
  have hle : S.val ≤ p.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro a ha
    exact (mem_roots hp).2 ((hS a).1 ha)
  have h1 : S.card ≤ Multiset.card p.roots := by
    simpa using Multiset.card_le_card hle
  have h2 : Multiset.card p.roots ≤ p.natDegree := card_roots' p
  have heq : S.val = p.roots := Multiset.eq_of_le_of_card_le hle (by simp only [Finset.card_val]; omega)
  have hr : Multiset.card p.roots = p.natDegree := by omega
  refine ⟨by omega, ?_⟩
  symm
  rw [Finset.prod_eq_multiset_prod, heq]
  exact C_leadingCoeff_mul_prod_multiset_X_sub_C hr

theorem det_degree_bound_box_space_evaluation {k d : ℕ} (M : Matrix (Fin k) (Fin k) L[X][X])
    (hM : ∀ i j, bivariate_swap_nat_degree (M i j) ≤ d) : bivariate_swap_nat_degree M.det ≤ k * d := by
  unfold bivariate_swap_nat_degree
  rw [Matrix.det_apply, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  rw [Units.smul_def, map_zsmul, map_prod, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (Bivariate.swap (M (σ i) i)).natDegree ≤ ∑ _i : Fin k, d :=
        Finset.sum_le_sum (fun i _ => hM _ _)
    _ = k * d := by simp

theorem sylvester_entry_degree_bound {m1 double_poly_map : ℕ} (F G : L[X][X][X]) (d : ℕ)
    (hF : ∀ k, bivariate_swap_nat_degree (F.coeff k) ≤ d) (hG : ∀ k, bivariate_swap_nat_degree (G.coeff k) ≤ d) (i j : Fin (m1 + double_poly_map)) :
    bivariate_swap_nat_degree (sylvester F G m1 double_poly_map i j) ≤ d := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hG _
    · simp [bivariate_swap_nat_degree]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hF _
    · simp [bivariate_swap_nat_degree]

end C

theorem weight_bound_via_dp {m : ℕ} {p_poly w2 : L[X][X]} (h1 : transcendental_extension_class_derivation_conductor_valuation m p_poly) (h2 : transcendental_extension_class_derivation_conductor_valuation m w2) :
    ∃ P Q : L[X], P.natDegree ≤ 3 * m ^ 2 ∧ Q.natDegree ≤ 3 * m ^ 2 ∧
      ∀ x : L, normalization_structure p_poly w2 x → Q.eval x ≠ 0 ∧ P.eval x = Q.eval x * weighted_root_sum p_poly w2 x := by
  classical
  obtain ⟨F, h_theta_zero_linear⟩ : ∃ F : L[X][X][X], F = p_poly.map (Polynomial.C : L[X] →+* L[X][X]) := ⟨_, rfl⟩
  obtain ⟨G, h_zero⟩ : ∃ G : L[X][X][X],
      G = w2.map (Polynomial.mapRingHom (Polynomial.C : L →+* L[X])) := ⟨_, rfl⟩
  obtain ⟨R, r_def⟩ : ∃ R : L[X][X], R = resultant F G (bivariate_nat_degree p_poly) (bivariate_nat_degree w2) := ⟨_, rfl⟩
  obtain ⟨n, h_degree_eq_5⟩ : ∃ n : ℕ, n = bivariate_nat_degree p_poly * bivariate_swap_nat_degree w2 := ⟨_, rfl⟩
  have hm : 1 ≤ m := le_trans h1.2.1 h1.2.2.1
  have exponential_inverse_for_level_two : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hnpos : 0 < n := h_degree_eq_5 ▸ Nat.mul_pos h1.2.2.2.1 h2.2.1
  have hF : ∀ k, bivariate_swap_nat_degree (F.coeff k) ≤ bivariate_swap_nat_degree p_poly := by
    intro k
    rw [h_theta_zero_linear, coeff_map]
    unfold bivariate_swap_nat_degree
    rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective]
    exact (C.total_degree_le_iff_coeff_degree_le.mp le_rfl) k
  have hG : ∀ k, bivariate_swap_nat_degree (G.coeff k) ≤ bivariate_swap_nat_degree p_poly := by
    intro k
    rw [h_zero, coeff_map, coe_mapRingHom]
    unfold bivariate_swap_nat_degree
    rw [Bivariate.swap_map_C, natDegree_C]
    exact Nat.zero_le _
  have hR : bivariate_swap_nat_degree R ≤ (bivariate_nat_degree p_poly + bivariate_nat_degree w2) * bivariate_swap_nat_degree p_poly := by
    rw [r_def]
    exact C.det_degree_bound_box_space_evaluation _ (C.sylvester_entry_degree_bound F G _ hF hG)
  have hbound : (bivariate_nat_degree p_poly + bivariate_nat_degree w2) * bivariate_swap_nat_degree p_poly ≤ 2 * m ^ 2 := by
    calc (bivariate_nat_degree p_poly + bivariate_nat_degree w2) * bivariate_swap_nat_degree p_poly ≤ (m + m) * m :=
          Nat.mul_le_mul (Nat.add_le_add h1.2.2.2.2 h2.2.2.2.2) h1.2.2.1
      _ = 2 * m ^ 2 := by ring
  have hQ : ∀ k, (R.coeff k).natDegree ≤ 2 * m ^ 2 := fun k =>
    (C.total_degree_le_iff_coeff_degree_le.mp (hR.trans hbound)) k
  refine ⟨Polynomial.C (n : L) * X * R.coeff n + R.coeff (n - 1), R.coeff n, ?_, ?_, ?_⟩
  · have e1 : (Polynomial.C (n : L) * X * R.coeff n).natDegree ≤ 1 + 2 * m ^ 2 :=
      natDegree_mul_le.trans (add_le_add ((natDegree_C_mul_le _ _).trans natDegree_X_le) (hQ n))
    have e2 := hQ (n - 1)
    refine (natDegree_add_le _ _).trans (max_le (by omega) (by omega))
  · have := hQ n
    omega
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨pair_zero_eq_encode_decode_state, rational_in_zmultiples_implies_zero⟩ : ∃ pair_zero_eq_encode_decode_state : L[X], pair_zero_eq_encode_decode_state = ef p_poly x := ⟨_, rfl⟩
  have h_pair_nonzero : pair_zero_eq_encode_decode_state ≠ 0 := rational_in_zmultiples_implies_zero ▸ C.primitive_map_nonzero h1 x
  obtain ⟨S1, h_s1_eq_weighted_set⟩ : ∃ S1 : Finset L, S1 = cone_set p_poly x := ⟨_, rfl⟩
  have hS1 : ∀ y, y ∈ S1 ↔ pair_zero_eq_encode_decode_state.eval y = 0 := fun y => by
    rw [h_s1_eq_weighted_set, rational_in_zmultiples_implies_zero]
    unfold cone_set
    rw [Multiset.mem_toFinset, mem_roots (rational_in_zmultiples_implies_zero ▸ h_pair_nonzero), IsRoot.def]
  have h_card_eq_degree : S1.card = bivariate_nat_degree p_poly := h_s1_eq_weighted_set ▸ hx1
  obtain ⟨-, h_factorization_8⟩ := C.roots_factorization h_pair_nonzero hS1
    (by rw [h_card_eq_degree, rational_in_zmultiples_implies_zero]; unfold ef; exact natDegree_map_le)
  obtain ⟨g, hg⟩ : ∃ g : L → L[X], ∀ y, g y = ef (Bivariate.swap w2) y := ⟨_, fun _ => rfl⟩
  have hgne : ∀ y, g y ≠ 0 := fun y => (hg y) ▸ C.primitive_map_nonzero (C.bivariate_swap_irreducible.mpr h2) y
  obtain ⟨kth_power_subalgebra_galois_action, finsupp_set_property⟩ : ∃ kth_power_subalgebra_galois_action : L → Finset L, ∀ y, kth_power_subalgebra_galois_action y = cone_set (Bivariate.swap w2) y :=
    ⟨_, fun _ => rfl⟩
  have hS2 : ∀ y x', x' ∈ kth_power_subalgebra_galois_action y ↔ (g y).eval x' = 0 := fun y x' => by
    rw [finsupp_set_property, hg]
    unfold cone_set
    rw [Multiset.mem_toFinset, mem_roots (hg y ▸ hgne y), IsRoot.def]
  have card_ge_two : ∀ y ∈ S1, (kth_power_subalgebra_galois_action y).card = bivariate_swap_nat_degree w2 := by
    intro y hy
    rw [finsupp_set_property]
    exact hx2 y (h_s1_eq_weighted_set ▸ hy)
  have h_forall_y_in_s1 : ∀ y ∈ S1,
      g y = Polynomial.C (g y).leadingCoeff * ∏ a ∈ kth_power_subalgebra_galois_action y, (X - Polynomial.C a) := fun y hy =>
    (C.roots_factorization (hgne y) (hS2 y)
      (by rw [card_ge_two y hy, hg]; unfold ef; exact natDegree_map_le)).2
  have hc : (evalRingHom x).comp (Polynomial.C : L →+* L[X]) = RingHom.id L :=
    RingHom.ext fun a => by simp
  have hF' : F.map (Polynomial.mapRingHom (evalRingHom x)) = pair_zero_eq_encode_decode_state.map Polynomial.C := by
    rw [h_theta_zero_linear, rational_in_zmultiples_implies_zero]
    unfold ef
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun a => by simp
  have hG' : G.map (Polynomial.mapRingHom (evalRingHom x)) = w2 := by
    rw [h_zero, Polynomial.map_map]
    have : (Polynomial.mapRingHom (evalRingHom x)).comp
        (Polynomial.mapRingHom (Polynomial.C : L →+* L[X])) = RingHom.id L[X] :=
      RingHom.ext fun c => by simp [hc]
    rw [this, Polynomial.map_id]
  have h_z_eval : R.map (evalRingHom x) = resultant (pair_zero_eq_encode_decode_state.map Polynomial.C) w2 (bivariate_nat_degree p_poly) (bivariate_nat_degree w2) := by
    have h := resultant_map_map F G (bivariate_nat_degree p_poly) (bivariate_nat_degree w2) (Polynomial.mapRingHom (evalRingHom x))
    rw [hF', hG', coe_mapRingHom] at h
    rw [h, r_def]
  have h_map_c_eq : pair_zero_eq_encode_decode_state.map Polynomial.C = Polynomial.C (Polynomial.C pair_zero_eq_encode_decode_state.leadingCoeff) *
      ∏ a ∈ S1, (X - Polynomial.C (Polynomial.C a)) := by
    conv_lhs => rw [h_factorization_8]
    simp [Polynomial.map_prod]
  have nat_degree_eq : (∏ a ∈ S1, (X - Polynomial.C (Polynomial.C a) : L[X][X])).natDegree = bivariate_nat_degree p_poly := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, h_card_eq_degree]
  have h_ring_map_eval : R.map (evalRingHom x) =
      Polynomial.C (pair_zero_eq_encode_decode_state.leadingCoeff ^ bivariate_nat_degree w2) * ∏ a ∈ S1, g a := by
    rw [h_z_eval, h_map_c_eq, resultant_C_mul_left]
    conv_lhs => rw [← nat_degree_eq]
    rw [resultant_prod_left S1 (fun a => (X - Polynomial.C (Polynomial.C a) : L[X][X])) w2 (bivariate_nat_degree w2)
      (by simp) le_rfl, map_pow]
    congr 1
    refine Finset.prod_congr rfl (fun a _ => ?_)
    rw [natDegree_X_sub_C, resultant_X_sub_C_left (g := w2) (n := bivariate_nat_degree w2) (r := Polynomial.C a) le_rfl, hg,
      C.bivariate_eval_swap]
    rfl
  obtain ⟨T, ht_def⟩ : ∃ T : Finset (L × L),
      T = (S1 ×ˢ S1.biUnion kth_power_subalgebra_galois_action).filter (fun p => p.2 ∈ kth_power_subalgebra_galois_action p.1) := ⟨_, rfl⟩
  have hT : ∀ p, p ∈ T ↔ p.1 ∈ S1 ∧ p.2 ∈ kth_power_subalgebra_galois_action p.1 := by
    intro p
    rw [ht_def, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨h_coeff_eq_10, _⟩, h2'⟩
      exact ⟨h_coeff_eq_10, h2'⟩
    · rintro ⟨h_coeff_eq_10, h2'⟩
      exact ⟨⟨h_coeff_eq_10, Finset.mem_biUnion.2 ⟨_, h_coeff_eq_10, h2'⟩⟩, h2'⟩
  obtain ⟨c, h_c_def_4⟩ : ∃ c : L, c = pair_zero_eq_encode_decode_state.leadingCoeff ^ bivariate_nat_degree w2 * ∏ a ∈ S1, (g a).leadingCoeff :=
    ⟨_, rfl⟩
  have h_tensor_nonzero : c ≠ 0 := by
    rw [h_c_def_4]
    exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.2 h_pair_nonzero))
      (Finset.prod_ne_zero_iff.2 fun a _ => leadingCoeff_ne_zero.2 (hgne a))
  have hres : R.map (evalRingHom x) = Polynomial.C c * ∏ p ∈ T, (X - Polynomial.C p.2) := by
    rw [h_ring_map_eval, Finset.prod_congr rfl h_forall_y_in_s1, Finset.prod_mul_distrib,
      Finset.prod_finset_product T S1 kth_power_subalgebra_galois_action hT (f := fun p => X - Polynomial.C p.2), h_c_def_4,
      map_mul, map_prod, mul_assoc]
  have hTcard : T.card = n := by
    rw [Finset.card_eq_sum_ones, Finset.sum_finset_product T S1 kth_power_subalgebra_galois_action hT]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl card_ge_two, Finset.sum_const, smul_eq_mul, h_card_eq_degree, h_degree_eq_5]
  have h_nat_degree_bound_2 : (∏ p ∈ T, (X - Polynomial.C p.2) : L[X]).Monic :=
    monic_prod_of_monic _ _ (fun p _ => monic_X_sub_C _)
  have total_coeff_degree : (∏ p ∈ T, (X - Polynomial.C p.2) : L[X]).natDegree = n := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, hTcard]
  have hnext : (∏ p ∈ T, (X - Polynomial.C p.2) : L[X]).nextCoeff = -∑ p ∈ T, p.2 :=
    prod_X_sub_C_nextCoeff (s := T) (fun p => p.2)
  have h_deg : ∀ k, (R.coeff k).eval x = (R.map (evalRingHom x)).coeff k := fun k => by
    rw [coeff_map, coe_evalRingHom]
  have hQx : (R.coeff n).eval x = c := by
    rw [h_deg, hres, coeff_C_mul, ← total_coeff_degree, h_nat_degree_bound_2.coeff_natDegree, mul_one]
  have hPx : (R.coeff (n - 1)).eval x = c * (-∑ p ∈ T, p.2) := by
    rw [h_deg, hres, coeff_C_mul, ← hnext, nextCoeff_of_natDegree_pos (by omega), total_coeff_degree]
  have hsum : ∑ p ∈ T, p.2 = ∑ y ∈ cone_set p_poly x, ∑ x' ∈ cone_set (Bivariate.swap w2) y, x' := by
    rw [Finset.sum_finset_product T S1 kth_power_subalgebra_galois_action hT, h_s1_eq_weighted_set]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [finsupp_set_property]
  refine ⟨by rw [hQx]; exact h_tensor_nonzero, ?_⟩
  rw [weighted_root_sum, ← hsum, ← h_degree_eq_5]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [hQx, hPx]
  ring

end height_comparison_framework
