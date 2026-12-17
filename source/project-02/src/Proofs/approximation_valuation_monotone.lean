module
public import Proofs.geometric_height_statements
public import Proofs.wronskian_divisibility_bound
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements.lift_preserves_property_alt
open diophantine_approximation_height_bounds NumberField Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds bounded_height_framework.V.extended_scheme_height_properties
open bounded_height_framework.distance_completeness bounded_height_framework.distance_completeness.germ_implication_e

private theorem divisibility_monotone_in_degree_divisibility_degree_wronskian_bound {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, frame_derivative_formula⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, frame_derivative_formula⟩

private theorem pair_approximation_monotone_in_degree {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : pair_good_condition g P T) : pair_good_condition g' P T := by
  obtain ⟨hM, hind, hx, hB⟩ := hP
  exact ⟨hM.trans h, hind, fun c => divisibility_monotone_in_degree_divisibility_degree_wronskian_bound h (hx c),
    fun j => ⟨(hB j).1.trans h, (hB j).2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩⟩

private theorem val_agrees_with_phi_height_bound_roth_theorem_2 {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {a : K} (ha : a ∈ z.A) :
    z.val a = z.φ ⟨a, ha⟩ := by
  simp [pointed_stalk_hom.val, ha]

private theorem valuation_is_multiplicative_approximation_valuation_monotonicity {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {a c : K} (ha : a ∈ z.A)
    (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z ha, val_agrees_with_phi_height_bound_roth_theorem_2 z hc, val_agrees_with_phi_height_bound_roth_theorem_2 z (z.A.mul_mem ha hc)]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem valuation_preserves_powers_valuation_preservation_and_aeval_scaling {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {a : K} (ha : a ∈ z.A) (e : ℕ) :
    z.val (a ^ e) = z.val a ^ e := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z ha, val_agrees_with_phi_height_bound_roth_theorem_2 z (z.A.pow_mem ha e)]
  exact map_pow z.φ ⟨a, ha⟩ e

private theorem norm_preserves_powers (hPL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F] (w : valuation_subring_data_reduced_basis_valuation F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  have hl := (hPL F).1 w
  induction e with
  | zero =>
    have h1 := (hl 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hl 1 1).2.2.2.1).1 h)
    rw [mul_one] at h1
    rw [pow_zero, pow_zero]
    exact (mul_right_eq_self₀.mp h1.symm).resolve_right h0
  | succ k ih => rw [pow_succ, (hl _ _).1, ih, pow_succ]

private theorem bound_monotone_in_exponent_height_bound_valuation_framework (hPL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F] (w : valuation_subring_data_reduced_basis_valuation F) {a c : ℕ}
    (h : a ≤ c) : w.bound (nat_factorial a) ≤ w.bound (nat_factorial c) := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : nat_factorial c = nat_factorial a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (hPL F).2.1 w
  rw [he, (hl (nat_factorial a) ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (hl (nat_factorial a) 1).1) (hl ⟨m, hm0⟩ 1).1

theorem iterated_approximation_bound_approximation_valuation_monotonicity {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hL : has_nat_size.entropy_admissibility G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : pair_good_condition g P T) (hT : constructible_set_conclusion_bundle.pair_orthogonality_condition P T) {c : P.K} {e : ℕ} (he : e ≤ g)
    (hc : bounded_dependence_with_constant g (P.x ∘ T) c) {u : Fin P.n → P.K} (hu : ∀ l, bounded_dependence_with_constant (G g) (P.x ∘ T) (u l)) :
    bounded_dependence_with_constant (G^[4] g) (P.x ∘ T) (P.determinant_ratio u) ∧
      bounded_dependence_with_constant (G^[6] g) (P.x ∘ T) (c * P.determinant_ratio u ^ e) := by
  classical
  let E : alg_indep_data_algebraic_independence_bounding := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hg1 : g ≤ G g := hG.le_iterate_self 1 g
  have hx0 : bounded_dependence_with_constant g (P.x ∘ T) (P.x 0) := hP.2.2.1 0
  have left_kernel_of_one_minus_eps : bounded_dependence_with_constant (G^[4] g) (P.x ∘ T) (P.determinant_ratio u) :=
    (approximation_quadruple_iterate hG hL (pair_approximation_monotone_in_degree hg1 hP) hT (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound hg1 hx0) hu).1
  refine ⟨left_kernel_of_one_minus_eps, ?_⟩
  have h0 : bounded_dependence_with_constant (G^[4] g) (P.x ∘ T) (0 : P.K) := by
    rw [Function.iterate_succ_apply']
    have h := (hL.1 E (G^[3] g) _ _ (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (hG.le_iterate_self 3 g) hx0)
      (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (hG.le_iterate_self 3 g) hx0)).2.2.2.2.2 0 (by simp)
    rw [Int.cast_zero] at h
    exact h
  have house_pow_le_pow_house : bounded_dependence_with_constant (G^[5] g) (P.x ∘ T) (P.determinant_ratio u ^ e) := by
    have det_bound_divisibility := (hL.2.1 E (G^[4] g) (Fin e)).2 (Matrix.diagonal fun _ : Fin e => P.determinant_ratio u)
      (by rw [Fintype.card_fin]; exact he.trans (hG.le_iterate_self 4 g)) fun i j => by
        rw [Matrix.diagonal_apply]
        split_ifs
        · exact left_kernel_of_one_minus_eps
        · exact h0
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at det_bound_divisibility
    rw [Function.iterate_succ_apply']
    exact det_bound_divisibility
  rw [Function.iterate_succ_apply']
  exact (hL.1 E (G^[5] g) _ _ (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (hG.le_iterate_self 5 g) hc) house_pow_le_pow_house).2.1

end bounded_height_framework.distance_completeness.geometric_height_bound_statements.lift_preserves_property_alt

namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements
open diophantine_approximation_height_bounds NumberField Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds bounded_height_framework.V.extended_scheme_height_properties
open bounded_height_framework.distance_completeness bounded_height_framework.distance_completeness.germ_implication_e lift_preserves_property_alt

theorem main_approximation_theorem_geometric_height_bound_statements : lift_preserves_property_alt := by
  classical
  intro hPL G G' h_inj_result hL hC wronskian_vanishing_membership hDF g P T s n e t b hP hT hs hn he ht hb corollary_Q gauss_valuation_on_polynomials F _ _ z w hz hw
  have hG := h_inj_result.1
  let E : alg_indep_data_algebraic_independence_bounding := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have h_remaining_assumption := pair_size_bounded_by_degree hP
  have hg1 : g ≤ G g := hG.le_iterate_self 1 g
  obtain ⟨h_finite_6, hSc⟩ := hC E (G g) (show Fintype.card (Fin P.n) ≤ G g by simpa using h_remaining_assumption.trans hg1)
  let S : Set P.K := {f | bounded_dependence_with_constant (G g) (P.x ∘ T) f}
  have : Fintype S := h_finite_6.fintype
  have h_card_sum_4 : Fintype.card S ≤ G^[2] g := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hSc
  let ι := {u : Fin P.n → S // P.determinant_ratio (fun l => (u l : P.K)) ≠ 0} × Fin n
  let flat_case_split : ι → P.K := fun j => b j.2 * P.determinant_ratio (fun l => (j.1.1 l : P.K)) ^ e
  let g₁ := G^[6] g
  have h_g_leq : g ≤ g₁ := hG.le_iterate_self 6 g
  have h_iterate_le_7 : G g₁ ≤ G' g := h_inj_result.le (i := 7) (Function.iterate_succ_apply' G 6 g).ge (by norm_num)
  have hsize : ∀ (u : Fin P.n → S) (i : Fin n), bounded_dependence_with_constant (G^[4] g) (P.x ∘ T) (P.determinant_ratio fun l => (u l : P.K)) ∧
      bounded_dependence_with_constant g₁ (P.x ∘ T) (b i * P.determinant_ratio (fun l => (u l : P.K)) ^ e) :=
    fun u i => iterated_approximation_bound_approximation_valuation_monotonicity hG hL hP hT he (hb i) fun l => (u l).2
  have hcard : Fintype.card ι ≤ g₁ := by
    rw [Fintype.card_prod, Fintype.card_fin]
    refine hG.up (i := 4) ?_ (by norm_num)
    refine hG.entropy_subadditive (i := 3) ((Fintype.card_subtype_le _).trans ?_) (hn.trans (hG.le_iterate_self 3 g))
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.two_pow_q_le_C (i := 2) h_card_sum_4 (h_remaining_assumption.trans (hG.le_iterate_self 2 g))
  have chi_in_weighted_set : E.good_tuple_structure_truncated_gauge_approximation g₁ t :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using h_remaining_assumption.trans h_g_leq, by simpa using hs.trans h_g_leq,
      fun l => divisibility_monotone_in_degree_divisibility_degree_wronskian_bound h_g_leq (ht l)⟩
  have hFc : E.good_tuple_structure_truncated_gauge_approximation g₁ flat_case_split :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using h_remaining_assumption.trans h_g_leq, hcard, fun j => (hsize j.1.1 j.2).2⟩
  have complex_sign_to_zmod2 : ∀ O : ValuationSubring E.K, rationals_and_elements_in_valuation_subring O t → ∃ j, 1 ≤ O.valuation (flat_case_split j) := by
    intro O hO
    obtain ⟨u, i, hu, j_squared_eq_neg_one, h1⟩ := hDF g P T s n e t b hP hT he ht hb corollary_Q gauss_valuation_on_polynomials O hO
    exact ⟨(⟨fun l => ⟨u l, hu l⟩, j_squared_eq_neg_one⟩, i), h1⟩
  have hgen : exponent_bound_membership (G g₁) E.y z := fun f hf => hz f (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound h_iterate_le_7 hf)
  obtain ⟨⟨⟨u, j_squared_eq_neg_one⟩, i⟩, hj⟩ := wronskian_vanishing_membership E g₁ (Fin s) ι t flat_case_split chi_in_weighted_set hFc complex_sign_to_zmod2 F z w hgen
    fun l => (hw l).trans (bound_monotone_in_exponent_height_bound_valuation_framework hPL w h_g_leq)
  have hGG' : G g ≤ G' g := h_inj_result.le (i := 1) (by rw [Function.iterate_one]) (by norm_num)
  refine ⟨fun l => (u l : P.K), i, fun l => divisibility_monotone_in_degree_divisibility_degree_wronskian_bound hGG' (u l).2, j_squared_eq_neg_one, ?_⟩
  have bound_le_t : b i ∈ z.A := hz _ (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (hg1.trans hGG') (hb i))
  have comap_eq_p : P.determinant_ratio (fun l => (u l : P.K)) ∈ z.A :=
    hz _ (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (h_inj_result.le (i := 4) le_rfl (by norm_num)) (hsize u i).1)
  have hl := (hPL F).1 w
  change 1 ≤ w.bound (nat_factorial (G g₁)) * w.norm (z.val (b i * P.determinant_ratio (fun l => (u l : P.K)) ^ e)) at hj
  rw [valuation_is_multiplicative_approximation_valuation_monotonicity z bound_le_t (z.A.pow_mem comap_eq_p e), (hl _ _).1, valuation_preserves_powers_valuation_preservation_and_aeval_scaling z comap_eq_p, norm_preserves_powers hPL] at hj
  have hX : 0 ≤ w.norm (z.val (b i)) * w.norm (z.val (P.determinant_ratio fun l => (u l : P.K))) ^ e :=
    mul_nonneg (hl _ 1).2.2.1 (pow_nonneg (hl _ 1).2.2.1 e)
  exact hj.trans (mul_le_mul_of_nonneg_right (bound_monotone_in_exponent_height_bound_valuation_framework hPL w h_iterate_le_7) hX)

end bounded_height_framework.distance_completeness.geometric_height_bound_statements
