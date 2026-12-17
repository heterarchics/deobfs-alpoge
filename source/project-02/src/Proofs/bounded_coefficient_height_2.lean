module
public import Proofs.valuation_height_bound
public import Proofs.iterate_growth_bounds_6
public import Proofs.aeval_annihilator_degree
public import Proofs.integral_dependence_lift
public import Proofs.weighted_sum_nonzero
public import Proofs.fast_growing_iterate_bounds
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_height_integral_dependence

theorem bounded_coefficient_polynomial_height_bound {ι : Type} [Fintype ι] {h : ℕ} (s : ι → ℤ) (hs : ∀ i, (s i).natAbs ≤ 2 ^ h) :
    bounded_height_number_field_structure (h + 1 + Fintype.card ι) (∑ i, C (s i) * X i : MvPolynomial ι ℤ) := by
  classical
  have key : ∀ u : Finset ι, bounded_height_number_field_structure (h + 1 + u.card) (∑ i ∈ u, C (s i) * X i : MvPolynomial ι ℤ) := by
    intro u
    induction u using Finset.cons_induction with
    | empty => simpa using (bounded_poly_closure_properties_holds ι ι (h + 1) 0 0 0).2.1
    | cons a u ha ih =>
      rw [Finset.sum_cons, Finset.card_cons, ← add_assoc]
      have hC := (bounded_poly_closure_properties_holds ι ι h 0 0 0).2.2.2.1 (s a) (hs a)
      have hX := (bounded_poly_closure_properties_holds ι ι 0 0 0 0).2.2.1 a
      have log_height_bound := (bounded_poly_closure_properties_holds ι ι h 1 (C (s a)) (X a)).2.2.2.2.2.2.1 hC hX
      have h_poly_closure := (bounded_poly_closure_properties_holds ι ι (h + 1) (h + 1 + u.card) (C (s a) * X a) 0).1 (by omega) log_height_bound
      exact (bounded_poly_closure_properties_holds ι ι (h + 1 + u.card) 0 (C (s a) * X a) (∑ i ∈ u, C (s i) * X i)).2.2.2.2.2.1 h_poly_closure ih
  simpa using key Finset.univ

theorem bounded_linear_combination_height {G : ℕ → ℕ} (hR : has_nat_size.number_field_p_adic_transfer G) (E : alg_indep_data_algebraic_independence_bounding) {ι : Type} [Fintype ι] {h : ℕ}
    (w : ι → E.K) (hw : ∀ i, bounded_dependence_with_constant h E.y (w i)) (s : ι → ℤ) (hs : ∀ i, (s i).natAbs ≤ 2 ^ h) :
    bounded_dependence_with_constant (G (h + 1 + Fintype.card ι)) E.y (∑ i, (s i : E.K) * w i) := by
  have h1 : bounded_height_number_field_structure (h + 1 + Fintype.card ι) (1 : MvPolynomial ι ℤ) := by
    simpa using (bounded_poly_closure_properties_holds ι ι (h + 1 + Fintype.card ι) 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  refine (hR E (h + 1 + Fintype.card ι) ι).1 w _ (fun i => evaluation_divisibility_monotone (by omega) (hw i))
    ⟨∑ i, C (s i) * X i, 1, bounded_coefficient_polynomial_height_bound s hs, h1, by simp, by simp⟩

end bounded_height_integral_dependence

open bounded_height_integral_dependence in
theorem base_case_height_bound_holds : bounded_height_integral_dependence := by
  intro G G' left_kernel_of_one_minus_eps hT hN E g ι _ w hw L _ _ x hx
  classical
  have hG := left_kernel_of_one_minus_eps.1
  have hL := hT.1
  have h_intro_var_49 := hL.2.1
  have h_intro_ctx := hL.2.2.1
  let L' := AlgebraicClosure L
  letI : CharZero L' := charZero_of_injective_algebraMap (algebraMap L L').injective
  let x' : ι → L' := fun i => algebraMap L L' (x i)
  suffices hs : zero_preserving_map w x' by
    intro f hf
    apply (algebraMap L L').injective
    rw [map_zero, ring_hom_commutes_with_aeval_adic_valuation_main_theorems (algebraMap L L')]
    exact hs f hf
  have hx' : ∀ h : MvPolynomial ι ℤ, bounded_height_number_field_structure (G' g) h → aeval w h = 0 → aeval x' h = 0 := fun h hb hw0 => by
    have := ring_hom_commutes_with_aeval_adic_valuation_main_theorems (algebraMap L L') x h
    rw [hx h hb hw0, map_zero] at this
    exact this.symm
  obtain ⟨r, ℓ, hr, hℓ, hind, hint⟩ := alg_indep_integer_combination_existence hG hL hN E g w hw
  set n := Fintype.card ι with hn
  set y : Fin r → E.K := fun k => ∑ i, (ℓ k i : E.K) * w i with hy
  set y' : Fin r → L' := fun k => ∑ i, (ℓ k i : L') * x' i with hy'
  have h_g_dominates : g ≤ G g := g_dominates_identity_bounded_complexity_framework hG g
  set g_composite_expr := G (n * G^[4] g + g + 1 + n) with h_def_11
  have hY : ∀ k, bounded_dependence_with_constant g_composite_expr E.y (y k) := fun k =>
    bounded_linear_combination_height h_intro_var_49 E w (fun i => evaluation_divisibility_monotone (Nat.le_add_left _ _) (hw.2.2 i)) (ℓ k)
      (fun i => (hℓ k i).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  have integral_bounded_dep : ∀ (h : ℕ) (u : E.K), bounded_dependence_with_constant h E.y u → IsIntegral (Algebra.adjoin ℚ (Set.range y)) u →
      ∃ P : MvPolynomial (Option (Fin r)) ℤ, bounded_height_number_field_structure ((G (h + g_composite_expr + G g + 1) + 2) ^ (r + 3)) P ∧
        aeval (fun o : Option (Fin r) => o.elim u y) P = 0 ∧
        (∀ Q : MvPolynomial (Option (Fin r)) ℚ, aeval (fun o : Option (Fin r) => o.elim u y) Q = 0 →
          P.map (Int.castRingHom ℚ) ∣ Q) ∧
        ∃ s : Finset L', s.card ≤ G (h + g_composite_expr + G g + 1) ∧
          ∀ α, aeval (fun o : Option (Fin r) => o.elim α y') P = 0 → α ∈ s := by
    intro h u hu hui
    have weighted_monomial_function : E.good_tuple_structure_truncated_gauge_approximation (h + g_composite_expr + G g + 1) (fun o : Option (Fin r) => o.elim u y) := by
      refine ⟨by have := hw.1; omega, by rw [Fintype.card_option, Fintype.card_fin]; omega, ?_⟩
      rintro (_ | k)
      · exact evaluation_divisibility_monotone (by omega) hu
      · exact evaluation_divisibility_monotone (by omega) (hY k)
    have not_indep_x : ¬ AlgebraicIndependent ℚ (fun o : Option (Fin r) => o.elim u y) := fun hi =>
      (AlgebraicIndependent.option_iff.mp hi).2 hui.isAlgebraic
    obtain ⟨R, r_nonneg, hRb, h_galois_scaling⟩ := h_intro_ctx E _ _ _ weighted_monomial_function not_indep_x
    obtain ⟨P, hPb, surj_witness, h_degree_annihilator, term_nficni⟩ := bounded_degree_annihilator_with_finite_roots y hind u hui hRb r_nonneg h_galois_scaling
    obtain ⟨s, hs, hsr⟩ := term_nficni L' y'
    exact ⟨P, hPb, surj_witness, h_degree_annihilator, s, hs, hsr⟩
  have hypothesis_name : ∀ i, ∃ P : MvPolynomial (Option (Fin r)) ℤ, aeval (fun o : Option (Fin r) => o.elim (w i) y) P = 0 ∧
      ∃ s : Finset L', s.card ≤ G (g + g_composite_expr + G g + 1) ∧
        ∀ α, aeval (fun o : Option (Fin r) => o.elim α y') P = 0 → α ∈ s := fun i => by
    obtain ⟨P, -, surj_witness, -, s, hs, hsr⟩ := integral_bounded_dep g (w i) (hw.2.2 i) (hint i)
    exact ⟨P, surj_witness, s, hs, hsr⟩
  choose exponential_nilpotent hPc sc eval2_homogeneous_scaling_compatible_embedding_lifting h_eval_scaling using hypothesis_name
  set height_bound_implications := G (g + g_composite_expr + G g + 1) with hN1
  let Spec : (ι → L') → Prop := fun v => zero_preserving_map (Sum.elim y w) (Sum.elim y' v)
  let S : Finset (ι → L') := (Fintype.piFinset sc).filter Spec
  have s_in_sublattice : ∀ v, Spec v → v ∈ S := fun v frame_derivative_formula => by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => h_eval_scaling i (v i) ?_, frame_derivative_formula⟩
    have h_sum_elim_eq_2 : (Sum.elim y w ∘ fun o : Option (Fin r) => o.elim (Sum.inr i) Sum.inl) = fun o => o.elim (w i) y := by
      funext o
      cases o <;> rfl
    have h_option_elim_eq : (Sum.elim y' v ∘ fun o : Option (Fin r) => o.elim (Sum.inr i) Sum.inl) = fun o => o.elim (v i) y' := by
      funext o
      cases o <;> rfl
    have h_aeval_eq_20 := frame_derivative_formula (rename (fun o : Option (Fin r) => o.elim (Sum.inr i) Sum.inl) (exponential_nilpotent i))
      (by rw [aeval_rename, h_sum_elim_eq_2]; exact hPc i)
    rw [aeval_rename, h_option_elim_eq] at h_aeval_eq_20
    exact h_aeval_eq_20
  have h_encard_le_card : S.card ≤ height_bound_implications ^ n :=
    (Finset.card_filter_le _ _).trans (by
      rw [Fintype.card_piFinset]
      exact (Finset.prod_le_pow_card _ _ _ fun i _ => eval2_homogeneous_scaling_compatible_embedding_lifting i).trans_eq (by rw [Finset.card_univ]))
  by_cases hxS : Spec x'
  · intro f hf
    have := hxS (rename Sum.inr f) (by rw [aeval_rename]; exact hf)
    rwa [aeval_rename] at this
  exfalso
  have kernel_nonzero : ∀ d ∈ S.image (fun v => v - x'), d ≠ 0 := by
    intro d hd h0
    obtain ⟨v, frame_derivative_formula, rfl⟩ := Finset.mem_image.mp hd
    apply hxS
    rw [← sub_eq_zero.mp h0]
    exact (Finset.mem_filter.mp frame_derivative_formula).2
  obtain ⟨t, ht, htS⟩ := exists_weighted_sum_nonzero _ kernel_nonzero
  have product_valuation_bound_relation_valuation_construction : ∀ i, ((t i : ℤ)).natAbs ≤ 2 ^ (n * height_bound_implications) := fun i => by
    rw [Int.natAbs_natCast]
    calc t i ≤ (S.image fun v => v - x').card := ht i
      _ ≤ S.card := Finset.card_image_le
      _ ≤ height_bound_implications ^ n := h_encard_le_card
      _ ≤ (2 ^ height_bound_implications) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
      _ = 2 ^ (n * height_bound_implications) := by rw [← pow_mul, mul_comm]
  set poly_size_bound : ι → ℤ := fun i => (t i : ℤ) with h_height_pair_u_one
  set u : E.K := ∑ i, (poly_size_bound i : E.K) * w i with h_u_exists_2
  have hu : bounded_dependence_with_constant (G (n * height_bound_implications + g + 1 + n)) E.y u :=
    bounded_linear_combination_height h_intro_var_49 E w (fun i => evaluation_divisibility_monotone (Nat.le_add_left _ _) (hw.2.2 i)) poly_size_bound
      (fun i => (product_valuation_bound_relation_valuation_construction i).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  have hcast : ∀ z : ℤ, IsIntegral (Algebra.adjoin ℚ (Set.range y)) (z : E.K) := fun z => by
    simpa using (isIntegral_algebraMap (R := Algebra.adjoin ℚ (Set.range y)) (A := E.K) (x := (z : _)))
  have hui : IsIntegral (Algebra.adjoin ℚ (Set.range y)) u :=
    IsIntegral.sum _ fun i _ => (hcast (poly_size_bound i)).mul (hint i)
  obtain ⟨P, hPb, surj_witness, h_degree_annihilator, -⟩ := integral_bounded_dep _ u hu hui
  let F : Option (Fin r) → MvPolynomial ι ℤ := fun o => o.elim (∑ i, C (poly_size_bound i) * X i) fun k => ∑ i, C (ℓ k i) * X i
  have hcomp : ∀ {A : Type} [CommRing A] (z : ι → A), aeval z (aeval F P) = aeval (fun o => aeval z (F o)) P :=
    fun z => by rw [← AlgHom.comp_apply, comp_aeval]
  have h_nested_poly_bounded : (fun o => aeval w (F o)) = fun o : Option (Fin r) => o.elim u y := by
    funext o
    cases o <;> simp [F, u, y]
  have h_nonzero_16 : (fun o => aeval x' (F o)) = fun o : Option (Fin r) => o.elim (∑ i, (poly_size_bound i : L') * x' i) y' := by
    funext o
    cases o <;> simp [F, y']
  have sl2_lower_nonzero : aeval w (aeval F P) = 0 := by rw [hcomp, h_nested_poly_bounded]; exact surj_witness
  have h_bounded_poly : bounded_height_number_field_structure (G' g) (aeval F P) := by
    have hF : ∀ o, bounded_height_number_field_structure (n * height_bound_implications + n * G^[4] g + g + 1 + n) (F o) := by
      rintro (_ | k)
      · refine (bounded_poly_closure_properties_holds ι ι _ _ (F none) 0).1 ?_ (bounded_coefficient_polynomial_height_bound poly_size_bound product_valuation_bound_relation_valuation_construction)
        rw [← hn]
        have := Nat.le_add_right (n * height_bound_implications) (n * G^[4] g)
        omega
      · refine (bounded_poly_closure_properties_holds ι ι _ _ (F (some k)) 0).1 ?_ (bounded_coefficient_polynomial_height_bound (ℓ k) (hℓ k))
        rw [← hn]
        have := Nat.le_add_left (n * G^[4] g) (n * height_bound_implications)
        omega
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_aeval_zero_9, -⟩ :=
      bounded_poly_closure_properties_holds (Option (Fin r)) ι ((G (G (n * height_bound_implications + g + 1 + n) + g_composite_expr + G g + 1) + 2) ^ (r + 3))
        (n * height_bound_implications + n * G^[4] g + g + 1 + n) P P
    refine (bounded_poly_closure_properties_holds ι ι _ _ (aeval F P) 0).1 ?_ (h_aeval_zero_9 hPb F hF)
    obtain ⟨hlt, -, -, hmono, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, -, -, -, h_iterate_bound_42, -, -⟩ := growth_hierarchy_axioms_holds G hG
    have up : ∀ {a i j : ℕ}, a ≤ G^[i] g → i ≤ j → a ≤ G^[j] g := fun ha hij => ha.trans (hmono _ _ g g hij le_rfl)
    have A : ∀ i {a b : ℕ}, a ≤ G^[i] g → b ≤ G^[i] g → a + b ≤ G^[i + 1] g :=
      fun i a b ha hb => (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat i g a b ha hb).1
    have M : ∀ i {a b : ℕ}, a ≤ G^[i] g → b ≤ G^[i] g → a * b ≤ G^[i + 1] g :=
      fun i a b ha hb => (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat i g a b ha hb).2.1
    have divisibility_constraints_full : ∀ i {a b : ℕ}, a ≤ G^[i] g → b ≤ G^[i] g → a ^ b ≤ G^[i + 1] g :=
      fun i a b ha hb => (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat i g a b ha hb).2.2.1
    have quasi_regular_sequence : ∀ i {a : ℕ}, a ≤ G^[i] g → G a ≤ G^[i + 1] g := fun i a ha => (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat i g a a ha ha).2.2.2.2.2
    have four_element_fin_vector : 4 ≤ G^[1] g := by
      refine le_trans ?_ (hG.2 g)
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have card_le_pow_self : ∀ c ≤ 4, ∀ i, 1 ≤ i → c ≤ G^[i] g := fun c hc i hi => up (hc.trans four_element_fin_vector) hi
    have iterate_le_self : g ≤ G^[0] g := le_rfl
    have n_le_iterate : n ≤ G^[0] g := hw.2.1
    have h_g_le_iter : G g ≤ G^[1] g := le_rfl
    have h_r_le_iter : r ≤ G^[1] g := hr
    have counting_function_upper_bound_choice_cardinality_bounds : n * G^[4] g ≤ G^[5] g := M 4 (up n_le_iterate (by norm_num)) le_rfl
    have height_plus_one_le_two_pow_bit : n * G^[4] g + g ≤ G^[6] g := A 5 counting_function_upper_bound_choice_cardinality_bounds (up iterate_le_self (by norm_num))
    have bit_length_le_threshold : n * G^[4] g + g + 1 ≤ G^[7] g := A 6 height_plus_one_le_two_pow_bit (card_le_pow_self 1 (by norm_num) 6 (by norm_num))
    have not_dvd_eight : n * G^[4] g + g + 1 + n ≤ G^[8] g := A 7 bit_length_le_threshold (up n_le_iterate (by norm_num))
    have box_nat : g_composite_expr ≤ G^[9] g := quasi_regular_sequence 8 not_dvd_eight
    have field_descent_valuation_2 : g + g_composite_expr ≤ G^[10] g := A 9 (up iterate_le_self (by norm_num)) box_nat
    have lie_algebra_decomp : g + g_composite_expr + G g ≤ G^[11] g := A 10 field_descent_valuation_2 (up h_g_le_iter (by norm_num))
    have action_preserves_subspace_and_rank : g + g_composite_expr + G g + 1 ≤ G^[12] g := A 11 lie_algebra_decomp (card_le_pow_self 1 (by norm_num) 11 (by norm_num))
    have height_iterate_bound : height_bound_implications ≤ G^[13] g := quasi_regular_sequence 12 action_preserves_subspace_and_rank
    have h_iterate_bound_18 : n * height_bound_implications ≤ G^[14] g := M 13 (up n_le_iterate (by norm_num)) height_iterate_bound
    have field_special_element_in_closure : n * height_bound_implications + g ≤ G^[15] g := A 14 h_iterate_bound_18 (up iterate_le_self (by norm_num))
    have iterated_growth_bound : n * height_bound_implications + g + 1 ≤ G^[16] g := A 15 field_special_element_in_closure (card_le_pow_self 1 (by norm_num) 15 (by norm_num))
    have h_height_bound_35 : n * height_bound_implications + g + 1 + n ≤ G^[17] g := A 16 iterated_growth_bound (up n_le_iterate (by norm_num))
    have h_extended_model : G (n * height_bound_implications + g + 1 + n) ≤ G^[18] g := quasi_regular_sequence 17 h_height_bound_35
    have h_growth_bound_6 : G (n * height_bound_implications + g + 1 + n) + g_composite_expr ≤ G^[19] g := A 18 h_extended_model (up box_nat (by norm_num))
    have h_growth_bound_8 : G (n * height_bound_implications + g + 1 + n) + g_composite_expr + G g ≤ G^[20] g := A 19 h_growth_bound_6 (up h_g_le_iter (by norm_num))
    have w_iterate_bound : G (n * height_bound_implications + g + 1 + n) + g_composite_expr + G g + 1 ≤ G^[21] g := A 20 h_growth_bound_8 (card_le_pow_self 1 (by norm_num) 20 (by norm_num))
    have iterate_bound_6 : G (G (n * height_bound_implications + g + 1 + n) + g_composite_expr + G g + 1) ≤ G^[22] g := quasi_regular_sequence 21 w_iterate_bound
    have l23 : G (G (n * height_bound_implications + g + 1 + n) + g_composite_expr + G g + 1) + 2 ≤ G^[23] g :=
      A 22 iterate_bound_6 (card_le_pow_self 2 (by norm_num) 22 (by norm_num))
    have h_iterate_bound_43 : r + 3 ≤ G^[23] g := up (A 1 h_r_le_iter (card_le_pow_self 3 (by norm_num) 1 le_rfl)) (by norm_num)
    have iterated_g_bound : (G (G (n * height_bound_implications + g + 1 + n) + g_composite_expr + G g + 1) + 2) ^ (r + 3) ≤ G^[24] g := divisibility_constraints_full 23 l23 h_iterate_bound_43
    have h_iterated_bound_4 : n * height_bound_implications + n * G^[4] g ≤ G^[15] g := A 14 h_iterate_bound_18 (up counting_function_upper_bound_choice_cardinality_bounds (by norm_num))
    have div_sixteen : n * height_bound_implications + n * G^[4] g + g ≤ G^[16] g := A 15 h_iterated_bound_4 (up iterate_le_self (by norm_num))
    have h_graeme_le_g : n * height_bound_implications + n * G^[4] g + g + 1 ≤ G^[17] g := A 16 div_sixteen (card_le_pow_self 1 (by norm_num) 16 (by norm_num))
    have h_iterated_bound_10 : n * height_bound_implications + n * G^[4] g + g + 1 + n ≤ G^[18] g := A 17 h_graeme_le_g (up n_le_iterate (by norm_num))
    have h_applied_17 := M 24 iterated_g_bound (up h_iterated_bound_10 (by norm_num))
    have a_apply := A 25 (up iterated_g_bound (by norm_num)) h_applied_17
    calc _ ≤ G^[26] g := a_apply
      _ ≤ G^[99] g := hmono 26 99 g g (by norm_num) le_rfl
      _ ≤ iterated_99_composition G g := by simpa using h_iterate_bound_42 1 (by norm_num) g
      _ ≤ G' g := by simpa using left_kernel_of_one_minus_eps.2 g
  have hhx := hx' _ h_bounded_poly sl2_lower_nonzero
  rw [← AlgHom.comp_apply, comp_aeval, h_nonzero_16] at hhx
  obtain ⟨v, frame_derivative_formula, hvt⟩ := algebraic_independent_extension_bounded_height_integral_dependence y hind w hint poly_size_bound (P.map (Int.castRingHom ℚ))
    (by rw [aeval_map_int_compat]; exact surj_witness) h_degree_annihilator y' _ (by
      rw [aeval_map_int_compat]
      have e : algebraMap ℤ L' = Int.castRingHom L' := RingHom.ext_int _ _
      rw [aeval_def, e] at hhx
      simpa only [aeval_def, algebraMap_int_eq] using hhx)
  refine htS (v - x') (Finset.mem_image_of_mem _ (s_in_sublattice v frame_derivative_formula)) ?_
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  simpa [poly_size_bound] using hvt

end valuation_height_bounds_3.derivation_height_main
