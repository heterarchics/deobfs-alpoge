import Proofs.matrix_kernel_degree_bound
import Proofs.rank_bound_monotonicity
import Proofs.bounded_complex_property
import Proofs.effective_nullstellensatz_2
import Proofs.ackermann_growth_bounds
import Proofs.fast_growing_bounds_algebraic_2

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
noncomputable section
namespace fast_growing_bounds_algebraic.galois_height_and_weighted_combinations
open MvPolynomial Matrix gl_scaling_invariance K K.dependence_transfer
open tower_exp_and_integral_bounds (denominator_monotone alpha_k_is_integer zero_bounded_tower_exp_and_integral_bounds bounded_finsum bounded_finprod set_closed_under_mul_representation_galois_scaled_hom mv_poly_height_bound_mono product_card_bound_analytic_combinatorics support_card_le_bound)
open scoped Classical
variable {σ κ : Type} [Fintype σ] [Fintype κ] {R j k : ℕ}

theorem iterate_bound_by_next_a (b : growth_param_conditions R) (h : k ≤ 16384 := by omega) : tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[k] (A j R) ≤ A (j + 1) R := (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k (tower_one_lower_bound b) h).trans_eq tower_law_A.symm
omit [Fintype σ] in
theorem two_polynomial_properties_equiv (b : growth_param_conditions R) {P : MvPolynomial σ ℤ} : spectral_gap_data R P ↔ analytic_path_structure R P := and_congr_right' (forall_congr' fun m =>
  ⟨fun h => alpha_k_is_integer (K := ℤ) h (le_trans (by norm_num) b), fun h =>
    ((bounded_complex_number_property_holds_root_norm_and_integrality R _ (algebraic_element_preserved_forward (Int.castRingHom ℂ) h)).2.2.2.2.2.2 (P.coeff m) (Rat.cast_intCast _).symm).2⟩)
theorem finsupp_of_tuple (b : growth_param_conditions R) (n : Fintype.card σ ≤ R) {S : Set (MvPolynomial σ ℤ)} (h : ∀ P ∈ S, spectral_gap_data R P) : Finite S ∧ Nat.card S ≤ A 3 R := by
  have i : Function.Injective fun (P : S) (u : σ → Fin (R + 1)) => (⟨P.1.coeff (Finsupp.equivFunOnFinite.symm fun i => u i),
      Finset.mem_Icc.2 (abs_le.1 ((h P P.2).2 _))⟩ : Finset.Icc (-R : ℤ) R) := fun P Q e => Subtype.ext (MvPolynomial.ext _ _ fun m => by
    by_cases c : ∀ i, m i < R + 1
    · simpa using congrFun e fun i => ⟨m i, c i⟩
    have : ∀ P : S, P.1.coeff m = 0 := fun P => notMem_support_iff.1 fun q => c fun i => Nat.lt_succ_of_le
      ((monomial_le_degreeOf i q).trans ((degreeOf_le_totalDegree _ _).trans (h P P.2).1))
    rw [this, this])
  refine ⟨.of_injective _ i, (Nat.card_le_card_of_injective _ i).trans ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Int.card_Icc, Fintype.card_fin]
  have o : R + 1 ≤ A 1 R := ad b (j := 0) le_rfl (ring_hom_agreement_on_vanishing_elements b (a := 1) (by norm_num))
  exact nat_poly_bound_growth_bound_predicates b (.trans (by omega) (ad b o (base_three_property_automorphism_valuation_transfer le_rfl))) (nat_poly_bound_growth_bound_predicates b o (base_three_property_automorphism_valuation_transfer n))
omit [Fintype σ] in
theorem linear_combination_of_evaluations (scalar_mul_preserves_valuation : bounded_rational_solution_existence_bounded_complex_field_properties) (b : growth_param_conditions R) (n : Fintype.card κ ≤ R) {v : κ → MvPolynomial σ ℚ} (h : ∀ t m, vanishing_ideal_cone_geometry R ((v t).coeff m)) {x : κ → ℚ}
    (e : ∑ t, x t • v t = 0) {t₀ : κ} (z : x t₀ ≠ 0) : ∃ y : κ → ℤ, (∀ t, |y t| ≤ A 1 R) ∧ y t₀ < 0 ∧ ∑ t, (y t : ℚ) • v t = 0 := by
  have i : ∀ x : κ → ℚ, (∀ l ∈ Set.range fun m t => ((v t).coeff m : ℂ), l ⬝ᵥ (fun i => (x i : ℂ)) = 0) ↔ ∑ t, x t • v t = 0 := fun x => by
    rw [Set.forall_mem_range, MvPolynomial.ext_iff]
    refine forall_congr' fun m => ?_
    simp only [dotProduct, coeff_sum, coeff_smul, smul_eq_mul, show (0 : MvPolynomial σ ℚ).coeff m = 0 from rfl, mul_comm (x _)]
    norm_cast
  obtain ⟨y, ⟨one_le_y_x, y2⟩, h_zero_set_cover⟩ := (scalar_mul_preserves_valuation κ R _ b n (by rintro _ ⟨m, rfl⟩ j; exact algebraic_element_preserved_forward (Rat.castHom ℂ) (h j.1 m))).2 (X t₀)
    ((totalDegree_X t₀).trans_le (le_trans (by norm_num) b)) ⟨x, (i x).2 e, by simpa using z⟩
  obtain ⟨y, rfl⟩ : ∃ w : κ → ℤ, y = fun t => (w t : ℚ) := ⟨_, funext fun t => (Rat.coe_int_num_of_den_eq_one (y2 t).1).symm⟩
  replace y2 : ∀ t, |y t| ≤ A 1 R := fun t => by exact_mod_cast (show |(y t : ℚ)| ≤ A 1 R from (y2 t).2)
  obtain c | c := lt_or_gt_of_ne (show y t₀ ≠ 0 by simpa using h_zero_set_cover)
  exacts [⟨y, y2, c, (i _).1 one_le_y_x⟩, ⟨-y, by simpa using y2, neg_neg_of_pos c, by simpa using (i _).1 one_le_y_x⟩]
theorem effective_nullstellensatz_bound_effective_nullstellensatz_and_derivations (scalar_mul_preserves_valuation : bounded_rational_solution_existence_bounded_complex_field_properties) (B : growth_param_conditions R) (n : Fintype.card σ ≤ R) (n' : Fintype.card κ ≤ R) {f : κ → MvPolynomial σ ℤ} {b : MvPolynomial σ ℤ}
    (h : ∀ i, spectral_gap_data R (f i)) (h' : spectral_gap_data R b) (v : ∀ x : σ → ℂ, (∀ i, aeval x (f i) = 0) → aeval x b = 0) : ∃ N e : ℕ, 0 < N ∧ N ≤ A 8 R ∧ e ≤ A 8 R ∧
      ∃ c : κ → MvPolynomial σ ℤ, (∀ i, spectral_gap_data (A 8 R) (c i)) ∧ N * b ^ e = ∑ i, c i * f i := by
  have o : ∀ {j}, 1 ≤ A j R := ring_hom_agreement_on_vanishing_elements B (by norm_num)
  let q : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ := map (algebraMap ℤ ℚ)
  have adjusted_quadratic_form : Function.Injective q := map_injective _ Int.cast_injective
  have qs : ∀ P, spectral_gap_data R P → analytic_path_structure R (q P) := fun P s => ⟨(Finset.sup_mono (support_map_subset _ _)).trans s.1, fun m =>
    (congrArg (vanishing_ideal_cone_geometry R) (coeff_map (algebraMap ℤ ℚ) P m)).mpr (algebraic_element_preserved_forward (algebraMap ℤ ℚ) (((two_polynomial_properties_equiv B).1 s).2 m))⟩
  obtain rfl | z := eq_or_ne b 0
  · exact ⟨1, 1, one_pos, o, o, 0, fun _ => ⟨by simp, by simp⟩, by simp⟩
  have r : R + 1 ≤ A 1 R := ad B (j := 0) le_rfl o
  obtain ⟨c, c1, c2⟩ := Nullstellensatz_effective_bound (k := A 2 R) (f := fun i => q (f i)) n ((map_ne_zero_iff q adjusted_quadratic_form).2 z) (fun i => (qs _ (h i)).1) (qs b h').1
    (fun x m => (aeval_map_algebraMap ℚ x b).trans (v x fun i => (aeval_map_algebraMap ℚ x _).symm.trans (m i))) fun M d x s =>
      ((hermite_polynomial_family.matrix_vector_degree_bound (M := M) (b := A 2 R) (ring_hom_agreement_on_vanishing_elements B (j := 1) (by norm_num)) (Fintype.card_option.trans_le ((Nat.succ_le_succ n).trans r))
        (hermite_polynomial_family.matrix_rank_bound_by_rows (Fintype.card_unit.trans_le o) _) (fun i j => (d i j).trans r) ((ack_mono_left _ (by norm_num : 5 ≤ 6)).trans_eq tower_law_A.symm)).2 x 0
          fun i => by rw [s]; simp).imp fun y a => ⟨a.1, fun j => (a.2 j).trans_eq (mul_one _)⟩
  have u : R * A 2 R ≤ A 3 R := filter_mul_step B (base_three_property_automorphism_valuation_transfer le_rfl) le_rfl
  replace c1 : ∀ i, (c i).totalDegree ≤ A 4 R := fun i => (c1 i).trans (ad B u u)
  have h_snd_bound : ∀ i, (c i).support.card ≤ A 5 R := fun i => (support_card_le_bound (base_three_property_automorphism_valuation_transfer n) (c1 i)).trans (iterate_bound_by_next_a (k := 1) B)
  have h_inv_pow6_lower : ∑ i, (c i).support.card ≤ A 6 R := (Finset.sum_le_card_nsmul _ _ _ fun i _ => h_snd_bound i).trans (filter_mul_step B (base_three_property_automorphism_valuation_transfer n') le_rfl)
  have triple_product_of_t_minus_one_is_zero : analytic_path_structure (A 3 R) (q b ^ A 2 R) := by
    have := product_card_bound_analytic_combinatorics (R := A 2 R) (s := .range (A 2 R)) (f := fun _ => q b) (base_three_property_automorphism_valuation_transfer n) (Finset.card_range _).le fun _ _ => mv_poly_height_bound_mono (qs b h') (base_three_property_automorphism_valuation_transfer le_rfl)
    rw [Finset.prod_const, Finset.card_range] at this
    exact mv_poly_height_bound_mono this (iterate_bound_by_next_a B)
  obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := linear_combination_of_evaluations (κ := Option (Σ i, (c i).support)) (R := A 7 R) scalar_mul_preserves_valuation (tower_one_lower_bound B) (by
      simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_coe]; exact ad B h_inv_pow6_lower o)
    (v := fun t => t.elim (q b ^ A 2 R) fun t => monomial t.2.1 1 * q (f t.1)) (x := fun t => t.elim (-1) fun t => (c t.1).coeff t.2) (t₀ := none) (by
      rintro (_ | t) m
      · exact denominator_monotone (triple_product_of_t_minus_one_is_zero.2 m) (up le_rfl)
      · rw [Option.elim_some, coeff_monomial_mul', one_mul]
        split_ifs; exacts [denominator_monotone ((qs _ (h _)).2 _) (base_three_property_automorphism_valuation_transfer le_rfl), zero_bounded_tower_exp_and_integral_bounds o]) ((analytic_framework_implies_fourier_decomposition _ (fun i => q (f i)) _ _).trans (by
      rw [c2, Option.elim_none, neg_one_smul, neg_add_eq_zero]
      exact Finset.sum_congr rfl fun i _ => congrArg (· * _) ((c i).as_sum.trans (Finset.sum_coe_sort _ _).symm))) (neg_ne_zero.2 one_ne_zero)
  replace one_le_y_x : ∀ t, |y t| ≤ A 8 R := fun t => (one_le_y_x t).trans_eq (congrArg _ A_composition_law_bounded_growth_height_transcendence)
  replace h_zero_set_cover := (analytic_framework_implies_fourier_decomposition _ (fun i => q (f i)) _ fun t => (y t : ℚ)).symm.trans h_zero_set_cover
  refine ⟨(y none).natAbs, A 2 R, Int.natAbs_pos.2 y2.ne, Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (one_le_y_x none)), up le_rfl,
    fun i => ∑ m : (c i).support, monomial m.1 (y (some ⟨i, m⟩)), fun i => ⟨totalDegree_finsetSum_le fun m _ =>
      (totalDegree_monomial_le _ _).trans ((le_totalDegree m.2).trans (up (c1 i))), gamma_mul_le fun _ => one_le_y_x _⟩, adjusted_quadratic_form ?_⟩
  rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos y2.le, map_mul, map_intCast, map_pow, ← zsmul_eq_mul, neg_smul, ← Int.cast_smul_eq_zsmul ℚ,
    neg_eq_of_add_eq_zero_right h_zero_set_cover]
  simp only [q, map_sum, map_mul, map_monomial, eq_intCast]
theorem rename_coefficient_bound (b : growth_param_conditions R) (n : Fintype.card σ ≤ R) {P : MvPolynomial σ ℤ} (h : spectral_gap_data R P) :
    spectral_gap_data (A 5 R) (rename (Sum.inl : σ → σ ⊕ σ) P) ∧ spectral_gap_data (A 5 R) (formal_derivative_lift P) := by
  have o : ∀ {j}, 2 ≤ A j R := ring_hom_agreement_on_vanishing_elements b (by norm_num)
  have n' : Fintype.card (σ ⊕ σ) ≤ A 3 R := up (Fintype.card_sum.trans_le (ad b (j := 0) n n))
  have : ∀ i, analytic_path_structure (A 3 R) (pderiv i P) := fun i => by
    rw [P.as_sum, map_sum]
    refine mv_poly_height_bound_mono (tower_exp_and_integral_bounds.valuation_finsum (R := A 2 R) (up ((support_card_le_bound n h.1).trans (iterate_bound_by_next_a (j := 0) (k := 1) b))) fun m q => (two_polynomial_properties_equiv (tower_one_lower_bound b)).1 ?_) (iterate_bound_by_next_a b)
    have l := (le_totalDegree q).trans h.1
    rw [pderiv_monomial]
    refine ⟨(totalDegree_monomial_le _ _).trans (base_three_property_automorphism_valuation_transfer ((Finsupp.degree_mono tsub_le_self).trans l)), fun a => ?_⟩
    rw [coeff_monomial]
    split_ifs
    · rw [abs_mul, Nat.abs_cast]
      exact (mul_le_mul (h.2 m) (Int.ofNat_le.2 ((Finsupp.le_degree i m).trans l)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
        ((Nat.cast_mul R R).ge.trans (Int.ofNat_le.2 (filter_mul_step b (j := 1) (base_three_property_automorphism_valuation_transfer le_rfl) (base_three_property_automorphism_valuation_transfer le_rfl))))
    · simp
  exact ⟨(two_polynomial_properties_equiv (tower_one_lower_bound b)).2 (mv_poly_height_bound_mono (tower_exp_and_integral_bounds.rank_preserved_under_injective_rename Sum.inl_injective ((two_polynomial_properties_equiv b).1 h)) (base_three_property_automorphism_valuation_transfer le_rfl)), (two_polynomial_properties_equiv (tower_one_lower_bound b)).2 (mv_poly_height_bound_mono
    (tower_exp_and_integral_bounds.valuation_finsum (R := A 4 R) (base_three_property_automorphism_valuation_transfer n) fun i _ => mv_poly_height_bound_mono (tower_exp_and_integral_bounds.mv_poly_height_bound_mul n' (tower_exp_and_integral_bounds.rank_preserved_under_injective_rename Sum.inl_injective (this i)) (tower_exp_and_integral_bounds.variable_satisfies (one_le_two.trans o) _) o)
      (iterate_bound_by_next_a b)) (iterate_bound_by_next_a b))⟩

end fast_growing_bounds_algebraic.galois_height_and_weighted_combinations
