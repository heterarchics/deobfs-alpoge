module
public import Proofs.iterated_derivation_integrality
public import Proofs.absval_determinant_bounds
public import Proofs.valuation_height_properties
public import Proofs.empty_module_42
public import Proofs.fast_growing_iterate_bounds
public import Proofs.radical_height

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds UniqueFactorizationMonoid
open valuation_height_bounds_4.heights_valuations_kahler.radical_height_bounds

section Discriminant

private lemma discr_eq_resultant_formula {R : Type} [CommRing R] {f : R[X]} (hf : f.Monic)
    (hd : 0 < f.natDegree) :
    f.discr = (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) *
      resultant f (derivative f) f.natDegree (f.natDegree - 1) := by
  have h2 : ((-1 : R) ^ (f.natDegree * (f.natDegree - 1) / 2)) *
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) = 1 := by
    rw [← mul_pow]; simp
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hd), hf.leadingCoeff]
  linear_combination (-f.discr) * h2

private lemma discr_ne_zero_of_separable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {P : F[X][X]} {t y : K} (hP : entropy_axioms_full P t y) (hm : P.Monic) : P.discr ≠ 0 := by
  let L := IntermediateField.adjoin F {t}
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let φ : F[X] →+* L := (Polynomial.aeval (IntermediateField.AdjoinSimple.gen F t)).toRingHom
  have h_witness_exists : (P.map φ).Monic := hm.map φ
  have hq_exists : (P.map φ).natDegree = P.natDegree := hm.natDegree_map φ
  have hcomp : (algebraMap L K).comp φ = (Polynomial.aeval t : F[X] →ₐ[F] K).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; simp [φ]
    · simp [φ]
  have bounded_integral_power_and_root : Polynomial.aeval y (P.map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact hP.root
  have hint : IsIntegral L y := ⟨P.map φ, h_witness_exists, bounded_integral_power_and_root⟩
  have htop : IntermediateField.adjoin L {y} = ⊤ :=
    IntermediateField.restrictScalars_eq_top_iff.mp
      (by rw [IntermediateField.adjoin_simple_adjoin_simple]; exact hP.adjoin_eq)
  have total_coeff_degree : (minpoly L y).natDegree = P.natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top',
      hP.natDegree_eq]
  have h_comap_eq_2 : P.map φ = minpoly L y :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) h_witness_exists
      (minpoly.dvd L y bounded_integral_power_and_root) (by rw [hq_exists, total_coeff_degree])
  have hsep : (P.map φ).Separable :=
    h_comap_eq_2 ▸ PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have hres : resultant (P.map φ) (derivative (P.map φ)) ≠ 0 := resultant_ne_zero _ _ hsep
  intro h0
  apply hres
  have h_result_4 : resultant P (derivative P) P.natDegree (P.natDegree - 1) = 0 := by
    rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hP.natDegree_pos), h0, mul_zero]
  rw [natDegree_derivative, hq_exists, derivative_map, resultant_map_map, h_result_4, map_zero]

private lemma nat_degree_matrix_det_bound {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι F[X]) {d : ℕ} (h : ∀ i j, (M i j).natDegree ≤ d) :
    M.det.natDegree ≤ Fintype.card ι * d := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : ι, d := Finset.sum_le_sum fun i _ => h _ _
    _ = _ := by simp

private lemma discr_nat_degree_bound {F : Type} [Field F] {P : F[X][X]} {g : ℕ} (hm : P.Monic)
    (hpos : 0 < P.natDegree) (total_coeff_degree : bounded_bivariate_polynomial P g) : P.discr.natDegree ≤ 2 * g ^ 2 := by
  have h_divides : ∀ i, ((derivative P).coeff i).natDegree ≤ g := fun i => by
    rw [coeff_derivative]
    have h1 : ((i : F[X]) + 1).natDegree = 0 := by
      rw [← Nat.cast_add_one, natDegree_natCast]
    calc _ ≤ (P.coeff (i + 1)).natDegree + ((i : F[X]) + 1).natDegree := natDegree_mul_le
      _ ≤ g := by rw [h1, add_zero]; exact total_coeff_degree.2 _
  have forall_ij : ∀ i j,
      (sylvester P (derivative P) P.natDegree (P.natDegree - 1) i j).natDegree ≤ g := by
    intro i j
    induction j using Fin.addCases with
    | left j => simp only [sylvester, Matrix.of_apply, Fin.addCases_left]; split_ifs
                · exact h_divides _
                · simp
    | right j => simp only [sylvester, Matrix.of_apply, Fin.addCases_right]; split_ifs
                 · exact total_coeff_degree.2 _
                 · simp
  rw [discr_eq_resultant_formula hm hpos]
  refine natDegree_mul_le.trans ?_
  rw [show ((-1 : F[X]) ^ (P.natDegree * (P.natDegree - 1) / 2)).natDegree = 0 by
    rcases neg_one_pow_eq_or F[X] (P.natDegree * (P.natDegree - 1) / 2) with h | h <;> simp [h],
    zero_add]
  refine (nat_degree_matrix_det_bound _ forall_ij).trans ?_
  rw [Fintype.card_fin]
  have hn := total_coeff_degree.1
  calc (P.natDegree + (P.natDegree - 1)) * g ≤ (2 * g) * g := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * g ^ 2 := by ring

end Discriminant

section good_hypothesis

private def monic_poly_coeff_row (n g i : ℕ) : MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ :=
  if h : i < n then
    ∑ j : Fin (g + 1), MvPolynomial.X (some (⟨i, h⟩, j)) * MvPolynomial.X none ^ (j : ℕ)
  else if i = n then 1 else 0

private def generic_monic_poly (n g : ℕ) : (MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ)[X] :=
  ∑ i ∈ Finset.range (n + 1), C (monic_poly_coeff_row n g i) * X ^ i

private lemma coeff_eq_coeff_eval (n g i : ℕ) : (generic_monic_poly n g).coeff i = monic_poly_coeff_row n g i := by
  simp only [generic_monic_poly, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · unfold monic_poly_coeff_row
    simp only [show ¬ i < n by omega, show i ≠ n by omega, dite_false, ite_false]

private def eval_option_to_poly_ring_hom {F : Type} [Field F] (n g : ℕ) (z : Fin n × Fin (g + 1) → F) :
    MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ →+* F[X] :=
  (Polynomial.mapRingHom (MvPolynomial.aeval z).toRingHom).comp
    (MvPolynomial.optionEquivLeft ℤ (Fin n × Fin (g + 1))).toAlgHom.toRingHom

private lemma eval_option_X_some {F : Type} [Field F] (n g : ℕ) (z : Fin n × Fin (g + 1) → F)
    (c : Fin n × Fin (g + 1)) : eval_option_to_poly_ring_hom n g z (MvPolynomial.X (some c)) = C (z c) := by
  simp [eval_option_to_poly_ring_hom, MvPolynomial.optionEquivLeft_X_some]

private lemma eval_option_X_none {F : Type} [Field F] (n g : ℕ) (z : Fin n × Fin (g + 1) → F) :
    eval_option_to_poly_ring_hom n g z (MvPolynomial.X none) = X := by
  simp [eval_option_to_poly_ring_hom, MvPolynomial.optionEquivLeft_X_none]

private lemma reconstruct_monic_poly {F : Type} [Field F] {P : F[X][X]} {g : ℕ} (hm : P.Monic)
    (hg : ∀ i, (P.coeff i).natDegree ≤ g) :
    (generic_monic_poly P.natDegree g).map (eval_option_to_poly_ring_hom P.natDegree g fun c => (P.coeff c.1).coeff c.2) = P := by
  ext1 i
  rw [coeff_map, coeff_eq_coeff_eval]
  unfold monic_poly_coeff_row
  split_ifs with h1 h2
  · simp only [map_sum, map_mul, map_pow, eval_option_X_some, eval_option_X_none]
    conv_rhs => rw [(P.coeff i).as_sum_range' (g + 1) (Nat.lt_succ_of_le (hg i))]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul_X_pow_eq_monomial]
  · subst h2
    rw [map_one, hm.coeff_natDegree]
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

end good_hypothesis

section section_block_2
variable {σ : Type}

private lemma sylvester_valuation_bound_heights_valuations_kahler {b : ℕ} (f h : (MvPolynomial σ ℤ)[X]) (m k : ℕ)
    (hf : ∀ i, main_estimates_and_descent b (f.coeff i)) (hh : ∀ i, main_estimates_and_descent b (h.coeff i)) :
    ∀ i j, main_estimates_and_descent b (sylvester f h m k i j) := by
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    exacts [hh _, content_zero_bounded _]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    exacts [hf _, content_zero_bounded _]

end section_block_2

section h_section_3

private lemma coeff_valuation_bound_heights_valuations_kahler (n g i : ℕ) : main_estimates_and_descent (2 * g + 2) (monic_poly_coeff_row n g i) := by
  unfold monic_poly_coeff_row
  split_ifs with h1 h2
  · have := mv_poly_degree_sum Finset.univ _ fun (j : Fin (g + 1)) _ =>
      integrality_degree_monotone_polynomial_homogenization_lift (show 1 + (j : ℕ) * 1 ≤ g + 1 by omega)
        (product_degree_bound_homogenization_degree_bounds_2 (X_var (σ := Option (Fin n × Fin (g + 1))) (some ((⟨i, h1⟩ : Fin n), j)))
          (pow_height_mul (X_var none) (j : ℕ)))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact integrality_degree_monotone_polynomial_homogenization_lift (by omega) this
  · have := int_coeff_bounded (σ := Option (Fin n × Fin (g + 1))) (g := 0) 1 (by simp)
    rw [map_one] at this
    exact integrality_degree_monotone_polynomial_homogenization_lift (by omega) this
  · exact content_zero_bounded _

private lemma derivative_coeff_valuation_bound_heights_valuations_kahler (n g i : ℕ) (hn : n ≤ g) :
    main_estimates_and_descent (3 * g + 2) ((derivative (generic_monic_poly n g)).coeff i) := by
  rw [coeff_derivative, coeff_eq_coeff_eval]
  by_cases hi : i + 1 ≤ n
  · have hc : ((i : MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ) + 1) =
        MvPolynomial.C ((i : ℤ) + 1) := by simp
    have habs : ((i : ℤ) + 1).natAbs ≤ 2 ^ g := by
      have : ((i : ℤ) + 1).natAbs = i + 1 := by omega
      rw [this]
      exact (show i + 1 ≤ g by omega).trans Nat.lt_two_pow_self.le
    rw [hc]
    exact integrality_degree_monotone_polynomial_homogenization_lift (by omega) (product_degree_bound_homogenization_degree_bounds_2 (coeff_valuation_bound_heights_valuations_kahler n g (i + 1)) (int_coeff_bounded _ habs))
  · have : monic_poly_coeff_row n g (i + 1) = 0 := by
      unfold monic_poly_coeff_row
      simp only [show ¬ i + 1 < n by omega, show i + 1 ≠ n by omega, dite_false, ite_false]
    rw [this, zero_mul]
    exact content_zero_bounded _

variable {F : Type} [Field F] [NumberField F]

private lemma poly_height_nonneg_iterate_growth_and_height_nonneg (P : F[X][X]) : 0 ≤ max_coeff_nat_abs P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => height_nonneg_height_reduction_main_theorem _

private lemma coeff_height_le_bound (P : F[X][X]) (i j : ℕ) : ht ((P.coeff i).coeff j) ≤ max_coeff_nat_abs P := by
  unfold max_coeff_nat_abs
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · calc ht ((P.coeff i).coeff j) ≤ ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (fun _ _ => height_nonneg_height_reduction_main_theorem _) hj
        _ ≤ _ := Finset.single_le_sum
            (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
            (fun _ _ => Finset.sum_nonneg fun _ _ => height_nonneg_height_reduction_main_theorem _) hi
    · rw [notMem_support_iff.mp hj, ht_zero_valuation_height_bounds_5]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => height_nonneg_height_reduction_main_theorem _
  · rw [notMem_support_iff.mp hi, coeff_zero, ht_zero_valuation_height_bounds_5]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => height_nonneg_height_reduction_main_theorem _

private lemma discr_coeff_height_bound {P : F[X][X]} {g : ℕ} {H : ℝ} (hm : P.Monic)
    (hpos : 0 < P.natDegree) (total_coeff_degree : bounded_bivariate_polynomial P g) (hH : max_coeff_nat_abs P ≤ H) (j : ℕ) :
    ht (P.discr.coeff j) ≤ absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds 1 (2 * g * (5 * g + 2)) * (g * (g + 1) * H + 1) := by
  set n := P.natDegree with hn
  set z : Fin n × Fin (g + 1) → F := fun c => (P.coeff c.1).coeff c.2
  have hP' : (generic_monic_poly n g).map (eval_option_to_poly_ring_hom n g z) = P := reconstruct_monic_poly hm total_coeff_degree.2
  set Dg := resultant (generic_monic_poly n g) (derivative (generic_monic_poly n g)) n (n - 1)
  have hres : resultant P (derivative P) n (n - 1) = eval_option_to_poly_ring_hom n g z Dg := by
    conv_lhs => rw [← hP']
    rw [derivative_map, resultant_map_map]
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : main_estimates_and_descent (2 * g * (5 * g + 2)) Dg := by
    have := matrix_det_height _ (sylvester_valuation_bound_heights_valuations_kahler (b := 3 * g + 2) (generic_monic_poly n g)
      (derivative (generic_monic_poly n g)) n (n - 1)
      (fun i => integrality_degree_monotone_polynomial_homogenization_lift (g := 2 * g + 2) (by omega)
        (by rw [coeff_eq_coeff_eval]; exact coeff_valuation_bound_heights_valuations_kahler n g i))
      (fun i => derivative_coeff_valuation_bound_heights_valuations_kahler n g i total_coeff_degree.1))
    rw [Fintype.card_fin] at this
    refine integrality_degree_monotone_polynomial_homogenization_lift ?_ this
    have := total_coeff_degree.1
    calc (n + (n - 1)) * (3 * g + 2 + (n + (n - 1))) ≤ (2 * g) * (3 * g + 2 + 2 * g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * g * (5 * g + 2) := by ring
  have hcoeff : (eval_option_to_poly_ring_hom n g z Dg).coeff j =
      MvPolynomial.aeval z ((MvPolynomial.optionEquivLeft ℤ _ Dg).coeff j) := by
    simp [eval_option_to_poly_ring_hom]
  have h_alg_indep_apply : 0 ≤ H := (poly_height_nonneg_iterate_growth_and_height_nonneg P).trans hH
  have hz : ∑ c, ht (z c) ≤ g * (g + 1) * H := by
    calc ∑ c, ht (z c) ≤ ∑ _c : Fin n × Fin (g + 1), H :=
          Finset.sum_le_sum fun c _ => (coeff_height_le_bound P _ _).trans hH
      _ = (n : ℝ) * (g + 1) * H := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      _ ≤ g * (g + 1) * H := by gcongr; exact_mod_cast total_coeff_degree.1
  have bounded_dep_constant : ∀ q : F[X], ht (((-1 : F[X]) ^ (n * (n - 1) / 2) * q).coeff j) = ht (q.coeff j) := by
    intro q
    rcases neg_one_pow_eq_or F[X] (n * (n - 1) / 2) with h | h <;> simp [h, ht_neg_valuation_height_bounds_5]
  rw [discr_eq_resultant_formula hm hpos, hres, bounded_dep_constant, hcoeff]
  refine (height_aeval_bound_number_field (optionEquivLeft_coeff_bounded Dg homogeneous_poly_eval_bound_galois_valuation_analytic_structure j) z).trans ?_
  gcongr

end h_section_3

section Constants

private lemma lift_growth_bound_heights_valuations_kahler {G G' : ℕ → ℕ} (hL : Lift G G') {g : ℕ} (hg : 1 ≤ g) :
    absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1) ≤ G' g ∧
    absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) *
      ((2 * g ^ 2 + 1) * (absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1)) + 1)
        ≤ G' g := by
  have hG := hL.1
  have lv : ∀ {i j x : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hG.up hx hij
  have box_set : (g + 2) ^ 3 ≤ G^[1] g := by
    rw [Function.iterate_one]
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have sigma_tendsto_at_top : 10 * g ^ 2 + 4 * g + 2 ≤ G^[1] g := by
    refine le_trans ?_ box_set
    have : ((10 * g ^ 2 + 4 * g + 2 : ℕ) : ℤ) ≤ (((g + 2) ^ 3 : ℕ) : ℤ) := by
      push_cast
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ g by positivity) (sq_nonneg ((g : ℤ) - 2))]
    exact_mod_cast this
  have p1 : ∀ x, x ≤ 10 * g ^ 2 + 4 * g + 2 → x ≤ G^[1] g := fun x hx => hx.trans sigma_tendsto_at_top
  have one : ∀ i, 1 ≤ G^[i] g := fun i => hg.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg i g)
  have cc : ∀ {i n b : ℕ}, n + 1 ≤ G^[i] g → n * b + n + 1 ≤ G^[i] g →
      absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds n b ≤ G^[i + 2] g := by
    intro i n b h1 h2
    unfold absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds
    exact hG.entropy_subadditive (hG.factorial_le_iterate_succ_iterate_growth_coefficient h1) (hG.two_pow_le_next_iterate h2)
  have hc1 : absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds 1 (2 * g * (5 * g + 2)) ≤ G^[3] g :=
    cc (p1 _ (by nlinarith)) (p1 _ (by nlinarith))
  have hK1 : absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1) ≤ G^[4] g :=
    hG.entropy_subadditive hc1 (lv (p1 _ (by nlinarith)) (by norm_num))
  have hN1 : 2 * (2 * g ^ 2) + 1 + 1 ≤ G^[1] g := p1 _ (by nlinarith)
  have hNN : (2 * (2 * g ^ 2) + 1) * (2 * (2 * g ^ 2) + 1) + (2 * (2 * g ^ 2) + 1) + 1 ≤
      G^[2] g :=
    le_trans (by nlinarith) (hG.entropy_subadditive hN1 hN1)
  have implication_chain : absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) ≤ G^[4] g :=
    cc (lv hN1 (by norm_num)) hNN
  have h5 : (2 * g ^ 2 + 1) * (absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1)) ≤
      G^[5] g :=
    hG.entropy_subadditive (lv (p1 _ (by nlinarith)) (by norm_num)) hK1
  have reduction_coordinate_height_dichotomy := hG.c_plus_8_le_C h5 (one 5)
  have h7 := hG.entropy_subadditive (lv implication_chain (by norm_num)) reduction_coordinate_height_dichotomy
  exact ⟨(lv hK1 (by norm_num)).trans (hL.2 g), (lv h7 (by norm_num)).trans (hL.2 g)⟩

end Constants

theorem lift_preserves_growth_condition_heights_valuations_kahler_3 : lift_preserves_growth_condition_heights_valuations_kahler_2 := by
  intro G G' hL F K _ _ _ _ P t y g H hP hm total_coeff_degree hH
  classical
  have hpos := hP.natDegree_pos
  have hg : 1 ≤ g := hpos.trans_le total_coeff_degree.1
  have h_alg_indep_apply : 0 ≤ H := (poly_height_nonneg_iterate_growth_and_height_nonneg P).trans hH
  have hΔ := discr_ne_zero_of_separable hP hm
  have hD := discr_nat_degree_bound hm hpos total_coeff_degree
  obtain ⟨hK1, hK2⟩ := lift_growth_bound_heights_valuations_kahler hL hg
  have hc0 : (0 : ℝ) ≤ absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds 1 (2 * g * (5 * g + 2)) := by positivity
  have hcoeff : ∀ j, ht (P.discr.coeff j) ≤
      ((absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1) : ℕ) : ℝ) * (1 + H) := by
    intro j
    refine (discr_coeff_height_bound hm hpos total_coeff_degree hH j).trans ?_
    push_cast
    nlinarith [mul_nonneg hc0 h_alg_indep_apply, mul_nonneg hc0 (by positivity : (0 : ℝ) ≤ g * (g + 1))]
  refine ⟨hΔ, hD, fun j => (hcoeff j).trans ?_, radical P.discr, squarefree_radical,
    radical_dvd_self, polynomial_divides_radical_power _ _ hΔ rfl, fun j => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK1) (by linarith)
  · refine (radical_coeff_bound P.discr hΔ hD hcoeff j).trans ?_
    have h2 : ((absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) *
        ((2 * g ^ 2 + 1) * (absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1)) + 1)
          : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hK2
    have implication_chain : (0 : ℝ) ≤ absolute_value_height_bounds.factorial_power_bound_absolute_value_height_bounds (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) := by
      positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by linarith))
    push_cast
    nlinarith [mul_nonneg implication_chain h_alg_indep_apply]

end valuation_height_bounds_4.heights_valuations_kahler
