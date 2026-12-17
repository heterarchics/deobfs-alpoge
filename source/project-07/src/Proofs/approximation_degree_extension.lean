module
public import Proofs.derivation_extension_bounds
public import Proofs.derivation_valuation_propagation
public import Proofs.mv_polynomial_l1_norm
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open Polynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.main_implication_framework

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {g g' : ℕ} {x : K} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, polynomial_l1_norm_height.integrality_degree_monotone_polynomial_homogenization_lift h hb, he⟩

private theorem coeff_comp_add_const {M : Type} [Field M] (p : M[X]) (a : M) (j : ℕ) :
    (p.comp (X + C a)).coeff j =
      ∑ k ∈ Finset.range (p.natDegree + 1), (k.choose j : M) * p.coeff k * a ^ (k - j) := by
  rw [← taylor_apply, taylor_coeff, hasseDeriv_apply, Polynomial.sum_over_range]
  · simp [eval_finsetSum, mul_comm]
  · simp

private def mv_poly_binomial_sum (n j : ℕ) : MvPolynomial (Option ℕ) ℤ :=
  ∑ k ∈ Finset.range (n + 1), MvPolynomial.C (k.choose j : ℤ) * MvPolynomial.X (some k) * MvPolynomial.X none ^ (k - j)

private theorem binomial_sum_multivariate_poly_finite_set_bound (n j : ℕ) : main_estimates_and_descent (3 * n + 2) (mv_poly_binomial_sum n j) := by
  have h : ∀ k ∈ Finset.range (n + 1), main_estimates_and_descent (2 * n + 1)
      (MvPolynomial.C (k.choose j : ℤ) * MvPolynomial.X (some k) * MvPolynomial.X none ^ (k - j) :
        MvPolynomial (Option ℕ) ℤ) := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hc : main_estimates_and_descent n (MvPolynomial.C (k.choose j : ℤ) : MvPolynomial (Option ℕ) ℤ) :=
      polynomial_l1_norm_height.int_coeff_bounded (by simpa using (Nat.choose_le_two_pow k j).trans (Nat.pow_le_pow_right two_pos hk'))
    have h1 := polynomial_l1_norm_height.product_degree_bound_homogenization_degree_bounds_2 (polynomial_l1_norm_height.product_degree_bound_homogenization_degree_bounds_2 hc (polynomial_l1_norm_height.X_var (some k)))
      (polynomial_l1_norm_height.pow_height_mul (polynomial_l1_norm_height.X_var (σ := Option ℕ) none) (k - j))
    exact polynomial_l1_norm_height.integrality_degree_monotone_polynomial_homogenization_lift (by omega) h1
  have := polynomial_l1_norm_height.mv_poly_degree_sum _ _ h
  exact polynomial_l1_norm_height.integrality_degree_monotone_polynomial_homogenization_lift (by simp; omega) this

private theorem aeval_binomial_sum_equals_coeff {M : Type} [Field M] [CharZero M] (p : M[X]) (a : M) (j : ℕ) :
    MvPolynomial.aeval (fun o : Option ℕ => o.elim a p.coeff) (mv_poly_binomial_sum p.natDegree j) = (p.comp (X + C a)).coeff j := by
  rw [coeff_comp_add_const, mv_poly_binomial_sum, map_sum]
  simp [mul_comm, mul_left_comm]

private theorem approximation_monotone_in_degree_vec {E : alg_indep_data_algebraic_independence_bounding} {g g' : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K} (h : g ≤ g') (hw : E.good_tuple_structure_truncated_gauge_approximation g w) :
    E.good_tuple_structure_truncated_gauge_approximation g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => approximation_monotone_in_degree_approximation_ring_operations h (hw.2.2 l)⟩

private theorem height_bound_division {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hA : size_bound_class.inverse_and_integer_relation_preservation G) {E : alg_indep_data_algebraic_independence_bounding} {g : ℕ} {u v : E.K}
    (hu : bounded_dependence_with_constant g E.y u) (boolean_component_weight : bounded_dependence_with_constant g E.y v) : bounded_dependence_with_constant (G (G g)) E.y (u / v) := by
  rw [div_eq_mul_inv]
  exact (hA E (G g) u v⁻¹ (approximation_monotone_in_degree_approximation_ring_operations (hG.lower_tail_sup g).le hu) (hA E g v v boolean_component_weight boolean_component_weight).2.2.2.1).2.1

private theorem growth_function_lower_bound_approximation_derivation_extension_2 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : 3 * x + 2 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  calc 3 * x + 2 ≤ (x + 2) ^ 2 := by nlinarith
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem integral_element_degree_bound_approximation_derivation_extension {M : Type} [Field M] [CharZero M] {K₀ : IntermediateField ℚ M} {a c : M} {N : ℕ}
    (hai : IsIntegral K₀ a) (total_coeff_degree : (minpoly K₀ a).natDegree < N) (hc : c ∈ IntermediateField.adjoin K₀ {a}) :
    IsIntegral K₀ c ∧ (minpoly K₀ c).natDegree < N := by
  have : FiniteDimensional K₀ (IntermediateField.adjoin K₀ {a}) := IntermediateField.adjoin.finiteDimensional hai
  have : Module.Free K₀ (IntermediateField.adjoin K₀ {a}) := Module.Free.of_divisionRing _ _
  refine ⟨(IntermediateField.isIntegral_iff (x := (⟨c, hc⟩ : IntermediateField.adjoin K₀ {a}))).1 (IsIntegral.of_finite K₀ _), ?_⟩
  calc (minpoly K₀ c).natDegree = (minpoly K₀ (⟨c, hc⟩ : IntermediateField.adjoin K₀ {a})).natDegree := by
        rw [IntermediateField.minpoly_eq]
    _ ≤ Module.finrank K₀ (IntermediateField.adjoin K₀ {a}) := minpoly.natDegree_le _
    _ < N := (IntermediateField.adjoin.finrank hai).trans_lt total_coeff_degree

private theorem approximation_condition_subsingleton {E : alg_indep_data_algebraic_independence_bounding} {O : ValuationSubring E.K} {strict : Prop} {D : Derivation ℚ E.K E.K}
    {L : Set E.K} {b b' : ℕ} (h : b ≤ b') (hD : derivation_vanishes_on_set E O strict D L b') : derivation_vanishes_on_set E O strict D L b :=
  fun f hf hs => hD f hf (approximation_monotone_in_degree_approximation_ring_operations h hs)

private theorem integral_element_deriv_bound (simple : alg_hom_smoothness) (reduced_matrix_construction : polynomial_coefficient_valuation_bound) (of_target : critical_point_valuation_existence_derivation_valuation_extension_2) {G : ℕ → ℕ}
    (hG : good_function_structure_probabilistic_independence_bounds G) (f_is_additive : size_bound_class.entropy_admissibility G) (bounded_integral_power_and_root : polynomial_root_preservation G) (exists_orthogonal_nilpotent_element : approximability_minpoly G) (E : alg_indep_data_algebraic_independence_bounding) [IsAlgClosed E.K]
    (O : ValuationSubring E.K) (hO : ∀ q : ℚ, (q : E.K) ∈ O) {g : ℕ} {γ : Type} [Fintype γ] (c : γ → E.K)
    (hc : E.good_tuple_structure_truncated_gauge_approximation g c) (strict : Prop) (D : Derivation ℚ E.K E.K) (n : ℕ) :
    ∀ b, g ≤ b → derivation_vanishes_on_set E O strict D (gen c) ((G^[5])^[n] b) → ∀ x, bounded_dependence_with_constant b E.y x → IsIntegral (gen c) x →
      (minpoly (gen c) x).natDegree ≤ n → valuation_condition_on_derivation O strict D x := by
  classical
  induction n with
  | zero =>
    intro b _ _ x _ hxi hN
    have := minpoly.natDegree_pos hxi
    omega
  | succ n ih =>
  intro b hb hD x hxb hxi hN
  have hL : ∀ k ≤ 5, ∀ f ∈ gen c, bounded_dependence_with_constant (G^[k] b) E.y f → valuation_condition_on_derivation O strict D f := by
    intro k hk
    refine approximation_condition_subsingleton ?_ hD
    rw [← Function.iterate_mul]
    exact hG.iterate_monotone_in_exponent_height_bounds_transfer (by nlinarith) le_rfl
  have hD' : derivation_vanishes_on_set E O strict D (gen c) ((G^[5])^[n] (G^[5] b)) := by
    rwa [← Function.iterate_succ_apply]
  have w_lower_bound : g ≤ G^[5] b := hb.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 5 b)
  obtain ⟨h_sc_reaches, hcoeff⟩ := exists_orthogonal_nilpotent_element E b γ c x (approximation_monotone_in_degree_vec hb hc) hxb hxi.isAlgebraic
  by_cases hx0 : x = 0
  · exact hx0 ▸ derivation_valuation_zero_base O strict D
  set K₀ := gen c with hK₀
  set F := (minpoly K₀ x).map (algebraMap K₀ E.K) with hF
  have hFc : ∀ k, bounded_dependence_with_constant (G b) E.y (F.coeff k) := fun k => by
    rw [hF, coeff_map]
    exact hcoeff k
  have transcendence_rank_bundle : ∀ k, F.coeff k ∈ K₀ := fun k => by
    rw [hF, coeff_map]
    exact Subtype.prop _
  have h_nat_degree_bound : F.Monic := (minpoly.monic hxi).map _
  have h_approx_5 : F.natDegree = (minpoly K₀ x).natDegree := natDegree_map _
  have h_aeval_zero_3 : x ∈ F.roots :=
    (mem_roots h_nat_degree_bound.ne_zero).2 (by rw [IsRoot, hF, eval_map_algebraMap, minpoly.aeval])
  obtain ⟨R, h_intro_64⟩ : ∃ R, F.roots = x ::ₘ R := ⟨_, (Multiset.cons_erase h_aeval_zero_3).symm⟩
  have hxR : x ∉ R := by
    have h := nodup_roots ((minpoly.irreducible hxi).separable.map (f := algebraMap K₀ E.K))
    rw [← hF, h_intro_64] at h
    exact (Multiset.nodup_cons.1 h).1
  have h_ring : F = (X - C x) * (R.map fun y => X - C y).prod := by
    have h := (IsAlgClosed.splits F).eq_prod_roots_of_monic h_nat_degree_bound
    rwa [h_intro_64, Multiset.map_cons, Multiset.prod_cons] at h
  by_cases h_integrable_4 : ∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)
  · refine valuation_derivation_propagation_to_element simple reduced_matrix_construction O strict D x R hx0 hxR h_integrable_4 fun i j => ?_
    rw [← h_ring]
    exact valuation_derivation_coeff_ratio_trivial O strict D F i j fun _ _ =>
      hL 3 (by norm_num) _ (K₀.div_mem (transcendence_rank_bundle i) (transcendence_rank_bundle j)) (height_bound_division hG f_is_additive.1 (hFc i) (hFc j))
  simp only [not_forall, not_le] at h_integrable_4
  obtain ⟨y₁, h_y1_prop, hy₁⟩ := h_integrable_4
  obtain ⟨y₀, h_min_image_2, h_min_valuation⟩ := R.toFinset.exists_min_image (fun y => O.valuation (x - y))
    ⟨y₁, Multiset.mem_toFinset.2 h_y1_prop⟩
  rw [Multiset.mem_toFinset] at h_min_image_2
  have sep_poly_cond : ∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y) :=
    fun y hy => h_min_valuation y (Multiset.mem_toFinset.2 hy)
  have y_ne_x : y₀ ≠ x := fun h => hxR (h ▸ h_min_image_2)
  have hlt : O.valuation (x - y₀) < O.valuation x := (sep_poly_cond y₁ h_y1_prop).trans_lt hy₁
  obtain ⟨a, ha, hva⟩ := of_target E.K O hO x y₀ R h_min_image_2 y_ne_x sep_poly_cond
  rw [← h_ring] at ha
  have hf1 : (minpoly K₀ x).natDegree ≠ 0 := (minpoly.natDegree_pos hxi).ne'
  have moller_character_formula : derivative (minpoly K₀ x) ≠ 0 := derivative_ne_zero.2 hf1
  have hsa : bounded_dependence_with_constant (G^[4] b) E.y a := by
    have hP0 : derivative F ≠ 0 := by
      rw [hF, derivative_map]
      exact (Polynomial.map_ne_zero_iff (algebraMap K₀ E.K).injective).2 moller_character_formula
    have hPc : ∀ k, bounded_dependence_with_constant (G^[3] b) E.y ((derivative F).coeff k) := by
      intro k
      rw [coeff_derivative]
      by_cases hk : F.coeff (k + 1) = 0
      · rw [hk, zero_mul]
        exact approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (by norm_num) le_rfl) (hk ▸ hFc (k + 1))
      have transition_bound : k + 1 ≤ G b := (le_natDegree_of_ne_zero hk).trans (h_approx_5 ▸ h_sc_reaches)
      have hm := (f_is_additive.1 E (G b) _ _ (hFc 0) (hFc 0)).2.2.2.2.2 ((k : ℤ) + 1)
        (by have := Nat.lt_two_pow_self (n := G b); omega)
      push_cast at hm
      exact (f_is_additive.1 E (G (G b)) _ _ (approximation_monotone_in_degree_approximation_ring_operations (hG.lower_tail_sup _).le (hFc (k + 1))) hm).2.1
    refine bounded_integral_power_and_root E (G^[3] b) _ a ?_ hP0 ?_ hPc ha
    · exact hc.1.trans (hb.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 3 b))
    · calc (derivative F).natDegree ≤ F.natDegree := natDegree_derivative_le F |>.trans (Nat.sub_le _ _)
        _ ≤ G^[3] b := h_approx_5 ▸ h_sc_reaches.trans (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (by norm_num) le_rfl)
  rw [hF, derivative_map, eval_map_algebraMap] at ha
  have hai : IsIntegral K₀ a := isAlgebraic_iff_isIntegral.1 ⟨_, moller_character_formula, ha⟩
  have h_minpoly_degree_lt : (minpoly K₀ a).natDegree < (minpoly K₀ x).natDegree :=
    (natDegree_le_of_dvd (minpoly.dvd K₀ a ha) moller_character_formula).trans_lt (natDegree_derivative_lt hf1)
  have h_valuation_cond_4 : valuation_condition_on_derivation O strict D a :=
    ih (G^[5] b) w_lower_bound hD' a (approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl) hsa) hai (by omega)
  set gaussian_summability_and_fourier_approximation := F.comp (X + C a) with h_q_2
  have h_factorization_10 : gaussian_summability_and_fourier_approximation = (X - C (x - a)) * ((R.map fun y => y - a).map fun y => X - C y).prod := by
    rw [h_q_2, h_ring, compose_linear_shift_factored_polynomial]
  have bound_result : ∀ i, gaussian_summability_and_fourier_approximation.coeff i ∈ IntermediateField.adjoin K₀ {a} := by
    intro i
    have e : gaussian_summability_and_fourier_approximation = (((minpoly K₀ x).map (algebraMap K₀ (IntermediateField.adjoin K₀ {a}))).comp
        (X + C (⟨a, IntermediateField.mem_adjoin_simple_self K₀ a⟩ : IntermediateField.adjoin K₀ {a}))).map
          (algebraMap (IntermediateField.adjoin K₀ {a}) E.K) := by
      rw [h_q_2, hF, map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      simp
    rw [e, coeff_map]
    exact Subtype.prop _
  have hsr : ∀ i j, gaussian_summability_and_fourier_approximation.coeff j ≠ 0 → bounded_dependence_with_constant (G^[5] b) E.y (gaussian_summability_and_fourier_approximation.coeff i / gaussian_summability_and_fourier_approximation.coeff j) := by
    intro i j hj
    have hw : ∀ l, bounded_dependence_with_constant (G^[4] b) E.y ((fun o : Option ℕ => o.elim a F.coeff) l) := by
      rintro (_ | k)
      · exact hsa
      · exact approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (by norm_num) le_rfl) (hFc k)
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ k, main_estimates_and_descent (G^[4] b) (mv_poly_binomial_sum F.natDegree k) := by
      intro k
      refine polynomial_l1_norm_height.integrality_degree_monotone_polynomial_homogenization_lift ?_ (binomial_sum_multivariate_poly_finite_set_bound _ k)
      calc 3 * F.natDegree + 2 ≤ 3 * G b + 2 := by rw [h_approx_5]; omega
        _ ≤ G (G b) := growth_function_lower_bound_approximation_derivation_extension_2 hG _
        _ ≤ G^[4] b := hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 2) (by norm_num) le_rfl
    refine (f_is_additive.2.1 E (G^[4] b) (Option ℕ)).1 _ _ hw ⟨_, _, homogeneous_poly_eval_bound_galois_valuation_analytic_structure i, homogeneous_poly_eval_bound_galois_valuation_analytic_structure j, ?_, ?_⟩
    · rw [aeval_binomial_sum_equals_coeff]
      exact hj
    · rw [aeval_binomial_sum_equals_coeff, aeval_binomial_sum_equals_coeff, mul_div_cancel₀ _ hj]
  have three_component_ne_zero : x - a ≠ 0 := by
    intro h
    rw [h, map_zero] at hva
    exact sub_ne_zero.2 y_ne_x.symm ((Valuation.zero_iff _).1 hva.symm)
  refine valuation_derivation_from_approximation O strict D x a hx0 (hva.trans_lt hlt) ?_ h_valuation_cond_4
  refine valuation_derivation_propagation_to_element simple reduced_matrix_construction O strict D (x - a) (R.map fun y => y - a) three_component_ne_zero ?_ ?_ fun i j => ?_
  · intro h
    obtain ⟨y, hy, hya⟩ := Multiset.mem_map.1 h
    exact hxR (by rwa [sub_left_inj.1 hya] at hy)
  · intro y' hy'
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hy'
    rw [sub_sub_sub_cancel_right, hva]
    exact sep_poly_cond y hy
  · rw [← h_factorization_10]
    refine valuation_derivation_coeff_ratio_trivial O strict D gaussian_summability_and_fourier_approximation i j fun _ hj => ?_
    have hmem := (IntermediateField.adjoin K₀ {a}).div_mem (bound_result i) (bound_result j)
    obtain ⟨hri, h_r_bound⟩ := integral_element_degree_bound_approximation_derivation_extension hai h_minpoly_degree_lt hmem
    exact ih (G^[5] b) w_lower_bound hD' _ (hsr i j (mem_support_iff.1 hj)) hri (by omega)

theorem main_result_19 : lift_preserves_property_d_approximation_derivation_extension := by
  intro simple reduced_matrix_construction of_target G G' left_kernel_of_one_minus_eps f_is_additive bounded_integral_power_and_root exists_orthogonal_nilpotent_element E _ O g γ _ c hO hc strict D hD x hx hxs
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  have hxi : IsIntegral (gen c) x := hx.isIntegral
  have hN := (exists_orthogonal_nilpotent_element E g γ c x hc hxs hx).1
  refine integral_element_deriv_bound simple reduced_matrix_construction of_target hG f_is_additive bounded_integral_power_and_root exists_orthogonal_nilpotent_element E O hO c hc strict D (G g) g le_rfl
    (approximation_condition_subsingleton ?_ hD) x hxs hxi hN
  rw [← Function.iterate_mul]
  calc G^[5 * G g] g ≤ iterated_99_composition G g := by
        refine hG.iterate_le_bounded_iterate ?_
        refine hG.up (hG.entropy_subadditive (i := 2) (le_trans (by norm_num) (hG.thousand_le_double_iterate g))
          (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (by norm_num) le_rfl)) (by norm_num)
    _ ≤ G' g := by simpa using left_kernel_of_one_minus_eps.2 g

end bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
