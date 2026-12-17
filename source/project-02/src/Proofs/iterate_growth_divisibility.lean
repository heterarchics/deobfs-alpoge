module
public import Proofs.field_extension_transfer
public import Proofs.fraction_field_adjoin
public import Proofs.finite_dim_adjoin
public import Proofs.polynomial_l1_norm_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open MvPolynomial
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (mv_polynomial_l1_norm_polynomial_l1_norm_height mv_polynomial_l1_norm_mul_le mv_polynomial_l1_norm_neg max_coeff_one_polynomial_l1_norm_height mv_polynomial_l1_norm_monomial)
open bounded_height_framework.V.integral_over_ideal (eval_homomorphism_commutes poly_image_in_adjoin finite_dim_adjoin_property_instance)

private theorem iterate_growth_lower_bound_field_extension_transfer {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (n b : ℕ) : b ≤ G^[n] b := by
  have hle : ∀ c, c ≤ G c := fun c =>
    (Nat.le_add_right c 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 c))
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact (hle b).trans (by rw [Function.iterate_succ_apply]; exact ih _)

private theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') := iterate_growth_lower_bound_field_extension_transfer hG k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

private theorem linear_bound_by_monotone_function {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {n t : ℕ} (hn : n ≤ t) : (n + 1) * t ≤ G t :=
  calc (n + 1) * t ≤ (t + 2) ^ 2 := by nlinarith
    _ ≤ (t + 2) ^ (t + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G t := hG.2 t

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {h h' : ℕ} {P : MvPolynomial σ ℤ} (hh : h ≤ h')
    (hP : bounded_height_number_field_structure h P) : bounded_height_number_field_structure h' P :=
  ⟨hP.1.trans hh, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩

private theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {h h' : ℕ}
    (hh : h ≤ h') (hx : bounded_dependence_with_constant h y x) : bounded_dependence_with_constant h' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding hh hb, he⟩

private theorem zero_polynomial_satisfies_property {σ : Type} (h : ℕ) : bounded_height_number_field_structure h (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem constant_one_genericity {σ : Type} (h : ℕ) : bounded_height_number_field_structure h (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by
    change mv_polynomial_l1_norm_polynomial_l1_norm_height (1 : MvPolynomial σ ℤ) ≤ 2 ^ h
    rw [max_coeff_one_polynomial_l1_norm_height]
    exact Nat.one_le_two_pow⟩

private theorem valuation_neg_ball_containment_transcendence {σ : Type} {h : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure h P) :
    bounded_height_number_field_structure h (-P) :=
  ⟨by rw [totalDegree_neg]; exact hP.1, by change mv_polynomial_l1_norm_polynomial_l1_norm_height (-P) ≤ 2 ^ h; rw [mv_polynomial_l1_norm_neg]; exact hP.2⟩

private theorem valuation_mul_ball_containment_transcendence {σ : Type} {h h' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure h P)
    (hQ : bounded_height_number_field_structure h' Q) : bounded_height_number_field_structure (h + h') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (mv_polynomial_l1_norm_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem height_finset_prod_number_field_approximation_and_witt_vectors {σ κ : Type} {h : ℕ} (s : Finset κ) (b : κ → MvPolynomial σ ℤ)
    (hb : ∀ i ∈ s, bounded_height_number_field_structure h (b i)) : bounded_height_number_field_structure (s.card * h) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul]; exact constant_one_genericity 0
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.succ_mul, add_comm]
    exact valuation_mul_ball_containment_transcendence (hb j (Finset.mem_insert_self j s))
      (ih fun i hi => hb i (Finset.mem_insert_of_mem hi))

private theorem height_pow_number_field_approximation_and_witt_vectors {σ : Type} {h : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure h P) (k : ℕ) :
    bounded_height_number_field_structure (k * h) (P ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact constant_one_genericity 0
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact valuation_mul_ball_containment_transcendence ih hP

private theorem monomial_genericity {σ : Type} (i : σ) {j h : ℕ} (hj : j ≤ h) :
    bounded_height_number_field_structure h (X i ^ j : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X_pow]; exact hj, by
    change mv_polynomial_l1_norm_polynomial_l1_norm_height (X i ^ j : MvPolynomial σ ℤ) ≤ 2 ^ h
    rw [X_pow_eq_monomial, mv_polynomial_l1_norm_monomial]; exact Nat.one_le_two_pow⟩

private theorem poly_height_le_mono {σ : Type} {h h' : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (hh : h ≤ h') (ha : bounded_univariate_poly_of_mv h a) : bounded_univariate_poly_of_mv h' a :=
  ⟨ha.1.trans hh, fun k => poly_degree_monotone_algebraic_independence_bounding hh (ha.2 k)⟩

private theorem coeff_of_finite_sum_field_extension_transfer {R : Type} [Semiring R] {d : ℕ} (f : Fin d → R) (n : ℕ) :
    (∑ i : Fin d, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)).coeff n =
      if h : n < d then f ⟨n, h⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro i _ hi
      simp only [ite_eq_right_iff]
      intro e
      exact absurd (Fin.ext e.symm) hi
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    simp only [ite_eq_right_iff]
    intro e
    have := i.2
    omega

private theorem height_of_finite_poly_sum {σ : Type} {d h : ℕ} (f : Fin d → MvPolynomial σ ℤ) (hd : d ≤ h)
    (hf : ∀ i, bounded_height_number_field_structure h (f i)) :
    bounded_univariate_poly_of_mv h (∑ i : Fin d, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)) := by
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (i.2.le.trans hd), fun k => ?_⟩
  rw [coeff_of_finite_sum_field_extension_transfer]
  split_ifs
  exacts [hf _, zero_polynomial_satisfies_property h]

private theorem height_of_monic_minus_lower {σ : Type} {d h : ℕ} (f : Fin d → MvPolynomial σ ℤ)
    (hd : d ≤ h) (hf : ∀ i, bounded_height_number_field_structure h (f i)) :
    bounded_univariate_poly_of_mv h
      (Polynomial.X ^ d - ∑ i : Fin d, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (height_of_finite_poly_sum f hd hf).1),
    fun k => ?_⟩
  · rw [Polynomial.natDegree_X_pow]; exact hd
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, coeff_of_finite_sum_field_extension_transfer]
  rcases lt_trichotomy k d with hlt | rfl | hgt
  · simpa [hlt.ne, hlt] using valuation_neg_ball_containment_transcendence (hf ⟨k, hlt⟩)
  · simpa using constant_one_genericity (σ := σ) h
  · simpa [hgt.ne', not_lt.2 hgt.le] using zero_polynomial_satisfies_property (σ := σ) h

private theorem existence_of_common_denominator {K σ : Type} [Field K] (v : σ → K) {d h : ℕ}
    (e : Fin d → K) (he : ∀ j, bounded_rational_expression h v (e j)) :
    ∃ (q : MvPolynomial σ ℤ) (N : Fin d → MvPolynomial σ ℤ),
      bounded_height_number_field_structure ((d + 1) * h) q ∧ (∀ j, bounded_height_number_field_structure ((d + 1) * h) (N j)) ∧ aeval v q ≠ 0 ∧
      ∀ j, aeval v q * e j = aeval v (N j) := by
  classical
  choose α β hα hβ beta_ne_zero hαβ using he
  refine ⟨∏ i, β i, fun j => α j * ∏ i ∈ Finset.univ.erase j, β i, ?_, fun j => ?_, ?_, fun j => ?_⟩
  · have H_product_rule := height_finset_prod_number_field_approximation_and_witt_vectors Finset.univ β fun i _ => hβ i
    rw [Finset.card_univ, Fintype.card_fin] at H_product_rule
    exact poly_degree_monotone_algebraic_independence_bounding (Nat.mul_le_mul_right _ (Nat.le_succ d)) H_product_rule
  · refine poly_degree_monotone_algebraic_independence_bounding ?_
      (valuation_mul_ball_containment_transcendence (hα j) (height_finset_prod_number_field_approximation_and_witt_vectors (Finset.univ.erase j) β fun i _ => hβ i))
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    calc h + (d - 1) * h ≤ h + d * h := by gcongr; exact Nat.sub_le d 1
      _ = (d + 1) * h := by ring
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => beta_ne_zero i
  · simp only [map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => aeval v (β i)) (Finset.mem_univ j), ← hαβ j]
    ring

private theorem integral_element_spans_extension {L K : Type} [Field L] [Field K] [Algebra L K] {θ : K}
    (hint : IsIntegral L θ) (htop : IntermediateField.adjoin L {θ} = ⊤) {n : ℕ}
    (hn : (minpoly L θ).natDegree ≤ n) (x : K) :
    x ∈ Submodule.span L (Set.range fun j : Fin n => θ ^ (j : ℕ)) := by
  have hx : x ∈ IntermediateField.adjoin L {θ} := by rw [htop]; exact IntermediateField.mem_top
  have hx' : x ∈ Algebra.adjoin L {θ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hx'
  have h_nat_degree_bound_3 := minpoly.monic hint
  have kernel_nonzero : minpoly L θ ≠ 1 := fun h1 => by
    have := minpoly.natDegree_pos hint
    rw [h1, Polynomial.natDegree_one] at this
    exact lt_irrefl 0 this
  have hlt : (p %ₘ minpoly L θ).natDegree < n :=
    (Polynomial.natDegree_modByMonic_lt p h_nat_degree_bound_3 kernel_nonzero).trans_le hn
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval L θ),
    Polynomial.aeval_eq_sum_range' hlt, Finset.sum_range]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private theorem cone_system_pow_height_bound {G : ℕ → ℕ} (hR : has_nat_size.number_field_p_adic_transfer G) (E : alg_indep_data_algebraic_independence_bounding) {h j : ℕ} {θ : E.K}
    (hθ : bounded_dependence_with_constant h E.y θ) (hj : j ≤ h) : bounded_dependence_with_constant (G h) E.y (θ ^ j) :=
  (hR E h Unit).1 (fun _ => θ) _ (fun _ => hθ)
    ⟨X () ^ j, 1, monomial_genericity () hj, constant_one_genericity h, by simp, by simp⟩

private theorem degree_bound_aeval_2 {G : ℕ → ℕ} (hR : has_nat_size.number_field_p_adic_transfer G) (E : alg_indep_data_algebraic_independence_bounding) {σ : Type}
    (v : σ → E.K) {h : ℕ} (frame_derivative_formula : ∀ i, bounded_dependence_with_constant h E.y (v i)) {q : MvPolynomial σ ℤ}
    (hq : bounded_height_number_field_structure h q) :
    bounded_dependence_with_constant (G h) E.y (aeval v q) :=
  (hR E h σ).1 v _ frame_derivative_formula ⟨q, 1, hq, constant_one_genericity h, by simp, by simp⟩

theorem field_prop_lift_preserves_minimal_polynomial : polynomial_ball_containment := by
  intro G G' hGG' f_is_additive g X τ γ ι _ _ _ y c w hS
  obtain ⟨h_extra_48, h_intro_var_49, -, -, h_extra_param_2, theta_span_submodule, -, -, -, -, -, h_denom_clearing⟩ := f_is_additive
  have hG := hGG'.1
  have hle : ∀ k ≤ 99, ∀ b, G^[k] b ≤ G' b := fun k hk b =>
    (iterate_monotone_teichmuller_lift_construction_3 hG hk le_rfl).trans (hGG'.2 b)
  have hgk : ∀ k, g ≤ G^[k] g := fun k => iterate_growth_lower_bound_field_extension_transfer hG k g
  have reduce_polynomial_identity_to_S : ∀ {i j : ℕ} (b : ℕ), i ≤ j → G^[i] b ≤ G^[j] b := fun b hij =>
    iterate_monotone_teichmuller_lift_construction_3 hG hij le_rfl
  let E : alg_indep_data_algebraic_independence_bounding := ⟨X.K, τ, y, hS.indep⟩
  let v : γ ⊕ Fin X.s → X.K := Sum.elim c X.T
  have hcard := hS.card_le
  have h_bounded_dep_3 : ∀ i, bounded_dependence_with_constant g y (v i) := by
    rintro (j | i)
    exacts [hS.size.1 j, hS.size.2.2 i]
  have good_tuple_approx : ∀ h, g ≤ h → E.good_tuple_structure_truncated_gauge_approximation h v := fun h hgh =>
    ⟨by change Fintype.card τ ≤ h; omega, by rw [Fintype.card_sum, Fintype.card_fin]; omega,
      fun i => evaluation_divisibility_monotone hgh (h_bounded_dep_3 i)⟩
  have hfin : FiniteDimensional (gen v) X.K := finite_dim_adjoin_property_instance X γ c hS.base
  obtain ⟨h_total_degree_bound_4, -, h_nonneg_23, h_fourth_component_4, h_bound_6, h_total_coeff_3⟩ := h_denom_clearing E g (γ ⊕ Fin X.s) ι v w (good_tuple_approx g le_rfl)
    ⟨by change Fintype.card τ ≤ g; omega, by omega, hS.size.2.1⟩
    fun l => IsAlgebraic.of_finite (gen v) (w l)
  obtain ⟨d, hd⟩ : ∃ d, (minpoly (gen v) h_total_degree_bound_4).natDegree = d := ⟨_, rfl⟩
  rw [hd] at h_bound_6
  have h_is_integral_11 : IsIntegral (gen v) h_total_degree_bound_4 := h_fourth_component_4.isIntegral
  have h_adjoin_eq_top_2 : IntermediateField.adjoin (gen v) {h_total_degree_bound_4} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hsub : gen (Sum.elim c w) ≤ (IntermediateField.adjoin (gen v) {h_total_degree_bound_4}).restrictScalars ℚ := by
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ ⟨j | l, rfl⟩
      · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin (gen v) {h_total_degree_bound_4})
          (⟨c j, IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl j, rfl⟩⟩ : gen v)
      · exact h_total_coeff_3 l
    exact hsub (by rw [hS.top]; exact IntermediateField.mem_top)
  have hd₂ : d ≤ G^[2] g := h_bound_6.trans (reduce_polynomial_identity_to_S (i := 1) g (by norm_num))
  have h_wilson_identity : ∀ j ≤ d, bounded_dependence_with_constant (G^[2] g) y (h_total_degree_bound_4 ^ j) := fun j hj =>
    cone_system_pow_height_bound h_intro_var_49 E h_nonneg_23 (hj.trans h_bound_6)
  obtain ⟨a, ha, h_frobenius_defect_eq⟩ := theta_span_submodule E (G^[2] g) (γ ⊕ Fin X.s) (Fin d) v (fun j : Fin d => h_total_degree_bound_4 ^ (j : ℕ))
    (h_total_degree_bound_4 ^ d) (good_tuple_approx _ (hgk 2))
    ⟨by change Fintype.card τ ≤ _; have := hgk 2; omega, by rw [Fintype.card_fin]; exact hd₂,
      fun j => h_wilson_identity j j.2.le⟩
    (h_wilson_identity d le_rfl) (integral_element_spans_extension h_is_integral_11 h_adjoin_eq_top_2 hd.le _)
  have bounded_expr_2 : ∀ j, bounded_rational_expression (G^[4] g) v (a j) := fun j =>
    h_extra_param_2 E (G^[3] g) _ v (a j) (good_tuple_approx _ (hgk 3)) (ha j).2 (ha j).1
  obtain ⟨q₀, N, hq₀, hN, common_denom, h_common_denom_3⟩ := existence_of_common_denominator v a bounded_expr_2
  have degree_factorization : d ≤ G^[4] g := hd₂.trans (reduce_polynomial_identity_to_S g (by norm_num))
  have h₅ : (d + 1) * G^[4] g ≤ G^[5] g :=
    (linear_bound_by_monotone_function hG degree_factorization).trans_eq (Function.iterate_succ_apply' G 4 g).symm
  have h₆ : (d + 1) * G^[5] g ≤ G^[6] g :=
    (linear_bound_by_monotone_function hG (degree_factorization.trans (reduce_polynomial_identity_to_S g (by norm_num)))).trans_eq
      (Function.iterate_succ_apply' G 5 g).symm
  obtain ⟨ϑ, h_threshold_pos⟩ : ∃ ϑ, ϑ = aeval v q₀ * h_total_degree_bound_4 := ⟨_, rfl⟩
  obtain ⟨f, hf_def⟩ : ∃ f : Fin d → MvPolynomial (γ ⊕ Fin X.s) ℤ,
      f = fun k => N k * q₀ ^ (d - 1 - k) := ⟨_, rfl⟩
  have hf : ∀ k, bounded_height_number_field_structure (G^[6] g) (f k) := fun k => by
    rw [hf_def]
    refine poly_degree_monotone_algebraic_independence_bounding ?_ (valuation_mul_ball_containment_transcendence (hN k) (height_pow_number_field_approximation_and_witt_vectors hq₀ (d - 1 - k)))
    calc (d + 1) * G^[4] g + (d - 1 - k) * ((d + 1) * G^[4] g) ≤ G^[5] g + d * G^[5] g :=
          add_le_add h₅ (Nat.mul_le_mul (by omega) h₅)
      _ = (d + 1) * G^[5] g := by ring
      _ ≤ G^[6] g := h₆
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ),
      W = Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ) := ⟨_, rfl⟩
  have h_mapped_monic_2 : W.Monic := hW ▸ Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt f)
  have w_integral_x : W.degree = d := by
    rw [hW, Polynomial.degree_sub_eq_left_of_degree_lt
      (by rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt f),
      Polynomial.degree_X_pow]
  have h_bound_99 : bounded_univariate_poly_of_mv (G^[6] g) W :=
    hW ▸ height_of_monic_minus_lower f (degree_factorization.trans ((reduce_polynomial_identity_to_S g (by norm_num)))) hf
  have bounded_integral_power_and_root : poly_eval_via_split_hom c X.T ϑ W = 0 := by
    simp only [poly_eval_via_split_hom, hW, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rw [sub_eq_zero, h_threshold_pos, mul_pow, h_frobenius_defect_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : aeval v q₀ ^ d = aeval v q₀ ^ (d - 1 - k) * aeval v q₀ * aeval v q₀ ^ (k : ℕ) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    change _ = aeval v (f k) * _
    rw [hf_def, map_mul, map_pow, ← h_common_denom_3 k, mul_pow, hk]
    ring
  have hbL : (aeval v q₀)⁻¹ ∈ gen v := inv_mem (poly_image_in_adjoin c X.T q₀)
  have htop : IntermediateField.adjoin (gen v) {ϑ} = ⊤ := by
    rw [eq_top_iff, ← h_adjoin_eq_top_2, IntermediateField.adjoin_simple_le_iff]
    have h_eq_8 : h_total_degree_bound_4 = algebraMap (gen v) X.K ⟨_, hbL⟩ * ϑ := by
      change h_total_degree_bound_4 = (aeval v q₀)⁻¹ * ϑ
      rw [h_threshold_pos, ← mul_assoc, inv_mul_cancel₀ common_denom, one_mul]
    rw [h_eq_8]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self _ ϑ)
  have hint : IsIntegral (gen v) ϑ := IsIntegral.of_finite (gen v) ϑ
  have total_coeff_degree : (minpoly (gen v) ϑ).natDegree = d := by
    rw [← hd, ← IntermediateField.adjoin.finrank hint, ← IntermediateField.adjoin.finrank h_is_integral_11,
      htop, h_adjoin_eq_top_2]
  have degree_eq_d1 : W.degree = (minpoly (gen v) ϑ).degree := by
    rw [w_integral_x, Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), total_coeff_degree]
  have exists_orthogonal_nilpotent_element : integral_over_ideal.separable_polynomial_condition c X.T ϑ W := by
    intro p hp deriv_nonvanishing_wit k
    have intertwining_structured_decomposition_partition_3 : p.map (ring_hom_from_pq c X.T) ∈ Polynomial.lifts (algebraMap (gen v) X.K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, poly_image_in_adjoin c X.T _⟩, rfl⟩
    obtain ⟨graph_subalgebra, hpL⟩ := (Polynomial.mem_lifts _).1 intertwining_structured_decomposition_partition_3
    rw [← Polynomial.coeff_map, ← hpL]
    by_cases h0 : graph_subalgebra = 0
    · rw [h0, Polynomial.map_zero, Polynomial.coeff_zero]
    · exfalso
      have aeval_theta_zero : Polynomial.aeval ϑ graph_subalgebra = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpL, ← eval_homomorphism_commutes, deriv_nonvanishing_wit]
      have hle' := minpoly.degree_le_of_ne_zero (gen v) ϑ h0 aeval_theta_zero
      have h1 : graph_subalgebra.degree ≤ p.degree := by
        rw [← Polynomial.degree_map graph_subalgebra (algebraMap (gen v) X.K), hpL]
        exact Polynomial.degree_map_le
      exact lt_irrefl _ (hle'.trans_lt (h1.trans_lt (hp.trans_eq degree_eq_d1)))
  have homogeneous_poly_deriv_at_zero : poly_eval_via_split_hom c X.T ϑ (Polynomial.derivative W) ≠ 0 := by
    intro homogeneous_poly_deriv_at_zero
    have hpos : 0 < W.natDegree := by
      rcases Nat.eq_zero_or_pos W.natDegree with h | h
      · exfalso
        rw [Polynomial.eq_one_of_monic_natDegree_zero h_mapped_monic_2 h, eval_homomorphism_commutes,
          Polynomial.map_one, Polynomial.eval_one] at bounded_integral_power_and_root
        exact one_ne_zero bounded_integral_power_and_root
      · exact h
    have h := exists_orthogonal_nilpotent_element _ (Polynomial.degree_derivative_lt h_mapped_monic_2.ne_zero) homogeneous_poly_deriv_at_zero (W.natDegree - 1)
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpos, h_mapped_monic_2.coeff_natDegree, map_mul,
      map_one, one_mul, map_add, map_natCast, map_one] at h
    exact (Nat.cast_add_one_ne_zero (W.natDegree - 1)) h
  have h_bounded_dependence_4 : bounded_dependence_with_constant (G^[7] g) y ϑ := by
    have hb : bounded_dependence_with_constant (G^[6] g) y (aeval v q₀) :=
      degree_bound_aeval_2 h_intro_var_49 E v (fun i => evaluation_divisibility_monotone (hgk 5) (h_bounded_dep_3 i)) (poly_degree_monotone_algebraic_independence_bounding h₅ hq₀)
    rw [h_threshold_pos]
    exact (h_extra_48 E (G^[6] g) _ _ hb (evaluation_divisibility_monotone (reduce_polynomial_identity_to_S (i := 1) g (by norm_num)) h_nonneg_23)).2.1
  have h_d_le_iter : d ≤ G^[7] g := degree_factorization.trans (reduce_polynomial_identity_to_S g (by norm_num))
  have house_pow_le_pow_house : ∀ j < d, bounded_dependence_with_constant (G^[8] g) y (ϑ ^ j) := fun j hj =>
    cone_system_pow_height_bound h_intro_var_49 E h_bounded_dependence_4 (hj.le.trans h_d_le_iter)
  refine ⟨ϑ, W, evaluation_divisibility_monotone (hle 7 (by norm_num) g) h_bounded_dependence_4,
    poly_height_le_mono (hle 6 (by norm_num) g) h_bound_99, h_mapped_monic_2, bounded_integral_power_and_root, homogeneous_poly_deriv_at_zero, exists_orthogonal_nilpotent_element, ?_⟩
  intro g' hg' x hx
  have hgg : ∀ k, G^[k] g ≤ G^[k] g' := fun k => iterate_monotone_teichmuller_lift_construction_3 hG le_rfl hg'
  have h_iterate_non_decreasing : ∀ k, g' ≤ G^[k] g' := fun k => iterate_growth_lower_bound_field_extension_transfer hG k g'
  have d_le_iterate_bound_2 : d ≤ G^[8] g' := h_d_le_iter.trans ((reduce_polynomial_identity_to_S g (by norm_num)).trans (hgg 8))
  obtain ⟨e, he, h_x_sum_expansion⟩ := theta_span_submodule E (G^[8] g') (γ ⊕ Fin X.s) (Fin d) v
    (fun j : Fin d => ϑ ^ (j : ℕ)) x
    (good_tuple_approx _ (hg'.trans (h_iterate_non_decreasing 8)))
    ⟨by change Fintype.card τ ≤ _; have := h_iterate_non_decreasing 8; omega, by rw [Fintype.card_fin]; exact d_le_iterate_bound_2,
      fun j => evaluation_divisibility_monotone (hgg 8) (house_pow_le_pow_house j j.2)⟩
    (evaluation_divisibility_monotone (h_iterate_non_decreasing 8) hx) (integral_element_spans_extension hint htop total_coeff_degree.le x)
  have hquot : ∀ j, bounded_rational_expression (G^[10] g') v (e j) := fun j =>
    h_extra_param_2 E (G^[9] g') _ v (e j) (good_tuple_approx _ (hg'.trans (h_iterate_non_decreasing 9))) (he j).2 (he j).1
  obtain ⟨q, N', hq, hN', h_q_ne_zero_2, h_common_denom_2⟩ := existence_of_common_denominator v e hquot
  have h_d_le : d ≤ G^[10] g' := d_le_iterate_bound_2.trans (reduce_polynomial_identity_to_S g' (by norm_num))
  have h₁₁ : (d + 1) * G^[10] g' ≤ G^[11] g' :=
    (linear_bound_by_monotone_function hG h_d_le).trans_eq (Function.iterate_succ_apply' G 10 g').symm
  refine ⟨q, ∑ k : Fin d, Polynomial.C (N' k) * Polynomial.X ^ (k : ℕ),
    poly_degree_monotone_algebraic_independence_bounding (h₁₁.trans (hle 11 (by norm_num) g')) hq,
    poly_height_le_mono (hle 11 (by norm_num) g')
      (height_of_finite_poly_sum N' (h_d_le.trans (reduce_polynomial_identity_to_S g' (by norm_num))) fun k => poly_degree_monotone_algebraic_independence_bounding h₁₁ (hN' k)),
    h_q_ne_zero_2, ?_⟩
  rw [h_x_sum_expansion, Finset.mul_sum]
  simp only [poly_eval_via_split_hom, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc]
  exact congrArg (· * ϑ ^ (k : ℕ)) (h_common_denom_2 k)

end bounded_height_framework.V.algebraic_independence_bounding.Field
