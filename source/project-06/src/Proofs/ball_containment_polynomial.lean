module

public import Proofs.field_extension_transfer
public import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open MvPolynomial

namespace polynomial_ball_containment

section section_main_2

variable {σ : Type}

theorem integrality_degree_monotone_polynomial_homogenization_lift {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem zero_has_property (g : ℕ) : main_estimates_and_descent g (0 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp

theorem one_has_property : main_estimates_and_descent 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs (1 : MvPolynomial σ ℤ) ≤ 2 ^ 0
  rw [bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.max_coeff_one_polynomial_l1_norm_height]; rfl

theorem mvpoly_variable_satisfies (i : σ) : main_estimates_and_descent 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs (X i : MvPolynomial σ ℤ) ≤ 2 ^ 1
  rw [X, bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_monomial]; norm_num

theorem degree_neg_height_degree_bounds_2 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) : main_estimates_and_descent g (-P) := by
  refine ⟨by rw [totalDegree_neg]; exact hP.1, ?_⟩
  change bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs (-P) ≤ 2 ^ g
  rw [bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_neg]; exact hP.2

theorem product_degree_bound_homogenization_degree_bounds_2 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : main_estimates_and_descent a P) (hQ : main_estimates_and_descent b Q) :
    main_estimates_and_descent (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.mv_polynomial_l1_norm_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem mv_poly_degree_prod {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {a : ℕ} (hf : ∀ i ∈ s, main_estimates_and_descent a (f i)) :
    main_estimates_and_descent (s.card * a) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_has_property
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact product_degree_bound_homogenization_degree_bounds_2 (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem pow_bounded_complexity_framework {a : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent a P) (k : ℕ) : main_estimates_and_descent (k * a) (P ^ k) := by
  simpa using mv_poly_degree_prod (Finset.range k) (fun _ => P) fun _ _ => hP

theorem poly_coeff_from_finvec {R : Type*} [Semiring R] {d : ℕ} (b : Fin d → R) (j : ℕ) :
    (∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)).coeff j = if h : j < d then b ⟨j, h⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩
      (fun k _ hk => ite_eq_right_iff.2 fun e => (hk (Fin.ext e.symm)).elim)
      (fun hn => (hn (Finset.mem_univ _)).elim)]
    simp
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right_iff.2 fun e => (h (by rw [e]; exact k.2)).elim

theorem sum_poly {d g : ℕ} (b : Fin d → MvPolynomial σ ℤ) (hd : d ≤ g) (hb : ∀ k, main_estimates_and_descent g (b k)) :
    bounded_univariate_poly_of_mv g (∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (k.2.le.trans hd)), fun j => ?_⟩
  rw [poly_coeff_from_finvec]
  split_ifs
  · exact hb _
  · exact zero_has_property g

theorem X_pow_minus_sum {d g : ℕ} (b : Fin d → MvPolynomial σ ℤ) (hd : d ≤ g) (hb : ∀ k, main_estimates_and_descent g (b k)) :
    bounded_univariate_poly_of_mv g (Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le (by simpa using hd) (sum_poly b hd hb).1),
    fun j => ?_⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, poly_coeff_from_finvec]
  split_ifs with h₁ h₂
  · omega
  · simpa using integrality_degree_monotone_polynomial_homogenization_lift (Nat.zero_le g) one_has_property
  · simpa using degree_neg_height_degree_bounds_2 (hb _)
  · simpa using zero_has_property g

end section_main_2

section section_context_2

variable {G : ℕ → ℕ}

theorem grow_function_dominates_power (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem iterate_monotone_in_exponent_height_bounds_transfer (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact grow_function_dominates_power hG _)

theorem iterate_monotone_in_argument (hG : good_function_structure_probabilistic_independence_bounds G) (i : ℕ) {b b' : ℕ} (h : b ≤ b') : G^[i] b ≤ G^[i] b' :=
  hG.1.iterate i h

theorem g_lower_bound_cubic (hG : good_function_structure_probabilistic_independence_bounds G) (n : ℕ) : n + n * n + n * n * n ≤ G n := by
  refine le_trans ?_ (hG.2 n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc n + n * n + n * n * n ≤ (n + 2) ^ 3 := by ring_nf; nlinarith
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem iterate_growth_cubic_bound (hG : good_function_structure_probabilistic_independence_bounds G) {n i : ℕ} (b : ℕ) (hn : n ≤ G^[i] b) :
    n + n * n + n * n * n ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact le_trans (by gcongr) (g_lower_bound_cubic hG _)

end section_context_2

section Algebra

theorem property_monotone_degree_transcendence_basis_existence_3_3 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift h hb, hz⟩

theorem is_algebraic_of_subalgebra_image {K : Type} [Field K] [CharZero K] {A : Type*} [CommRing A] [Algebra A K]
    (B : IntermediateField ℚ K) (h : ∀ a : A, algebraMap A K a ∈ B) (hinj : Function.Injective (algebraMap A K))
    {x : K} (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let f : A →+* B := (algebraMap A K).codRestrict B h
  have hf : Function.Injective f := fun a b hab => hinj (congrArg Subtype.val hab)
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hpx

theorem pair_generated_field_is_algebraic (X : transcendence_data_diophantine_approximation_framework_2) {γ : Type} (c : γ → X.K) (hc : X.κ = gen c) (x : X.K) :
    IsAlgebraic (gen (Sum.elim c X.T)) x := by
  have hκ : X.κ ≤ gen (Sum.elim c X.T) := by
    rw [hc]
    exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨j, rfl⟩; exact ⟨.inl j, rfl⟩)
  have := X.basis.isAlgebraic_field
  have hx : IsAlgebraic (IntermediateField.adjoin X.κ (Set.range X.T)) x := Algebra.IsAlgebraic.isAlgebraic x
  have hle : IntermediateField.adjoin X.κ (Set.range X.T) ≤ IntermediateField.extendScalars hκ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.mem_extendScalars hκ).2 (IntermediateField.subset_adjoin _ _ ⟨.inr i, rfl⟩)
  exact is_algebraic_of_subalgebra_image _ (fun a => (IntermediateField.mem_extendScalars hκ).1 (hle a.2))
    (algebraMap (IntermediateField.adjoin X.κ (Set.range X.T)) X.K).injective hx

theorem adjoin_single_in_span_powers {L K : Type*} [Field L] [Field K] [Algebra L K] {t x : K} (ht : IsAlgebraic L t) {n : ℕ}
    (hn : (minpoly L t).natDegree ≤ n) (hx : x ∈ IntermediateField.adjoin L {t}) :
    x ∈ Submodule.span L (Set.range fun k : Fin n => t ^ (k : ℕ)) := by
  have hx' : x ∈ Algebra.adjoin L {t} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ht]; exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := hx'
  have hint := ht.isIntegral
  have hlt : (p %ₘ minpoly L t).natDegree < n :=
    (Polynomial.natDegree_modByMonic_lt p (minpoly.monic hint)
      (fun h => by simpa [h] using minpoly.natDegree_pos hint)).trans_le hn
  change Polynomial.aeval t p ∈ _
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval L t),
    Polynomial.aeval_eq_sum_range' hlt]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, ?_⟩, rfl⟩)
  simpa using hi

theorem adjoin_scalar_multiple_eq {L K : Type*} [Field L] [Field K] [Algebra L K] (δ : L) (hδ : δ ≠ 0) (t : K) :
    IntermediateField.adjoin L {algebraMap L K δ * t} = IntermediateField.adjoin L {t} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact mul_mem (IntermediateField.algebraMap_mem _ δ) (IntermediateField.mem_adjoin_simple_self L t)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h := mul_mem (IntermediateField.algebraMap_mem (IntermediateField.adjoin L {algebraMap L K δ * t}) δ⁻¹)
      (IntermediateField.mem_adjoin_simple_self L (algebraMap L K δ * t))
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hδ, map_one, one_mul] at h

end Algebra

section Evaluation

variable {K : Type} [Field K] [CharZero K] {γ ι : Type} (c : γ → K) (x : ι → K)

def mv_poly_eval_to_adjoin : MvPolynomial (γ ⊕ ι) ℤ →+* gen (Sum.elim c x) :=
  eval₂Hom (Int.castRingHom _) fun i => ⟨Sum.elim c x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩

theorem algebra_map_eval_eq_aeval (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (gen (Sum.elim c x)) K (mv_poly_eval_to_adjoin c x P) = ring_hom_from_pq c x P := by
  change algebraMap _ K (MvPolynomial.eval₂ _ _ P) = _
  have h : (algebraMap (gen (Sum.elim c x)) K).comp (Int.castRingHom (gen (Sum.elim c x))) = Int.castRingHom K :=
    RingHom.ext_int _ _
  rw [eval₂_comp_left, h]
  rfl

omit [CharZero K] in
theorem evaluation_via_sum_elim_equals_aeval (P : MvPolynomial (γ ⊕ ι) ℤ) : ring_hom_from_pq c x P = aeval (Sum.elim c x) P := by
  rw [ring_hom_from_pq, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem poly_eval_map_eq_aeval (t : K) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    poly_eval_via_split_hom c x t a = Polynomial.aeval t (a.map (mv_poly_eval_to_adjoin c x)) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map,
    show (algebraMap (gen (Sum.elim c x)) K).comp (mv_poly_eval_to_adjoin c x) = ring_hom_from_pq c x from
      RingHom.ext (algebra_map_eval_eq_aeval c x)]
  rfl

end Evaluation

section approximation_condition_weighted_triple_approximation

variable {G : ℕ → ℕ}

theorem power_preserves_height_bound_polynomial_ball_containment (hR : size_bound_class.number_field_p_adic_transfer G) (E : alg_indep_data_algebraic_independence_bounding) {N : ℕ} {t : E.K} (ht : bounded_dependence_with_constant N E.y t) {k : ℕ}
    (hk : k ≤ N) : bounded_dependence_with_constant (G N) E.y (t ^ k) :=
  (hR E N Unit).1 (fun _ => t) (t ^ k) (fun _ => ht)
    ⟨X () ^ k, 1, integrality_degree_monotone_polynomial_homogenization_lift (by simpa using hk) (pow_bounded_complexity_framework (mvpoly_variable_satisfies ()) k),
      integrality_degree_monotone_polynomial_homogenization_lift (Nat.zero_le N) one_has_property, by simp, by simp⟩

theorem eval_poly_shifted_approximation (hR : size_bound_class.number_field_p_adic_transfer G) (E : alg_indep_data_algebraic_independence_bounding) {N : ℕ} {ι : Type} (v : ι → E.K)
    (boolean_component_weight : ∀ i, bounded_dependence_with_constant N E.y (v i)) {P : MvPolynomial ι ℤ} (hP : main_estimates_and_descent N P) :
    bounded_dependence_with_constant (G N) E.y (aeval v P) :=
  (hR E N ι).1 v _ boolean_component_weight ⟨P, 1, hP, integrality_degree_monotone_polynomial_homogenization_lift (Nat.zero_le N) one_has_property, by simp, by simp⟩

theorem span_element_rational_representation (hG : good_function_structure_probabilistic_independence_bounds G) (hSp : size_bound_class.Span G) (hQ : size_bound_class.Quot G) (E : alg_indep_data_algebraic_independence_bounding) {N : ℕ} {γ : Type}
    [Fintype γ] (v : γ → E.K) {n : ℕ} (z : Fin n → E.K) (x : E.K) (boolean_component_weight : E.good_tuple_structure_truncated_gauge_approximation N v) (hz : E.good_tuple_structure_truncated_gauge_approximation N z)
    (hx : bounded_dependence_with_constant N E.y x) (hmem : x ∈ Submodule.span (gen v) (Set.range z)) :
    ∃ (a : Fin n → E.K) (p q : Fin n → MvPolynomial γ ℤ), x = ∑ k, a k * z k ∧ ∀ k, main_estimates_and_descent (G (G N)) (p k) ∧
      main_estimates_and_descent (G (G N)) (q k) ∧ aeval v (q k) ≠ 0 ∧ aeval v (q k) * a k = aeval v (p k) := by
  obtain ⟨a, ha, rfl⟩ := hSp E N γ (Fin n) v z x boolean_component_weight hz hx hmem
  have h := grow_function_dominates_power hG N
  have hv' : E.good_tuple_structure_truncated_gauge_approximation (G N) v := ⟨boolean_component_weight.1.trans h, boolean_component_weight.2.1.trans h, fun l => property_monotone_degree_transcendence_basis_existence_3_3 h (boolean_component_weight.2.2 l)⟩
  have hq : ∀ k, bounded_rational_expression (G (G N)) v (a k) := fun k => hQ E (G N) γ v (a k) hv' (ha k).2 (ha k).1
  choose p q hpq using hq
  exact ⟨a, p, q, rfl, hpq⟩

end approximation_condition_weighted_triple_approximation

theorem clear_denominator_identity {K : Type} [CommRing K] {γ : Type} {n : ℕ} (v : γ → K) (a : Fin n → K)
    (p q : Fin n → MvPolynomial γ ℤ) (h : ∀ k, aeval v (q k) * a k = aeval v (p k)) (k : Fin n) :
    aeval v (p k * ∏ i ∈ Finset.univ.erase k, q i) = aeval v (∏ i, q i) * a k := by
  rw [map_mul, ← h k, map_prod, map_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
  ring

theorem product_height_bound_single {γ : Type} {n m : ℕ} (p q : Fin n → MvPolynomial γ ℤ) (hp : ∀ k, main_estimates_and_descent m (p k))
    (hq : ∀ k, main_estimates_and_descent m (q k)) (k : Fin n) : main_estimates_and_descent (m + n * m) (p k * ∏ i ∈ Finset.univ.erase k, q i) :=
  integrality_degree_monotone_polynomial_homogenization_lift (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans (by simp))) _)
    (product_degree_bound_homogenization_degree_bounds_2 (hp k) (mv_poly_degree_prod _ _ fun i _ => hq i))

theorem product_height_bound_polynomial_ball_containment {γ : Type} {n m : ℕ} (q : Fin n → MvPolynomial γ ℤ) (hq : ∀ k, main_estimates_and_descent m (q k)) :
    main_estimates_and_descent (n * m) (∏ k, q k) := by
  simpa using mv_poly_degree_prod Finset.univ q fun k _ => hq k

end polynomial_ball_containment

open polynomial_ball_containment in
theorem main_theorem_field_extension_transfer_3 : polynomial_ball_containment := by
  intro G G' hL intro_hypothesis_2 g X τ γ ι _ _ _ y c w hS
  obtain ⟨hG, hG'⟩ := hL
  obtain ⟨h_extra_19, hR, -, -, hQ, hSp, -, -, -, -, -, h_t_2⟩ := intro_hypothesis_2
  classical
  let E : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hcard := hS.card_le
  have it : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => iterate_monotone_in_exponent_height_bounds_transfer hG h g
  have h0 : ∀ i, g ≤ G^[i] g := fun i => it (Nat.zero_le i)
  have h_case : ∀ i, bounded_dependence_with_constant g y (Sum.elim c X.T i) := by
    rintro (j | i)
    exacts [hS.size.1 j, hS.size.2.2 i]
  have truncated_gauge_approx : ∀ N, g ≤ N → E.good_tuple_structure_truncated_gauge_approximation N (Sum.elim c X.T) := fun N h =>
    ⟨by show Fintype.card τ ≤ N; omega, by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
      fun i => property_monotone_degree_transcendence_basis_existence_3_3 h (h_case i)⟩
  obtain ⟨h_total_degree_bound_4, -, h_nonneg_16, h_fourth_component_3, hd, aeval_in_gen⟩ := h_t_2 E g (γ ⊕ Fin X.s) ι (Sum.elim c X.T) w (truncated_gauge_approx g le_rfl)
    ⟨by show Fintype.card τ ≤ g; omega, by omega, hS.size.2.1⟩ fun l => pair_generated_field_is_algebraic X c hS.base (w l)
  obtain ⟨d, d_finrank⟩ : ∃ d, (minpoly (gen (Sum.elim c X.T)) h_total_degree_bound_4).natDegree = d := ⟨_, rfl⟩
  rw [d_finrank] at hd
  have moller_column_decomposition : d ≤ G^[1] g := hd
  have bounded_dep_iter : bounded_dependence_with_constant (G^[1] g) y h_total_degree_bound_4 := h_nonneg_16
  have h_wilson_identity : ∀ k ≤ d, bounded_dependence_with_constant (G^[2] g) y (h_total_degree_bound_4 ^ k) := fun k hk =>
    power_preserves_height_bound_polynomial_ball_containment hR E bounded_dep_iter (hk.trans moller_column_decomposition)
  have h_nilpotent_2 : h_total_degree_bound_4 ^ d ∈ Submodule.span (gen (Sum.elim c X.T)) (Set.range fun k : Fin d => h_total_degree_bound_4 ^ (k : ℕ)) :=
    adjoin_single_in_span_powers h_fourth_component_3 d_finrank.le (pow_mem (IntermediateField.mem_adjoin_simple_self _ h_total_degree_bound_4) d)
  have h12 : G^[1] g ≤ G^[2] g := it (by norm_num)
  obtain ⟨a, p, q, hsum, hpq⟩ := span_element_rational_representation hG hSp hQ E (N := G^[2] g) (Sum.elim c X.T)
    (fun k : Fin d => h_total_degree_bound_4 ^ (k : ℕ)) (h_total_degree_bound_4 ^ d) (truncated_gauge_approx _ (h0 2))
    ⟨by show Fintype.card τ ≤ _; have := h0 2; omega, by simp only [Fintype.card_fin]; omega,
      fun k => h_wilson_identity k k.2.le⟩ (h_wilson_identity d le_rfl) h_nilpotent_2
  have hp : ∀ k, main_estimates_and_descent (G^[4] g) (p k) := fun k => (hpq k).1
  have hq : ∀ k, main_estimates_and_descent (G^[4] g) (q k) := fun k => (hpq k).2.1
  have hdm : d ≤ G^[4] g := moller_column_decomposition.trans (it (by norm_num))
  have h_poly_ineq_2 : G^[4] g + G^[4] g * G^[4] g + G^[4] g * G^[4] g * G^[4] g ≤ G^[5] g :=
    iterate_growth_cubic_bound hG g le_rfl
  have h1 : d * G^[4] g ≤ G^[4] g * G^[4] g := Nat.mul_le_mul_right _ hdm
  obtain ⟨b, hb⟩ : ∃ b : Fin d → MvPolynomial (γ ⊕ Fin X.s) ℤ,
      ∀ k, b k = p k * (∏ i ∈ Finset.univ.erase k, q i) * (∏ i, q i) ^ (d - 1 - (k : ℕ)) := ⟨_, fun _ => rfl⟩
  have h_place_height : ∀ k, main_estimates_and_descent (G^[5] g) (b k) := by
    intro k
    rw [hb k]
    refine integrality_degree_monotone_polynomial_homogenization_lift ?_ (product_degree_bound_homogenization_degree_bounds_2 (product_height_bound_single p q hp hq k) (pow_bounded_complexity_framework (product_height_bound_polynomial_ball_containment q hq) (d - 1 - k)))
    have h2 : (d - 1 - k) * (d * G^[4] g) ≤ G^[4] g * G^[4] g * G^[4] g := by
      calc (d - 1 - k) * (d * G^[4] g) ≤ G^[4] g * (G^[4] g * G^[4] g) := Nat.mul_le_mul (by omega) h1
        _ = _ := by ring
    omega
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ),
      W = Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ) := ⟨_, rfl⟩
  have h_bound_58 : bounded_univariate_poly_of_mv (G^[5] g) W := hW ▸ X_pow_minus_sum b (moller_column_decomposition.trans (it (by norm_num))) h_place_height
  have w_integral_x : W.degree = d := by
    rw [hW, Polynomial.degree_sub_eq_left_of_degree_lt] <;> rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt b
  have h_mapped_monic_2 : W.Monic := hW ▸ Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt b)
  have h_log_height_nonneg_2 : ring_hom_from_pq c X.T (∏ i, q i) ≠ 0 := by
    rw [evaluation_via_sum_elim_equals_aeval, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun k _ => (hpq k).2.2.1
  obtain ⟨ϑ, h_threshold_pos⟩ : ∃ ϑ, ϑ = ring_hom_from_pq c X.T (∏ i, q i) * h_total_degree_bound_4 := ⟨_, rfl⟩
  have hδ : bounded_dependence_with_constant (G^[6] g) y (ring_hom_from_pq c X.T (∏ i, q i)) := by
    rw [evaluation_via_sum_elim_equals_aeval]
    exact eval_poly_shifted_approximation hR E (N := G^[5] g) _ (fun i => property_monotone_degree_transcendence_basis_existence_3_3 (h0 5) (h_case i))
      (integrality_degree_monotone_polynomial_homogenization_lift (by omega) (product_height_bound_polynomial_ball_containment q hq))
  have delta_kernel_prop : bounded_dependence_with_constant (G^[7] g) y ϑ := by
    rw [h_threshold_pos]
    exact (h_extra_19 E (G^[6] g) _ _ hδ (property_monotone_degree_transcendence_basis_existence_3_3 (it (by norm_num)) bounded_dep_iter)).2.1
  have house_pow_le_pow_house : ∀ k ≤ d, bounded_dependence_with_constant (G^[8] g) y (ϑ ^ k) := fun k hk =>
    power_preserves_height_bound_polynomial_ball_containment hR E delta_kernel_prop (hk.trans (moller_column_decomposition.trans (it (by norm_num))))
  have h_is_integral_8 : IsIntegral (gen (Sum.elim c X.T)) h_total_degree_bound_4 := h_fourth_component_3.isIntegral
  have h_is_algebraic_2 : IsAlgebraic (gen (Sum.elim c X.T)) ϑ := pair_generated_field_is_algebraic X c hS.base ϑ
  have h_is_integral_9 := h_is_algebraic_2.isIntegral
  have h_lower_bound_2 : mv_poly_eval_to_adjoin c X.T (∏ i, q i) ≠ 0 := fun h => h_log_height_nonneg_2 (by rw [← algebra_map_eval_eq_aeval, h, map_zero])
  have hadj : IntermediateField.adjoin (gen (Sum.elim c X.T)) {ϑ} =
      IntermediateField.adjoin (gen (Sum.elim c X.T)) {h_total_degree_bound_4} := by
    rw [h_threshold_pos, ← algebra_map_eval_eq_aeval]
    exact adjoin_scalar_multiple_eq _ h_lower_bound_2 h_total_degree_bound_4
  have total_coeff_degree : (minpoly (gen (Sum.elim c X.T)) ϑ).natDegree = d := by
    rw [← d_finrank, ← IntermediateField.adjoin.finrank h_is_integral_9, ← IntermediateField.adjoin.finrank h_is_integral_8, hadj]
  have htop : ∀ x : X.K, x ∈ IntermediateField.adjoin (gen (Sum.elim c X.T)) {ϑ} := by
    intro x
    rw [hadj]
    have hle : gen (Sum.elim c w) ≤
        (IntermediateField.adjoin (gen (Sum.elim c X.T)) {h_total_degree_bound_4}).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j | l, rfl⟩
      · exact (IntermediateField.mem_restrictScalars ℚ).2 (IntermediateField.algebraMap_mem _
          (⟨c j, IntermediateField.subset_adjoin ℚ _ ⟨.inl j, rfl⟩⟩ : gen (Sum.elim c X.T)))
      · exact (IntermediateField.mem_restrictScalars ℚ).2 (aeval_in_gen l)
    have hx : x ∈ gen (Sum.elim c w) := by
      rw [hS.top]
      exact IntermediateField.mem_top
    exact (IntermediateField.mem_restrictScalars ℚ).1 (hle hx)
  have h_w_nonneg : poly_eval_via_split_hom c X.T ϑ W = 0 := by
    have log_height_bound_2 : ∀ k : Fin d, ring_hom_from_pq c X.T (b k) * ϑ ^ (k : ℕ) =
        ring_hom_from_pq c X.T (∏ i, q i) ^ d * (a k * h_total_degree_bound_4 ^ (k : ℕ)) := by
      intro k
      have hk := k.2
      have hnum : ring_hom_from_pq c X.T (p k * ∏ i ∈ Finset.univ.erase k, q i) = ring_hom_from_pq c X.T (∏ i, q i) * a k := by
        rw [evaluation_via_sum_elim_equals_aeval, evaluation_via_sum_elim_equals_aeval]
        exact clear_denominator_identity _ a p q (fun k => (hpq k).2.2.2) k
      rw [hb k, map_mul (ring_hom_from_pq c X.T) (p k * ∏ i ∈ Finset.univ.erase k, q i), hnum, map_pow, h_threshold_pos, mul_pow]
      calc _ = ring_hom_from_pq c X.T (∏ i, q i) ^ (1 + (d - 1 - (k : ℕ)) + k) * (a k * h_total_degree_bound_4 ^ (k : ℕ)) := by ring
        _ = _ := by rw [show 1 + (d - 1 - (k : ℕ)) + k = d by omega]
    rw [hW]
    simp only [poly_eval_via_split_hom, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rw [Finset.sum_congr rfl fun k _ => log_height_bound_2 k, ← Finset.mul_sum, ← hsum, h_threshold_pos, mul_pow, sub_self]
  have h_nat_degree : (W.map (mv_poly_eval_to_adjoin c X.T)).natDegree = d := by
    rw [h_mapped_monic_2.natDegree_map, Polynomial.natDegree_eq_of_degree_eq_some w_integral_x]
  have map_eq_minpoly : W.map (mv_poly_eval_to_adjoin c X.T) = minpoly (gen (Sum.elim c X.T)) ϑ :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic h_is_integral_9) (h_mapped_monic_2.map _)
      (minpoly.dvd _ _ (by rw [← poly_eval_map_eq_aeval]; exact h_w_nonneg)) (by rw [h_nat_degree, total_coeff_degree])
  have h5 : G^[5] g ≤ G' g := (it (by norm_num)).trans (hG' g)
  refine ⟨ϑ, W, property_monotone_degree_transcendence_basis_existence_3_3 ((it (by norm_num)).trans (hG' g)) delta_kernel_prop,
    ⟨h_bound_58.1.trans h5, fun k => integrality_degree_monotone_polynomial_homogenization_lift h5 (h_bound_58.2 k)⟩, h_mapped_monic_2, h_w_nonneg, ?_, ?_, ?_⟩
  · rw [poly_eval_map_eq_aeval, ← Polynomial.derivative_map, map_eq_minpoly]
    exact (minpoly.irreducible h_is_integral_9).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)
  · intro a' ha' ha0 k
    by_contra kernel_nonzero
    have is_unit_preserved_under_ring_map : a'.map (mv_poly_eval_to_adjoin c X.T) ≠ 0 := fun h => kernel_nonzero (by
      rw [← algebra_map_eval_eq_aeval, ← Polynomial.coeff_map, h, Polynomial.coeff_zero, map_zero])
    have hle := minpoly.degree_le_of_ne_zero _ ϑ is_unit_preserved_under_ring_map (by rw [← poly_eval_map_eq_aeval]; exact ha0)
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero h_is_integral_9), total_coeff_degree] at hle
    exact lt_irrefl _ ((hle.trans Polynomial.degree_map_le).trans_lt (ha'.trans_eq w_integral_x))
  · intro g' hg' x hx
    have it' : ∀ {i j : ℕ}, i ≤ j → G^[i] g' ≤ G^[j] g' := fun h => iterate_monotone_in_exponent_height_bounds_transfer hG h g'
    have k_nonneg : ∀ i, g' ≤ G^[i] g' := fun i => it' (Nat.zero_le i)
    have hgg : ∀ i, G^[i] g ≤ G^[i] g' := fun i => iterate_monotone_in_argument hG i hg'
    have h_exp_bound_10 : d ≤ G^[8] g' := moller_column_decomposition.trans ((it (by norm_num)).trans (hgg 8))
    obtain ⟨a₂, p₂, q₂, log_absnorm_sum, span_element⟩ := span_element_rational_representation hG hSp hQ E (N := G^[8] g') (Sum.elim c X.T)
      (fun k : Fin d => ϑ ^ (k : ℕ)) x (truncated_gauge_approx _ (hg'.trans (k_nonneg 8)))
      ⟨by show Fintype.card τ ≤ _; have := k_nonneg 8; omega, by simp only [Fintype.card_fin]; omega,
        fun k => property_monotone_degree_transcendence_basis_existence_3_3 (hgg 8) (house_pow_le_pow_house k k.2.le)⟩ (property_monotone_degree_transcendence_basis_existence_3_3 (k_nonneg 8) hx)
      (adjoin_single_in_span_powers h_is_algebraic_2 total_coeff_degree.le (htop x))
    have hp₂ : ∀ k, main_estimates_and_descent (G^[10] g') (p₂ k) := fun k => (span_element k).1
    have hq₂ : ∀ k, main_estimates_and_descent (G^[10] g') (q₂ k) := fun k => (span_element k).2.1
    have h_support_singleton : d ≤ G^[10] g' := h_exp_bound_10.trans (it' (by norm_num))
    have h_poly_ineq : G^[10] g' + G^[10] g' * G^[10] g' + G^[10] g' * G^[10] g' * G^[10] g' ≤ G^[11] g' :=
      iterate_growth_cubic_bound hG g' le_rfl
    have h_coeff_eq_8 : d * G^[10] g' ≤ G^[10] g' * G^[10] g' := Nat.mul_le_mul_right _ h_support_singleton
    have hd_one_one : G^[11] g' ≤ G' g' := (it' (by norm_num)).trans (hG' g')
    refine ⟨∏ k, q₂ k, ∑ k : Fin d, Polynomial.C (p₂ k * ∏ i ∈ Finset.univ.erase k, q₂ i) * Polynomial.X ^ (k : ℕ),
      integrality_degree_monotone_polynomial_homogenization_lift (by omega) (product_height_bound_polynomial_ball_containment q₂ hq₂),
      sum_poly _ (by omega) fun k => integrality_degree_monotone_polynomial_homogenization_lift (by omega) (product_height_bound_single p₂ q₂ hp₂ hq₂ k), ?_, ?_⟩
    · rw [evaluation_via_sum_elim_equals_aeval, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun k _ => (span_element k).2.2.1
    · rw [log_absnorm_sum, Finset.mul_sum]
      simp only [poly_eval_via_split_hom, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [evaluation_via_sum_elim_equals_aeval, evaluation_via_sum_elim_equals_aeval, clear_denominator_identity _ a₂ p₂ q₂ (fun k => (span_element k).2.2.2) k]
      ring

end bounded_height_framework.V.algebraic_independence_bounding.Field
