module
public import Proofs.rational_function_persistence
public import Proofs.polynomial_divisibility_lift
import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data bounded_height_framework.V.number_field_p_adic_transfer bounded_height_framework.V.number_field_p_adic_transfer.polynomial_divisibility_lift_2
open Fintype (card)

section system_height_transfer
variable {γ ι φ : Type}

private def sum_abs_coeffs_bounded_complexity_framework {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : sum_abs_coeffs_bounded_complexity_framework P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem nat_abs_sum_add_le_number_field_approximation_and_witt_vectors {σ : Type} (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by
  classical
  rw [nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (support_add (p := P) (q := Q)),
    nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (Finset.subset_union_left (s₂ := Q.support)),
    nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem poly_coeff_sum_monomial_leq {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (monomial m c) = c.natAbs := by
  classical
  unfold sum_abs_coeffs_bounded_complexity_framework
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem nat_abs_sum_finsum_le {σ κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∑ j ∈ s, f j) ≤ ∑ j ∈ s, sum_abs_coeffs_bounded_complexity_framework (f j) := by
  classical
  refine Finset.induction_on s (by simp [sum_abs_coeffs_bounded_complexity_framework]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (nat_abs_sum_add_le_number_field_approximation_and_witt_vectors _ _).trans (Nat.add_le_add_left ih _)

private def variable_injection_to_option_sum : γ ⊕ ι → Option γ ⊕ independent_pair_structure ι φ :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

private def left_component_sum (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => e) (fun _ => 0) v

private def weight_on_right_component (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => 0) (fun _ => e) v

private theorem component_sums_partition_total (s : γ ⊕ ι →₀ ℕ) :
    left_component_sum s + weight_on_right_component s = s.sum fun _ e => e := by
  unfold left_component_sum weight_on_right_component
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v <;> simp

private def degree_preserving_exponent_map (K : ℕ) (s : γ ⊕ ι →₀ ℕ) : Option γ ⊕ independent_pair_structure ι φ →₀ ℕ :=
  s.mapDomain variable_injection_to_option_sum + Finsupp.single (.inl none) (K - left_component_sum s) +
    Finsupp.single (.inr (.inl none)) (K - weight_on_right_component s)

private def of_constant_weight (φ : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ :=
  ∑ s ∈ P.support, monomial (degree_preserving_exponent_map K s) (P.coeff s)

private theorem aeval_monomial_formula_witt_vector_valuation_filtration_3 {κ μ R : Type} [CommRing R] (c : κ → R) (x : μ → R)
    (m : κ ⊕ μ →₀ ℕ) (a : ℤ) :
    eval_at_derivation c x (monomial m a) = a * m.prod fun v e => Sum.elim c x v ^ e := by
  simp [eval_at_derivation, eval₂_monomial]

private theorem constant_substitution_product {R : Type} [CommRing R] (N M : R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v e => Sum.elim (fun _ => N) (fun _ => M) v ^ e) =
      N ^ left_component_sum s * M ^ weight_on_right_component s := by
  unfold left_component_sum weight_on_right_component Finsupp.sum Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp

private theorem evaluation_identity_under_transform (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hK : P.totalDegree ≤ K)
    {R : Type} [CommRing R] (c' : Option γ → R) (x : independent_pair_structure ι φ → R) (c : γ → R) (t : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    eval_at_derivation c' x (of_constant_weight φ K P) = (c' none * x (.inl none)) ^ K * eval_at_derivation c t P := by
  have boolean_component_weight : ∀ v, Sum.elim c' x (variable_injection_to_option_sum (φ := φ) v) =
      Sum.elim (fun _ => c' none) (fun _ => x (.inl none)) v * Sum.elim c t v := by
    rintro (g | l) <;> simp [variable_injection_to_option_sum, hc, hx]
  have h_nat_degree_bound_3 : ∀ s ∈ P.support, eval_at_derivation c' x (monomial (degree_preserving_exponent_map K s) (P.coeff s)) =
      (c' none * x (.inl none)) ^ K * eval_at_derivation c t (monomial s (P.coeff s)) := by
    intro s hs
    have hd := (le_totalDegree hs).trans hK
    have hlr := component_sums_partition_total s
    have e1 : c' none ^ left_component_sum s * c' none ^ (K - left_component_sum s) = c' none ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have e2 :
        x (.inl none) ^ weight_on_right_component s * x (.inl none) ^ (K - weight_on_right_component s) = x (.inl none) ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [aeval_monomial_formula_witt_vector_valuation_filtration_3, aeval_monomial_formula_witt_vector_valuation_filtration_3, degree_preserving_exponent_map,
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ => pow_add _ _ _)]
    simp only [boolean_component_weight, mul_pow, Finsupp.prod_mul, constant_substitution_product, Sum.elim_inl, Sum.elim_inr]
    rw [← e1, ← e2]
    ring
  simp only [of_constant_weight, map_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl h_nat_degree_bound_3

private theorem transform_doubles_degree_bound (K : ℕ) {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : main_estimates_and_descent K P) :
    main_estimates_and_descent (2 * K) (of_constant_weight φ K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hd := (le_totalDegree hs).trans hP.1
    have hlr := component_sums_partition_total s
    rw [degree_preserving_exponent_map, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    change (s.sum fun _ e => e) + _ + _ ≤ _
    simp only [id_eq]
    omega
  · have h : sum_abs_coeffs_bounded_complexity_framework (of_constant_weight φ K P) ≤ sum_abs_coeffs_bounded_complexity_framework P :=
      (nat_abs_sum_finsum_le _ _).trans_eq (by simp only [poly_coeff_sum_monomial_leq]; rfl)
    exact h.trans (hP.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

end system_height_transfer


section Laws
variable {σ κ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem degree_bound_monotone_number_field_approximation_and_witt_vectors_2 (h : g ≤ g') (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P 0).1 h hP

private theorem variable_satisfies_degree_bound (i : σ) : main_estimates_and_descent 1 (X i : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.1 i

private theorem degree_bound_neg_number_field_approximation_and_witt_vectors (hP : main_estimates_and_descent g P) : main_estimates_and_descent g (-P) :=
  (bounded_poly_closure_properties_holds σ σ g 0 P 0).2.2.2.2.1 hP

private theorem from_log_bound (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g Q) : main_estimates_and_descent (g + 1) (P + Q) :=
  (bounded_poly_closure_properties_holds σ σ g 0 P Q).2.2.2.2.2.1 hP hQ

private theorem degree_bound_mul_number_field_approximation_and_witt_vectors (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g' Q) : main_estimates_and_descent (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem degree_bound_pow_number_field_approximation_and_witt_vectors (hP : main_estimates_and_descent g P) (k : ℕ) : main_estimates_and_descent (k * g) (P ^ k) :=
  (bounded_poly_closure_properties_holds σ σ g 0 P 0).2.2.2.2.2.2.2.1 hP k

private theorem inductive_hyp_preserves_membership_extended (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, main_estimates_and_descent g (f i)) :
    main_estimates_and_descent (g + s.card) (∑ i ∈ s, f i) :=
  ((bounded_poly_closure_properties_holds σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem degree_bound_finset_prod_number_field_approximation_and_witt_vectors (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, main_estimates_and_descent g (f i)) :
    main_estimates_and_descent (s.card * g) (∏ i ∈ s, f i) :=
  ((bounded_poly_closure_properties_holds σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2

private theorem degree_bound_polynomial_eval {q : Polynomial (MvPolynomial σ ℤ)} {r : MvPolynomial σ ℤ}
    (hq : bounded_univariate_poly_of_mv g q) (hr : main_estimates_and_descent g r) : main_estimates_and_descent ((g + 1) ^ 2) (q.eval r) := by
  rw [Polynomial.eval_eq_sum_range]
  have log_height_bound_2 : ∀ i ∈ Finset.range (q.natDegree + 1), main_estimates_and_descent (g + g * g) (q.coeff i * r ^ i) :=
    fun i hi => degree_bound_monotone_number_field_approximation_and_witt_vectors_2 (Nat.add_le_add_left (Nat.mul_le_mul_right g
      (by have := Finset.mem_range.mp hi; have := hq.1; omega)) g)
      (degree_bound_mul_number_field_approximation_and_witt_vectors (hq.2 i) (degree_bound_pow_number_field_approximation_and_witt_vectors hr i))
  refine degree_bound_monotone_number_field_approximation_and_witt_vectors_2 ?_ (inductive_hyp_preserves_membership_extended _ _ log_height_bound_2)
  rw [Finset.card_range]
  have := hq.1
  nlinarith

end Laws

section System
variable {γ ι ζ φ : Type} [Fintype φ]

private def hilbert_nullstellensatz_auxiliary_polynomial (K A : ℕ) (valuation_ratio_condition_etale_subring_valuation : MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ)
    (germ_at_zero_2 poly_map_2 : φ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ) : MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ :=
  (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
    (X (.inr (.inl none)) ^ A * valuation_ratio_condition_etale_subring_valuation * (∏ f, germ_at_zero_2 f) *
      (∏ f, (X (.inr (independent_pair_structure.mk_n_pair f true)) * X (.inr (independent_pair_structure.mk_n_pair f false)))) *
      X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
      ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (independent_pair_structure.mk_n_pair f true)) ^ A * poly_map_2 f)

private def define_base_polynomial (K e : ℕ) (valuation_ratio_condition_etale_subring_valuation approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition : MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ)
    (germ_at_zero_2 : φ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ) : MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ :=
  X (.inl none) * X (.inr (.inl none)) * approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition * valuation_ratio_condition_etale_subring_valuation * (∏ f, germ_at_zero_2 f) *
    (∏ f, (X (.inr (independent_pair_structure.mk_n_pair f true)) * X (.inr (independent_pair_structure.mk_n_pair f false)))) *
    X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e

private def define_linear_polynomial (K A : ℕ) (valuation_ratio_condition_etale_subring_valuation : MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ)
    (germ_at_zero_2 poly_map_2 : φ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ)
    (modular_family_torsion : φ × ζ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ) :
    non_indep_bounded_is_small ζ φ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ :=
  fun l => Option.elim l
    ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * valuation_ratio_condition_etale_subring_valuation * (∏ f, germ_at_zero_2 f) *
        (∏ f, (X (.inr (independent_pair_structure.mk_n_pair f true)) * X (.inr (independent_pair_structure.mk_n_pair f false)))) *
        X (.inr (.inr (.inr 1)))) *
      (X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (independent_pair_structure.mk_n_pair f true)) ^ A * poly_map_2 f -
        X (.inr (.inr (.inr 0))) *
          ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (independent_pair_structure.mk_n_pair f false)) ^ A * poly_map_2 f))
    fun h_hyp => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * (∏ f, germ_at_zero_2 f) *
        (∏ f, (X (.inr (independent_pair_structure.mk_n_pair f true)) * X (.inr (independent_pair_structure.mk_n_pair f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (independent_pair_structure.mk_n_pair f true)) ^ A * poly_map_2 f) *
      (X (.inr (independent_pair_structure.mk_n_pair h_hyp.1 h_hyp.2.1)) * modular_family_torsion (h_hyp.1, h_hyp.2.2))

open Classical in
private theorem main_construction_property_number_field_approximation_and_witt_vectors (𝒜 : group_action_separation_structure γ ι ζ φ) (hW : 𝒜.W.natDegree = 1) (K A e : ℕ)
    (valuation_ratio_condition_etale_subring_valuation approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition : MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ)
    (germ_at_zero_2 poly_map_2 : φ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ)
    (modular_family_torsion : φ × ζ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ)
    (hD : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : independent_pair_structure ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        eval_at_derivation c' x valuation_ratio_condition_etale_subring_valuation = (c' none * x (.inl none)) ^ K * eval_at_derivation c t 𝒜.D)
    (hP : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : independent_pair_structure ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        eval_at_derivation c' x approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition =
          (c' none * x (.inl none)) ^ K * eval_at_derivation c t (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hB : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : independent_pair_structure ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, eval_at_derivation c' x (germ_at_zero_2 f) =
          (c' none * x (.inl none)) ^ K * eval_at_derivation c t ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : independent_pair_structure ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ proper_subgroup_existence : φ × ζ, eval_at_derivation c' x (modular_family_torsion proper_subgroup_existence) =
          (c' none * x (.inl none)) ^ K * eval_at_derivation c t ((𝒜.z proper_subgroup_existence.1 proper_subgroup_existence.2).eval (-𝒜.W.coeff 0)))
    (hE : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : independent_pair_structure ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, eval_at_derivation c' x (poly_map_2 f) = (c' none * x (.inl none)) ^ K *
          eval_at_derivation c t (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    unit_criterion_property 𝒜 A e (hilbert_nullstellensatz_auxiliary_polynomial K A valuation_ratio_condition_etale_subring_valuation germ_at_zero_2 poly_map_2) (define_base_polynomial K e valuation_ratio_condition_etale_subring_valuation approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition germ_at_zero_2) (define_linear_polynomial K A valuation_ratio_condition_etale_subring_valuation germ_at_zero_2 poly_map_2 modular_family_torsion) := by
  intro R _ c' x
  refine ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩
  · simp only [hilbert_nullstellensatz_auxiliary_polynomial, map_mul, map_pow, aeval_sum_var, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have bounded_integral_power_and_root := linear_polynomial_evaluation 𝒜 hW c t Θ hΘ
    have h_tau_3 : ∀ j s, eval_at_derivation c' x
          (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (independent_pair_structure.mk_n_pair f s)) ^ A * poly_map_2 f) =
        (c' none * x (.inl none)) ^ K *
          weighted_sum_expression_number_field_p_adic_transfer A x (eval_at_derivation c t 𝒜.D)
            (fun f => eval_at_derivation c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, aeval_sum_var, Sum.elim_inr, hE R c' x c t hc hx, map_prod,
        weighted_sum_expression_number_field_p_adic_transfer, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [hilbert_nullstellensatz_auxiliary_polynomial, define_base_polynomial, bounded_integral_power_and_root, map_mul, map_pow, map_prod, aeval_sum_var, Sum.elim_inl,
      Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, h_tau_3]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [define_linear_polynomial, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, aeval_sum_var, Sum.elim_inl, Sum.elim_inr,
            hB R c' x c t hc hx,
            one_point_weighted_sum_probabilistic_independence_bounds R c' x c t hc hx, h_tau_3] at h'
          exact (unit_scaling_equivalence hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [define_linear_polynomial, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, aeval_sum_var, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_tau_3] at h'
          exact (unit_scaling_equation_rearrangement hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [define_linear_polynomial, Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, aeval_sum_var, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_tau_3]
          exact (unit_scaling_equation_rearrangement hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [define_linear_polynomial, Option.elim]
          simp only [map_mul, map_pow, map_prod, aeval_sum_var, Sum.elim_inl, Sum.elim_inr,
            hB R c' x c t hc hx,
            one_point_weighted_sum_probabilistic_independence_bounds R c' x c t hc hx, h_tau_3]
          exact (unit_scaling_equivalence hu hD' (by ring)).mpr (hs f s i)

end System


section Bounds
variable {γ ι ζ φ : Type} [Fintype φ]

private theorem construction_degree_bound_number_field_approximation_and_witt_vectors {g H K A e : ℕ} (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g) (hK : K ≤ H)
    {valuation_ratio_condition_etale_subring_valuation approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition : MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ}
    {germ_at_zero_2 poly_map_2 : φ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ}
    {modular_family_torsion : φ × ζ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ} (hD : main_estimates_and_descent H valuation_ratio_condition_etale_subring_valuation) (hP : main_estimates_and_descent H approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition)
    (hB : ∀ f, main_estimates_and_descent H (germ_at_zero_2 f)) (hE : ∀ f, main_estimates_and_descent H (poly_map_2 f)) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ proper_subgroup_existence, main_estimates_and_descent H (modular_family_torsion proper_subgroup_existence)) :
    main_estimates_and_descent (4 * (g + 2) * (H + 2)) (hilbert_nullstellensatz_auxiliary_polynomial K A valuation_ratio_condition_etale_subring_valuation germ_at_zero_2 poly_map_2) ∧
      main_estimates_and_descent (4 * (g + 2) * (H + 2)) (define_base_polynomial K e valuation_ratio_condition_etale_subring_valuation approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition germ_at_zero_2) ∧
      ∀ l, main_estimates_and_descent (4 * (g + 2) * (H + 2)) (define_linear_polynomial K A valuation_ratio_condition_etale_subring_valuation germ_at_zero_2 poly_map_2 modular_family_torsion l) := by
  have h_card_mul_le : card φ * H ≤ g * H := Nat.mul_le_mul_right H hφ
  have h_idempotent_eq : ∀ u v : Option γ ⊕ independent_pair_structure ι φ, main_estimates_and_descent (1 + 1) (X u * X v : MvPolynomial _ ℤ) :=
    fun u v => degree_bound_mul_number_field_approximation_and_witt_vectors (variable_satisfies_degree_bound u) (variable_satisfies_degree_bound v)
  have h_bounded_height_2 : main_estimates_and_descent (card φ * H) (∏ f, germ_at_zero_2 f) := by
    simpa using degree_bound_finset_prod_number_field_approximation_and_witt_vectors Finset.univ germ_at_zero_2 fun f _ => hB f
  have h_bounded_height_5 : main_estimates_and_descent (card φ * (1 + 1))
      (∏ f, (X (.inr (independent_pair_structure.mk_n_pair f true)) * X (.inr (independent_pair_structure.mk_n_pair f false)) :
        MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ)) := by
    simpa using degree_bound_finset_prod_number_field_approximation_and_witt_vectors Finset.univ _ fun f _ => h_idempotent_eq _ _
  have h_intro_16 : ∀ (j : Fin 4) (s : Bool), main_estimates_and_descent (1 + A * 1 + H + card φ)
      (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (independent_pair_structure.mk_n_pair f s)) ^ A * poly_map_2 f :
        MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ) := by
    intro j s
    simpa using inductive_hyp_preserves_membership_extended Finset.univ _ fun f _ =>
      degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_mul_number_field_approximation_and_witt_vectors (variable_satisfies_degree_bound _) (degree_bound_pow_number_field_approximation_and_witt_vectors (variable_satisfies_degree_bound _) A)) (hE f)
  have h_bounded_height : main_estimates_and_descent (A * 1 + H + card φ * H + card φ * (1 + 1) + 1 + 1)
      (X (.inr (.inl none)) ^ A * valuation_ratio_condition_etale_subring_valuation * (∏ f, germ_at_zero_2 f) *
        (∏ f, (X (.inr (independent_pair_structure.mk_n_pair f true)) * X (.inr (independent_pair_structure.mk_n_pair f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1)))) :=
    degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_pow_number_field_approximation_and_witt_vectors (variable_satisfies_degree_bound _) A) hD) h_bounded_height_2) h_bounded_height_5)
      (variable_satisfies_degree_bound _)) (variable_satisfies_degree_bound _)
  refine ⟨degree_bound_monotone_number_field_approximation_and_witt_vectors_2 ?_ (degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_pow_number_field_approximation_and_witt_vectors (h_idempotent_eq _ _) (K + 1)) (degree_bound_mul_number_field_approximation_and_witt_vectors h_bounded_height (h_intro_16 2 true))),
    degree_bound_monotone_number_field_approximation_and_witt_vectors_2 ?_ (degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_mul_number_field_approximation_and_witt_vectors
      (h_idempotent_eq _ _) hP) hD) h_bounded_height_2) h_bounded_height_5) (variable_satisfies_degree_bound _)) (degree_bound_pow_number_field_approximation_and_witt_vectors (h_idempotent_eq _ _) K))
      (degree_bound_pow_number_field_approximation_and_witt_vectors (variable_satisfies_degree_bound _) e)),
    ?_⟩
  · nlinarith
  · nlinarith
  rintro (_ | ⟨f, s, i⟩)
  · have hsub := from_log_bound (degree_bound_monotone_number_field_approximation_and_witt_vectors_2 (le_max_left _ (1 + (1 + A * 1 + H + card φ)))
      (degree_bound_mul_number_field_approximation_and_witt_vectors (variable_satisfies_degree_bound (.inr (.inr (.inr 1)))) (h_intro_16 2 true)))
      (degree_bound_monotone_number_field_approximation_and_witt_vectors_2 (le_max_right (1 + (1 + A * 1 + H + card φ)) _)
        (degree_bound_neg_number_field_approximation_and_witt_vectors (degree_bound_mul_number_field_approximation_and_witt_vectors (variable_satisfies_degree_bound (.inr (.inr (.inr 0)))) (h_intro_16 3 false))))
    rw [← sub_eq_add_neg, max_self] at hsub
    have h_computable_exp := degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_mul_number_field_approximation_and_witt_vectors
      (degree_bound_pow_number_field_approximation_and_witt_vectors (variable_satisfies_degree_bound (.inr (.inl none))) A) hD) h_bounded_height_2) h_bounded_height_5) (variable_satisfies_degree_bound (.inr (.inr (.inr 1))))
    refine degree_bound_monotone_number_field_approximation_and_witt_vectors_2 ?_ (degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_pow_number_field_approximation_and_witt_vectors (h_idempotent_eq _ _) (K + 1)) h_computable_exp) hsub)
    nlinarith
  · have h_computable_exp := degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_mul_number_field_approximation_and_witt_vectors
      (degree_bound_pow_number_field_approximation_and_witt_vectors (variable_satisfies_degree_bound (.inr (.inl none))) A) h_bounded_height_2) h_bounded_height_5)
      (variable_satisfies_degree_bound (.inr (.inr (.inr 0))))) (variable_satisfies_degree_bound (.inr (.inr (.inr 1))))
    refine degree_bound_monotone_number_field_approximation_and_witt_vectors_2 ?_ (degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_mul_number_field_approximation_and_witt_vectors (degree_bound_pow_number_field_approximation_and_witt_vectors (h_idempotent_eq _ _) (K + 1))
      (degree_bound_mul_number_field_approximation_and_witt_vectors h_computable_exp (h_intro_16 2 true))) (degree_bound_mul_number_field_approximation_and_witt_vectors (variable_satisfies_degree_bound _) (one_point_weighted_sum_probabilistic_independence_bounds _)))
    nlinarith

private theorem le_G_prime {a : ℕ} {G G' : ℕ → ℕ} (h : matrix_reduction_relation a G G') (b : ℕ) :
    tower_growth_function_number_field_approximation_and_witt_vectors a b ≤ G' b := by
  obtain ⟨⟨hmono, h_growth_axioms⟩, hG'⟩ := h
  have homogeneous_component_id : ∀ y, y ≤ G y := fun y =>
    (Nat.lt_of_lt_of_le (by omega : y < a + y + 2)
      (Nat.le_self_pow (by positivity) (a + y + 2))).le.trans (h_growth_axioms y)
  have fiber_product_construction : ∀ n y, y ≤ G^[n] y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [Function.iterate_succ_apply']; exact (ih y).trans (homogeneous_component_id _)
  calc tower_growth_function_number_field_approximation_and_witt_vectors a b ≤ G b := h_growth_axioms b
    _ ≤ G (G^[8] b) := hmono (fiber_product_construction 8 b)
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := hG' b

private theorem growth_function_lower_bound_number_field_approximation_and_witt_vectors_4 (a g : ℕ) : 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g := by
  have h1 : (g + 1) ^ 3 ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (g + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : 16 ≤ (g + 2) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  calc 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ 16 * (g + 2) ^ 4 := by nlinarith
    _ ≤ (g + 2) ^ 4 * (g + 2) ^ 4 := Nat.mul_le_mul_right _ h3
    _ = (g + 2) ^ 8 := by ring
    _ ≤ (a + g + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        (le_trans (by norm_num : 8 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))

end Bounds

open Classical in
private theorem zeta_measure_existence {γ ι ζ φ : Type} [Fintype φ] (𝒜 : group_action_separation_structure γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1) (K A e g : ℕ) (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g)
    (prod_ne_zero_2 : main_estimates_and_descent K 𝒜.D) (hPK : main_estimates_and_descent K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hBK : ∀ f, main_estimates_and_descent K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (proper_subgroup_bound : ∀ proper_subgroup_existence : φ × ζ, main_estimates_and_descent K ((𝒜.z proper_subgroup_existence.1 proper_subgroup_existence.2).eval (-𝒜.W.coeff 0)))
    (energy_eq : ∀ f, main_estimates_and_descent K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    ∃ den cof num, main_estimates_and_descent (4 * (g + 2) * (2 * K + 2)) den ∧
      main_estimates_and_descent (4 * (g + 2) * (2 * K + 2)) cof ∧
      (∀ l, main_estimates_and_descent (4 * (g + 2) * (2 * K + 2)) (num l)) ∧ unit_criterion_property 𝒜 A e den cof num := by
  have hb := construction_degree_bound_number_field_approximation_and_witt_vectors (ζ := ζ) (H := 2 * K) (K := K) hφ hA he (by omega)
    (transform_doubles_degree_bound (φ := φ) K prod_ne_zero_2) (transform_doubles_degree_bound (φ := φ) K hPK)
    (fun f => transform_doubles_degree_bound (φ := φ) K (hBK f)) (fun f => transform_doubles_degree_bound (φ := φ) K (energy_eq f))
    (fun proper_subgroup_existence => transform_doubles_degree_bound (φ := φ) K (proper_subgroup_bound proper_subgroup_existence))
  refine ⟨_, _, _, hb.1, hb.2.1, hb.2.2, main_construction_property_number_field_approximation_and_witt_vectors 𝒜 hW K A e (of_constant_weight φ K 𝒜.D)
    (of_constant_weight φ K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => of_constant_weight φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => of_constant_weight φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)))
    (fun proper_subgroup_existence => of_constant_weight φ K ((𝒜.z proper_subgroup_existence.1 proper_subgroup_existence.2).eval (-𝒜.W.coeff 0))) ?_ ?_ ?_ ?_ ?_⟩
  · exact fun R _ c' x c t hc hx => evaluation_identity_under_transform K _ prod_ne_zero_2.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx => evaluation_identity_under_transform K _ hPK.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => evaluation_identity_under_transform K _ (hBK f).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx proper_subgroup_existence => evaluation_identity_under_transform K _ (proper_subgroup_bound proper_subgroup_existence).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => evaluation_identity_under_transform K _ (energy_eq f).1 c' x c t hc hx

public theorem hypothesis_bundle_number_field_approximation_and_witt_vectors.main_theorem_instance_number_field_approximation_and_witt_vectors_3 : torus_chart_compatibility degree_one_factorization_existence := by
  intro a G G' reduce_polynomial_identity_to_S γ ι ζ φ _ _ 𝒜 A e g hW hsize hcov
  classical
  obtain ⟨h_valuation_bound_5, h_first_4, h_z_pow_mem, h_cov_fourth⟩ := hcov
  have hφ : card φ ≤ g := by omega
  have hr : main_estimates_and_descent g (-𝒜.W.coeff 0) := degree_bound_neg_number_field_approximation_and_witt_vectors (h_first_4.2 0)
  have hβ : ∀ f, main_estimates_and_descent ((g + 1) ^ 2) ((𝒜.β f).eval (-𝒜.W.coeff 0)) :=
    fun f => degree_bound_polynomial_eval (h_cov_fourth f) hr
  have hgb : g ≤ (g + 1) ^ 2 := by nlinarith
  have h_derivative_bound_2 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hPK : main_estimates_and_descent ((g + 1) ^ 3) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)) := by
    refine degree_bound_monotone_number_field_approximation_and_witt_vectors_2 ?_ (degree_bound_finset_prod_number_field_approximation_and_witt_vectors Finset.univ _ fun f _ => hβ f)
    rw [Finset.card_univ]
    calc card φ * (g + 1) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (g + 1) ^ 3 := by ring
  have energy_eq : ∀ f, main_estimates_and_descent ((g + 1) ^ 3)
      (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)) := by
    intro f
    refine degree_bound_monotone_number_field_approximation_and_witt_vectors_2 ?_ (degree_bound_mul_number_field_approximation_and_witt_vectors h_valuation_bound_5 (degree_bound_finset_prod_number_field_approximation_and_witt_vectors _ _ fun f' _ => hβ f'))
    have hc : (Finset.univ.erase f).card ≤ g := (Finset.card_le_univ _).trans hφ
    calc g + (Finset.univ.erase f).card * (g + 1) ^ 2 ≤ (g + 1) ^ 2 + g * (g + 1) ^ 2 :=
          Nat.add_le_add hgb (Nat.mul_le_mul_right _ hc)
      _ = (g + 1) ^ 3 := by ring
  obtain ⟨den, cof, num, h1, h2, h3, hp⟩ :=
    zeta_measure_existence 𝒜 hW ((g + 1) ^ 3) A e g hφ (by omega) (by omega)
    (degree_bound_monotone_number_field_approximation_and_witt_vectors_2 (hgb.trans h_derivative_bound_2) h_valuation_bound_5) hPK (fun f => degree_bound_monotone_number_field_approximation_and_witt_vectors_2 h_derivative_bound_2 (hβ f))
    (fun proper_subgroup_existence => degree_bound_monotone_number_field_approximation_and_witt_vectors_2 h_derivative_bound_2 (degree_bound_polynomial_eval (h_z_pow_mem proper_subgroup_existence.1 proper_subgroup_existence.2) hr)) energy_eq
  have hT := (growth_function_lower_bound_number_field_approximation_and_witt_vectors_4 a g).trans (le_G_prime reduce_polynomial_identity_to_S g)
  exact ⟨den, cof, num, degree_bound_monotone_number_field_approximation_and_witt_vectors_2 hT h1, degree_bound_monotone_number_field_approximation_and_witt_vectors_2 hT h2,
    fun l => degree_bound_monotone_number_field_approximation_and_witt_vectors_2 hT (h3 l), hp⟩

end bounded_height_framework.V.four_distinct_indices
