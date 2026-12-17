import Proofs.witt_vector_approximation
import Proofs.polynomial_height_bounds
import Proofs.mv_poly_scaling_eval

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework bounded_height_framework.V MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

section iterated_homogenization
variable {γ ι φ : Type}

private def sum_abs_coeffs_bounded_complexity_framework {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem height_sum_over_support {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : sum_abs_coeffs_bounded_complexity_framework P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem poly_coeff_sum_add_leq {σ : Type} (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by
  classical
  rw [height_sum_over_support (support_add (p := P) (q := Q)),
    height_sum_over_support (Finset.subset_union_left (s₂ := Q.support)),
    height_sum_over_support (Finset.subset_union_right (s₁ := P.support)),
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

private theorem coeff_norm_finset_sum_le {σ κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∑ j ∈ s, f j) ≤ ∑ j ∈ s, sum_abs_coeffs_bounded_complexity_framework (f j) := by
  classical
  refine Finset.induction_on s (by simp [sum_abs_coeffs_bounded_complexity_framework]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (poly_coeff_sum_add_leq _ _).trans (Nat.add_le_add_left ih _)

private def sum_elim_to_option_sum : γ ⊕ ι → Option γ ⊕ approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

private def left_component_sum (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => e) (fun _ => 0) v

private def weight_on_right_component (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => 0) (fun _ => e) v

private theorem component_sums_partition_total (s : γ ⊕ ι →₀ ℕ) :
    left_component_sum s + weight_on_right_component s = s.sum fun _ e => e := by
  unfold left_component_sum weight_on_right_component
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v <;> simp

private def pad_finsupp_to_K (K : ℕ) (s : γ ⊕ ι →₀ ℕ) : Option γ ⊕ approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ →₀ ℕ :=
  s.mapDomain sum_elim_to_option_sum + Finsupp.single (.inl none) (K - left_component_sum s) +
    Finsupp.single (.inr (.inl none)) (K - weight_on_right_component s)

private def reindex_mvpoly (φ : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial (Option γ ⊕ approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ) ℤ :=
  ∑ s ∈ P.support, monomial (pad_finsupp_to_K K s) (P.coeff s)

private theorem eval_monomial_formula_witt_vector_approximation_2_3 {κ μ R : Type} [CommRing R] (c : κ → R) (x : μ → R)
    (m : κ ⊕ μ →₀ ℕ) (a : ℤ) :
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (monomial m a) = a * m.prod fun v e => Sum.elim c x v ^ e := by
  simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, eval₂_monomial]

private theorem constant_substitution_product {R : Type} [CommRing R] (N M : R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v e => Sum.elim (fun _ => N) (fun _ => M) v ^ e) =
      N ^ left_component_sum s * M ^ weight_on_right_component s := by
  unfold left_component_sum weight_on_right_component Finsupp.sum Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp

private theorem eval_reindexed_poly_factorization (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hK : P.totalDegree ≤ K)
    {R : Type} [CommRing R] (c' : Option γ → R) (x : approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ → R) (c : γ → R) (t
        : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x (reindex_mvpoly φ K P) = (c' none * x (.inl none)) ^ K * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t P := by
  have boolean_component_weight : ∀ v, Sum.elim c' x (sum_elim_to_option_sum (φ := φ) v) =
      Sum.elim (fun _ => c' none) (fun _ => x (.inl none)) v * Sum.elim c t v := by
    rintro (g | l) <;> simp [sum_elim_to_option_sum, hc, hx]
  have h_nat_degree_bound : ∀ s ∈ P.support, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x (monomial (pad_finsupp_to_K K s) (P.coeff s)) =
      (c' none * x (.inl none)) ^ K * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t (monomial s (P.coeff s)) := by
    intro s hs
    have hd := (le_totalDegree hs).trans hK
    have hlr := component_sums_partition_total s
    have e1 : c' none ^ left_component_sum s * c' none ^ (K - left_component_sum s) = c' none ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have e2 :
        x (.inl none) ^ weight_on_right_component s * x (.inl none) ^ (K - weight_on_right_component s) = x (.inl none) ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [eval_monomial_formula_witt_vector_approximation_2_3, eval_monomial_formula_witt_vector_approximation_2_3, pad_finsupp_to_K,
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ => pow_add _ _ _)]
    simp only [boolean_component_weight, mul_pow, Finsupp.prod_mul, constant_substitution_product, Sum.elim_inl, Sum.elim_inr]
    rw [← e1, ← e2]
    ring
  simp only [reindex_mvpoly, map_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl h_nat_degree_bound

private theorem transform_doubles_degree_bound (K : ℕ) {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : main_estimates_and_descent K P) :
    main_estimates_and_descent (2 * K) (reindex_mvpoly φ K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hd := (le_totalDegree hs).trans hP.1
    have hlr := component_sums_partition_total s
    rw [pad_finsupp_to_K, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    change (s.sum fun _ e => e) + _ + _ ≤ _
    simp only [id_eq]
    omega
  · have h : sum_abs_coeffs_bounded_complexity_framework (reindex_mvpoly φ K P) ≤ sum_abs_coeffs_bounded_complexity_framework P :=
      (coeff_norm_finset_sum_le _ _).trans_eq (by simp only [poly_coeff_sum_monomial_leq]; rfl)
    exact h.trans (hP.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

end iterated_homogenization

section Laws
variable {σ κ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem monotone_witt_vector_approximation_2 (h : g ≤ g') (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  (height_bound_main.bounded_poly_closure_main_result σ σ g g' P 0).1 h hP

private theorem variable_witt_vector_approximation_2 (i : σ) : main_estimates_and_descent 1 (X i : MvPolynomial σ ℤ) :=
  (height_bound_main.bounded_poly_closure_main_result σ σ 0 0 0 0).2.2.1 i

private theorem neg_witt_vector_approximation_2 (hP : main_estimates_and_descent g P) : main_estimates_and_descent g (-P) :=
  (height_bound_main.bounded_poly_closure_main_result σ σ g 0 P 0).2.2.2.2.1 hP

private theorem add_witt_vector_approximation_2 (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g Q) : main_estimates_and_descent (g + 1) (P + Q) :=
  (height_bound_main.bounded_poly_closure_main_result σ σ g 0 P Q).2.2.2.2.2.1 hP hQ

private theorem mul_witt_vector_approximation_2 (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g' Q) : main_estimates_and_descent (g + g') (P * Q) :=
  (height_bound_main.bounded_poly_closure_main_result σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem valuation_pow_mul_witt_vector_approximation_2 (hP : main_estimates_and_descent g P) (k : ℕ) : main_estimates_and_descent (k * g) (P ^ k) :=
  (height_bound_main.bounded_poly_closure_main_result σ σ g 0 P 0).2.2.2.2.2.2.2.1 hP k

private theorem perturbed_sum_growth_bound (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, main_estimates_and_descent g (f i)) :
    main_estimates_and_descent (g + s.card) (∑ i ∈ s, f i) :=
  ((height_bound_main.bounded_poly_closure_main_result σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem valuation_prod_bound (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, main_estimates_and_descent g (f i)) :
    main_estimates_and_descent (s.card * g) (∏ i ∈ s, f i) :=
  ((height_bound_main.bounded_poly_closure_main_result σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2

private theorem degree_bound_polynomial_eval {q : Polynomial (MvPolynomial σ ℤ)} {r : MvPolynomial σ ℤ}
    (hq : bounded_univariate_poly_of_mv g q) (hr : main_estimates_and_descent g r) : main_estimates_and_descent ((g + 1) ^ 2) (q.eval r) := by
  rw [Polynomial.eval_eq_sum_range]
  have log_height_bound : ∀ i ∈ Finset.range (q.natDegree + 1), main_estimates_and_descent (g + g * g) (q.coeff i * r ^ i) :=
    fun i hi => monotone_witt_vector_approximation_2 (Nat.add_le_add_left (Nat.mul_le_mul_right g
      (by have := Finset.mem_range.mp hi; have := hq.1; omega)) g)
      (mul_witt_vector_approximation_2 (hq.2 i) (valuation_pow_mul_witt_vector_approximation_2 hr i))
  refine monotone_witt_vector_approximation_2 ?_ (perturbed_sum_growth_bound _ _ log_height_bound)
  rw [Finset.card_range]
  have := hq.1
  nlinarith

end Laws

section System
variable {γ ι ζ φ : Type} [Fintype φ]

private def construct_num_poly (K A : ℕ) (complexified_derivative_map : MvPolynomial (Option γ ⊕ approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ) ℤ)
    (germ_at_zero poly_map : φ → MvPolynomial (Option γ ⊕ approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ) ℤ) : MvPolynomial (Option γ ⊕
                  approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ) ℤ :=
  (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
    (X (.inr (.inl none)) ^ A * complexified_derivative_map * (∏ f, germ_at_zero f) *
      (∏ f, (X (.inr (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f true)) * X (.inr
          (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f false)))) *
      X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
      ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f true)) ^ A
          * poly_map f)

private def construct_den_poly (K e : ℕ) (complexified_derivative_map is_real_differentiable : MvPolynomial (Option γ ⊕ approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ) ℤ)
    (germ_at_zero : φ → MvPolynomial (Option γ ⊕ approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ) ℤ) : MvPolynomial (Option γ ⊕
                  approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ) ℤ :=
  X (.inl none) * X (.inr (.inl none)) * is_real_differentiable * complexified_derivative_map * (∏ f, germ_at_zero f) *
    (∏ f, (X (.inr (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f true)) * X (.inr
        (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f false)))) *
    X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e

private def construct_coeff_poly (K A : ℕ) (complexified_derivative_map : MvPolynomial (Option γ ⊕ approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ) ℤ)
    (germ_at_zero poly_map : φ → MvPolynomial (Option γ ⊕ approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ) ℤ)
    (modular_family_torsion : φ × ζ → MvPolynomial (Option γ ⊕ approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ) ℤ) :
    approximation_teichmuller.number_field_p_adic_transfer.numerator_index_type_height_function_properties ζ φ → MvPolynomial (Option γ ⊕ approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ) ℤ :=
  fun l => Option.elim l
    ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * complexified_derivative_map * (∏ f, germ_at_zero f) *
        (∏ f, (X (.inr (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f true)) * X (.inr
            (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f false)))) *
        X (.inr (.inr (.inr 1)))) *
      (X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f true))
              ^ A * poly_map f -
        X (.inr (.inr (.inr 0))) *
          ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f false))
              ^ A * poly_map f))
    fun h_hyp => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * (∏ f, germ_at_zero f) *
        (∏ f, (X (.inr (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f true)) * X (.inr
            (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f true)) ^
            A * poly_map f) *
      (X (.inr (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair h_hyp.1 h_hyp.2.1)) * modular_family_torsion (h_hyp.1, h_hyp.2.2))

open Classical in
private theorem evaluation_substitution_lemma (𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ ι ζ φ) (hW : 𝒜.W.natDegree = 1) (K A e : ℕ)
    (complexified_derivative_map is_real_differentiable : MvPolynomial (Option γ ⊕ approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ) ℤ)
    (germ_at_zero poly_map : φ → MvPolynomial (Option γ ⊕ approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ) ℤ)
    (modular_family_torsion : φ × ζ → MvPolynomial (Option γ ⊕ approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ) ℤ)
    (hD : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x complexified_derivative_map = (c' none * x (.inl none)) ^ K * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D)
    (hP : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x is_real_differentiable =
          (c' none * x (.inl none)) ^ K * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hB : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x (germ_at_zero f) =
          (c' none * x (.inl none)) ^ K * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (morphism_evaluation_at_points : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ → R) (c : γ
                                   → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ proper_subgroup_existence : φ × ζ, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x (modular_family_torsion proper_subgroup_existence) =
          (c' none * x (.inl none)) ^ K * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t ((𝒜.z proper_subgroup_existence.1 proper_subgroup_existence.2).eval (-𝒜.W.coeff 0)))
    (hE : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x (poly_map f) = (c' none * x (.inl none)) ^ K *
          mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    approximation_teichmuller.number_field_p_adic_transfer.unit_equivalence_and_divisibility_condition 𝒜 A e (construct_num_poly K A complexified_derivative_map germ_at_zero poly_map) (construct_den_poly K e complexified_derivative_map is_real_differentiable germ_at_zero) (construct_coeff_poly K A complexified_derivative_map germ_at_zero poly_map
        modular_family_torsion) := by
  intro R _ c' x
  refine ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩
  · simp only [construct_num_poly, map_mul, map_pow, approximation_teichmuller.number_field_p_adic_transfer.mv_poly_eval_sum_inl_inr, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have bounded_integral_power_and_root := approximation_teichmuller.number_field_p_adic_transfer.linear_polynomial_eval_substitution 𝒜 hW c t Θ hΘ
    have h_tau_2 : ∀ j s, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x
          (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f s)) ^
              A * poly_map f) =
        (c' none * x (.inl none)) ^ K *
          approximation_teichmuller.number_field_p_adic_transfer.weighted_sum_expression_height_function_properties A x (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D)
            (fun f => mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, approximation_teichmuller.number_field_p_adic_transfer.mv_poly_eval_sum_inl_inr, Sum.elim_inr, hE R c' x c t hc
          hx, map_prod,
        approximation_teichmuller.number_field_p_adic_transfer.weighted_sum_expression_height_function_properties, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [construct_num_poly, construct_den_poly, bounded_integral_power_and_root, map_mul, map_pow, map_prod, approximation_teichmuller.number_field_p_adic_transfer.mv_poly_eval_sum_inl_inr,
        Sum.elim_inl,
      Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, h_tau_2]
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
          dsimp only [construct_coeff_poly, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, approximation_teichmuller.number_field_p_adic_transfer.mv_poly_eval_sum_inl_inr, Sum.elim_inl,
              Sum.elim_inr,
            hB R c' x c t hc hx,
            morphism_evaluation_at_points R c' x c t hc hx, h_tau_2] at h'
          exact (approximation_teichmuller.number_field_p_adic_transfer.unit_cancellation_mul hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [construct_coeff_poly, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, approximation_teichmuller.number_field_p_adic_transfer.mv_poly_eval_sum_inl_inr, Sum.elim_inl,
              Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_tau_2] at h'
          exact (approximation_teichmuller.number_field_p_adic_transfer.unit_linear_diophantine_equiv hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [construct_coeff_poly, Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, approximation_teichmuller.number_field_p_adic_transfer.mv_poly_eval_sum_inl_inr, Sum.elim_inl,
              Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_tau_2]
          exact (approximation_teichmuller.number_field_p_adic_transfer.unit_linear_diophantine_equiv hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [construct_coeff_poly, Option.elim]
          simp only [map_mul, map_pow, map_prod, approximation_teichmuller.number_field_p_adic_transfer.mv_poly_eval_sum_inl_inr, Sum.elim_inl,
              Sum.elim_inr,
            hB R c' x c t hc hx,
            morphism_evaluation_at_points R c' x c t hc hx, h_tau_2]
          exact (approximation_teichmuller.number_field_p_adic_transfer.unit_cancellation_mul hu hD' (by ring)).mpr (hs f s i)

end System

section Bounds
variable {γ ι ζ φ : Type} [Fintype φ]

private theorem valuation_of_constructed_polys {g H K A e : ℕ} (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g) (hK : K ≤ H)
    {complexified_derivative_map is_real_differentiable : MvPolynomial (Option γ ⊕ approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ) ℤ}
    {germ_at_zero poly_map : φ → MvPolynomial (Option γ ⊕ approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ) ℤ}
    {modular_family_torsion : φ × ζ → MvPolynomial (Option γ ⊕ approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ) ℤ} (hD : main_estimates_and_descent H complexified_derivative_map) (hP :
                            main_estimates_and_descent H is_real_differentiable)
    (hB : ∀ f, main_estimates_and_descent H (germ_at_zero f)) (hE : ∀ f, main_estimates_and_descent H (poly_map f)) (morphism_evaluation_at_points : ∀ proper_subgroup_existence, main_estimates_and_descent H (modular_family_torsion proper_subgroup_existence)) :
    main_estimates_and_descent (4 * (g + 2) * (H + 2)) (construct_num_poly K A complexified_derivative_map germ_at_zero poly_map) ∧
      main_estimates_and_descent (4 * (g + 2) * (H + 2)) (construct_den_poly K e complexified_derivative_map is_real_differentiable germ_at_zero) ∧
      ∀ l, main_estimates_and_descent (4 * (g + 2) * (H + 2)) (construct_coeff_poly K A complexified_derivative_map germ_at_zero poly_map modular_family_torsion l) := by
  have h_card_mul_le : card φ * H ≤ g * H := Nat.mul_le_mul_right H hφ
  have h_idempotent_eq : ∀ u v : Option γ ⊕ approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ, main_estimates_and_descent (1 + 1) (X u * X v :
      MvPolynomial _ ℤ) :=
    fun u v => mul_witt_vector_approximation_2 (variable_witt_vector_approximation_2 u) (variable_witt_vector_approximation_2 v)
  have h_bounded_height_2 : main_estimates_and_descent (card φ * H) (∏ f, germ_at_zero f) := by
    simpa using valuation_prod_bound Finset.univ germ_at_zero fun f _ => hB f
  have h_bounded_height_4 : main_estimates_and_descent (card φ * (1 + 1))
      (∏ f, (X (.inr (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f true)) * X (.inr
          (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f false)) :
        MvPolynomial (Option γ ⊕ approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ) ℤ)) := by
    simpa using valuation_prod_bound Finset.univ _ fun f _ => h_idempotent_eq _ _
  have h_intro_5 : ∀ (j : Fin 4) (s : Bool), main_estimates_and_descent (1 + A * 1 + H + card φ)
      (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f s)) ^ A *
          poly_map f :
        MvPolynomial (Option γ ⊕ approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type ι φ) ℤ) := by
    intro j s
    simpa using perturbed_sum_growth_bound Finset.univ _ fun f _ =>
      mul_witt_vector_approximation_2 (mul_witt_vector_approximation_2 (variable_witt_vector_approximation_2 _) (valuation_pow_mul_witt_vector_approximation_2 (variable_witt_vector_approximation_2 _) A)) (hE f)
  have h_bounded_height : main_estimates_and_descent (A * 1 + H + card φ * H + card φ * (1 + 1) + 1 + 1)
      (X (.inr (.inl none)) ^ A * complexified_derivative_map * (∏ f, germ_at_zero f) *
        (∏ f, (X (.inr (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f true)) * X (.inr
            (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1)))) :=
    mul_witt_vector_approximation_2 (mul_witt_vector_approximation_2 (mul_witt_vector_approximation_2 (mul_witt_vector_approximation_2 (mul_witt_vector_approximation_2 (valuation_pow_mul_witt_vector_approximation_2 (variable_witt_vector_approximation_2 _) A) hD) h_bounded_height_2) h_bounded_height_4)
      (variable_witt_vector_approximation_2 _)) (variable_witt_vector_approximation_2 _)
  refine ⟨monotone_witt_vector_approximation_2 ?_ (mul_witt_vector_approximation_2 (valuation_pow_mul_witt_vector_approximation_2 (h_idempotent_eq _ _) (K + 1)) (mul_witt_vector_approximation_2 h_bounded_height (h_intro_5 2 true))),
    monotone_witt_vector_approximation_2 ?_ (mul_witt_vector_approximation_2 (mul_witt_vector_approximation_2 (mul_witt_vector_approximation_2 (mul_witt_vector_approximation_2 (mul_witt_vector_approximation_2 (mul_witt_vector_approximation_2 (mul_witt_vector_approximation_2
      (h_idempotent_eq _ _) hP) hD) h_bounded_height_2) h_bounded_height_4) (variable_witt_vector_approximation_2 _)) (valuation_pow_mul_witt_vector_approximation_2 (h_idempotent_eq _ _) K))
      (valuation_pow_mul_witt_vector_approximation_2 (variable_witt_vector_approximation_2 _) e)),
    ?_⟩
  · nlinarith
  · nlinarith
  rintro (_ | ⟨f, s, i⟩)
  · have hsub := add_witt_vector_approximation_2 (monotone_witt_vector_approximation_2 (le_max_left _ (1 + (1 + A * 1 + H + card φ)))
      (mul_witt_vector_approximation_2 (variable_witt_vector_approximation_2 (.inr (.inr (.inr 1)))) (h_intro_5 2 true)))
      (monotone_witt_vector_approximation_2 (le_max_right (1 + (1 + A * 1 + H + card φ)) _)
        (neg_witt_vector_approximation_2 (mul_witt_vector_approximation_2 (variable_witt_vector_approximation_2 (.inr (.inr (.inr 0)))) (h_intro_5 3 false))))
    rw [← sub_eq_add_neg, max_self] at hsub
    have h_computable_exp := mul_witt_vector_approximation_2 (mul_witt_vector_approximation_2 (mul_witt_vector_approximation_2 (mul_witt_vector_approximation_2
      (valuation_pow_mul_witt_vector_approximation_2 (variable_witt_vector_approximation_2 (.inr (.inl none))) A) hD) h_bounded_height_2) h_bounded_height_4) (variable_witt_vector_approximation_2 (.inr (.inr (.inr 1))))
    refine monotone_witt_vector_approximation_2 ?_ (mul_witt_vector_approximation_2 (mul_witt_vector_approximation_2 (valuation_pow_mul_witt_vector_approximation_2 (h_idempotent_eq _ _) (K + 1)) h_computable_exp) hsub)
    nlinarith
  · have h_computable_exp := mul_witt_vector_approximation_2 (mul_witt_vector_approximation_2 (mul_witt_vector_approximation_2 (mul_witt_vector_approximation_2
      (valuation_pow_mul_witt_vector_approximation_2 (variable_witt_vector_approximation_2 (.inr (.inl none))) A) h_bounded_height_2) h_bounded_height_4)
      (variable_witt_vector_approximation_2 (.inr (.inr (.inr 0))))) (variable_witt_vector_approximation_2 (.inr (.inr (.inr 1))))
    refine monotone_witt_vector_approximation_2 ?_ (mul_witt_vector_approximation_2 (mul_witt_vector_approximation_2 (valuation_pow_mul_witt_vector_approximation_2 (h_idempotent_eq _ _) (K + 1))
      (mul_witt_vector_approximation_2 h_computable_exp (h_intro_5 2 true))) (mul_witt_vector_approximation_2 (variable_witt_vector_approximation_2 _) (morphism_evaluation_at_points _)))
    nlinarith

private theorem le_G_prime {a : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function a G G') (b : ℕ) :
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
private theorem zeta_function_exists {γ ι ζ φ : Type} [Fintype φ] (𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1) (K A e g : ℕ) (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g)
    (prod_ne_zero_x : main_estimates_and_descent K 𝒜.D) (hPK : main_estimates_and_descent K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hBK : ∀ f, main_estimates_and_descent K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (proper_subgroup_bound : ∀ proper_subgroup_existence : φ × ζ, main_estimates_and_descent K ((𝒜.z proper_subgroup_existence.1 proper_subgroup_existence.2).eval (-𝒜.W.coeff 0)))
    (energy_eq : ∀ f, main_estimates_and_descent K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    ∃ den cof num, main_estimates_and_descent (4 * (g + 2) * (2 * K + 2)) den ∧
      main_estimates_and_descent (4 * (g + 2) * (2 * K + 2)) cof ∧
      (∀ l, main_estimates_and_descent (4 * (g + 2) * (2 * K + 2)) (num l)) ∧ approximation_teichmuller.number_field_p_adic_transfer.unit_equivalence_and_divisibility_condition 𝒜 A e den cof
          num := by
  have hb := valuation_of_constructed_polys (ζ := ζ) (H := 2 * K) (K := K) hφ hA he (by omega)
    (transform_doubles_degree_bound (φ := φ) K prod_ne_zero_x) (transform_doubles_degree_bound (φ := φ) K hPK)
    (fun f => transform_doubles_degree_bound (φ := φ) K (hBK f)) (fun f => transform_doubles_degree_bound (φ := φ) K (energy_eq f))
    (fun proper_subgroup_existence => transform_doubles_degree_bound (φ := φ) K (proper_subgroup_bound proper_subgroup_existence))
  refine ⟨_, _, _, hb.1, hb.2.1, hb.2.2, evaluation_substitution_lemma 𝒜 hW K A e (reindex_mvpoly φ K 𝒜.D)
    (reindex_mvpoly φ K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => reindex_mvpoly φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => reindex_mvpoly φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)))
    (fun proper_subgroup_existence => reindex_mvpoly φ K ((𝒜.z proper_subgroup_existence.1 proper_subgroup_existence.2).eval (-𝒜.W.coeff 0))) ?_ ?_ ?_ ?_ ?_⟩
  · exact fun R _ c' x c t hc hx => eval_reindexed_poly_factorization K _ prod_ne_zero_x.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx => eval_reindexed_poly_factorization K _ hPK.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => eval_reindexed_poly_factorization K _ (hBK f).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx proper_subgroup_existence => eval_reindexed_poly_factorization K _ (proper_subgroup_bound proper_subgroup_existence).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => eval_reindexed_poly_factorization K _ (energy_eq f).1 c' x c t hc hx

theorem algorithm_requirements_bundle.holds_witt_vector_approximation_2 : induction_scheme_wrapper_number_field_approximation_and_witt_vectors height_bound_main.factorization_existence_statement := by
  intro a G G' reduce_polynomial_identity_to_S γ ι ζ φ _ _ 𝒜 A e g hW hsize hcov
  classical
  obtain ⟨h_valuation_bound_3, h_first_2, h_z_pow_mem, h_cov_fourth⟩ := hcov
  have hφ : card φ ≤ g := by omega
  have hr : main_estimates_and_descent g (-𝒜.W.coeff 0) := neg_witt_vector_approximation_2 (h_first_2.2 0)
  have hβ : ∀ f, main_estimates_and_descent ((g + 1) ^ 2) ((𝒜.β f).eval (-𝒜.W.coeff 0)) :=
    fun f => degree_bound_polynomial_eval (h_cov_fourth f) hr
  have hgb : g ≤ (g + 1) ^ 2 := by nlinarith
  have h_derivative_bound_2 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hPK : main_estimates_and_descent ((g + 1) ^ 3) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)) := by
    refine monotone_witt_vector_approximation_2 ?_ (valuation_prod_bound Finset.univ _ fun f _ => hβ f)
    rw [Finset.card_univ]
    calc card φ * (g + 1) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (g + 1) ^ 3 := by ring
  have energy_eq : ∀ f, main_estimates_and_descent ((g + 1) ^ 3)
      (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)) := by
    intro f
    refine monotone_witt_vector_approximation_2 ?_ (mul_witt_vector_approximation_2 h_valuation_bound_3 (valuation_prod_bound _ _ fun f' _ => hβ f'))
    have hc : (Finset.univ.erase f).card ≤ g := (Finset.card_le_univ _).trans hφ
    calc g + (Finset.univ.erase f).card * (g + 1) ^ 2 ≤ (g + 1) ^ 2 + g * (g + 1) ^ 2 :=
          Nat.add_le_add hgb (Nat.mul_le_mul_right _ hc)
      _ = (g + 1) ^ 3 := by ring
  obtain ⟨den, cof, num, h1, h2, h3, hp⟩ :=
    zeta_function_exists 𝒜 hW ((g + 1) ^ 3) A e g hφ (by omega) (by omega)
    (monotone_witt_vector_approximation_2 (hgb.trans h_derivative_bound_2) h_valuation_bound_3) hPK (fun f => monotone_witt_vector_approximation_2 h_derivative_bound_2 (hβ f))
    (fun proper_subgroup_existence => monotone_witt_vector_approximation_2 h_derivative_bound_2 (degree_bound_polynomial_eval (h_z_pow_mem proper_subgroup_existence.1 proper_subgroup_existence.2) hr)) energy_eq
  have hT := (growth_function_lower_bound_number_field_approximation_and_witt_vectors_4 a g).trans (le_G_prime reduce_polynomial_identity_to_S g)
  exact ⟨den, cof, num, monotone_witt_vector_approximation_2 hT h1, monotone_witt_vector_approximation_2 hT h2,
    fun l => monotone_witt_vector_approximation_2 hT (h3 l), hp⟩

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
