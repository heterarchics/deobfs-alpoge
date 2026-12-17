import Proofs.schanuel_transfer_property
import Proofs.mv_poly_l1_norm

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results
open bounded_height_framework MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.step_finite_decomposition
open Fintype (card)

namespace homogeneous_decomposition_height

theorem eval_sum_elim_eq_aeval_homogeneous_decomposition_height {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem option_eval_eq_aeval_homogeneous_decomposition_height {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (R : MvPolynomial (Option (γ ⊕ ι)) ℤ) :
    polynomial_eval_via_hom c x Θ (optionEquivLeft ℤ _ R) = aeval
        (fun o => o.elim Θ (Sum.elim c x)) R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    simp only [polynomial_eval_via_hom, optionEquivLeft_C, Polynomial.eval₂_C, algHom_C,
        algebraMap_int_eq]
    simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]
  | add p q hp hq => simp [polynomial_eval_via_hom, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [polynomial_eval_via_hom, map_mul, Polynomial.eval₂_mul] at *
    rw [hp]
    cases i with
    | none => simp [optionEquivLeft_X_none]
    | some j => simp [optionEquivLeft_X_some, eval_sum_elim_eq_aeval_homogeneous_decomposition_height]

theorem homogeneous_aeval_scaling_filtration_product_bounds {σ S : Type} [CommRing S] {P : MvPolynomial σ ℤ} {k : ℕ}
    (hP : P.IsHomogeneous k) (d : S) (y : σ → S) : aeval (fun i => d * y i) P =
        d ^ k * aeval y P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hk : ∑ i ∈ m.support, m i = k := by
    have := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk]
  ring

def homogeneous_decomposition_lift {σ : Type} (Q : MvPolynomial σ ℤ) (n : ℕ) : MvPolynomial (Option σ) ℤ :=
  ∑ k ∈ Finset.range (n + 1), X none ^ (n - k) * rename some (homogeneousComponent k Q)

theorem total_degree_aeval_scaling {σ S : Type} [CommRing S] {Q : MvPolynomial σ ℤ} {n : ℕ}
    (hQ : Q.totalDegree ≤ n)
    (d : S) (y : σ → S) :
    aeval (fun o => o.elim d fun i => d * y i) (homogeneous_decomposition_lift Q n) = d ^ n * aeval y Q := by
  have hsum : ∑ k ∈ Finset.range (n + 1), homogeneousComponent k Q = Q := by
    conv_rhs => rw [← sum_homogeneousComponent Q]
    refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_).symm
    rw [Finset.mem_range, not_lt] at hk
    exact homogeneousComponent_eq_zero k Q (by omega)
  conv_rhs => rw [← hsum]
  rw [homogeneous_decomposition_lift, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename]
  have : ((fun o : Option σ => o.elim d fun i => d * y i) ∘ some) = fun i => d * y i := rfl
  rw [this, homogeneous_aeval_scaling_filtration_product_bounds (homogeneousComponent_isHomogeneous k Q), ← mul_assoc]
  change d ^ (n - k) * d ^ k * _ = _
  rw [pow_sub_mul_pow d (by rw [Finset.mem_range] at hk; omega)]

theorem homogeneous_component_preserves_height {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : main_estimates_and_descent g Q)
    (k : ℕ) :
    main_estimates_and_descent g (homogeneousComponent k Q) := by
  have hsub : (homogeneousComponent k Q).support ⊆ Q.support := fun m hm => by
    rw [mem_support_iff, coeff_homogeneousComponent] at hm
    split_ifs at hm with h
    · exact mem_support_iff.2 hm
    · exact absurd rfl hm
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hQ.1, le_trans ?_ hQ.2⟩
  calc ∑ a ∈ (homogeneousComponent k Q).support, ((homogeneousComponent k Q).coeff a).natAbs
      ≤ ∑ a ∈ (homogeneousComponent k Q).support, (Q.coeff a).natAbs := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [coeff_homogeneousComponent]
        split_ifs <;> simp
    _ ≤ ∑ a ∈ Q.support, (Q.coeff a).natAbs := Finset.sum_le_sum_of_subset hsub

theorem height_bound_of_transformed_polynomial {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : main_estimates_and_descent g Q) :
    main_estimates_and_descent (3 * g + 1) (homogeneous_decomposition_lift Q g) := by
  have h := height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.sum_polynomial_norm_height_bounds (Finset.range (g + 1))
    (fun k => (X none ^ (g - k) * rename some (homogeneousComponent k Q) :
        MvPolynomial (Option σ) ℤ))
    (g := g + g) fun k _ => height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (by omega)
      (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.power_height_bound
          (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable none) (g - k))
          (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_rename_preserves (homogeneous_component_preserves_height hQ k) some))
  rw [Finset.card_range] at h
  exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (by omega) h

theorem evaluation_transfer_via_algebraic_independence {F K S γ ι : Type} [Field F] [Field K] [Algebra F K]
    [CommRing S]
    (c : γ → F) (t : ι → K) (ht : AlgebraicIndependent F t) (c' : γ → S) (T : ι → S)
    (hc : ideal_vanishes_at_point_multivariate_polynomial_homogeneous (multivariate_polynomial_homogeneous.recursive_system_structure.ideal_of_evaluation_map c) c') {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (algebraMap F K ∘ c) t f = 0) : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' T f = 0 := by
  let ψ : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι (MvPolynomial γ ℤ) :=
    eval₂Hom (C.comp (Int.castRingHom _)) (Sum.elim (fun j => C (X j)) X)
  have key : ∀ (R : Type) [CommRing R] (a : γ → R) (z : ι → R) (p : MvPolynomial (γ ⊕ ι) ℤ),
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous a z p = eval₂ (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z (ψ p) := by
    intro R _ a z p
    have : (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous a z : MvPolynomial (γ ⊕ ι) ℤ →+* R) =
        (eval₂Hom (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z).comp ψ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, ψ]
      · cases i <;> simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, ψ]
    exact congrArg (fun φ : MvPolynomial (γ ⊕ ι) ℤ →+* R => φ p) this
  have is_unit_preserved_under_ring_map : MvPolynomial.map (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] F).toRingHom (ψ f) = 0 := by
    refine (injective_iff_map_eq_zero _).1 ht _ ?_
    rw [key] at hf
    rw [aeval_def, eval₂_map]
    convert hf using 2
    ext p <;> simp
  have h_mapped_sub_exists : MvPolynomial.map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom (ψ f) = 0 := by
    ext m
    have h0 := congrArg (fun p => p.coeff m) is_unit_preserved_under_ring_map
    simp only [coeff_map, AddMonoidAlgebra.coeff_zero] at h0 ⊢
    exact hc _ (RingHom.mem_ker.2 h0)
  rw [key]
  have := congrArg (eval₂ (RingHom.id S) T) h_mapped_sub_exists
  rw [eval₂_map, RingHom.id_comp, eval₂_zero] at this
  exact this

theorem aeval_option_equiv_left_eq_eval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (fun o => o.elim Θ (Sum.elim c x)) ((optionEquivLeft ℤ _).symm p) =
        polynomial_eval_via_hom c x Θ p := by
  rw [← option_eval_eq_aeval_homogeneous_decomposition_height, AlgEquiv.apply_symm_apply]

theorem aeval_rename_some_eq_eval_g_lower_bound_identity_group {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) : aeval (fun o => o.elim Θ (Sum.elim c x)) (rename some p) =
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x p := by
  rw [aeval_rename, eval_sum_elim_eq_aeval_homogeneous_decomposition_height]
  rfl

theorem option_equiv_left_preserves_height {σ : Type} {N : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : bounded_univariate_poly_of_mv N p) :
    main_estimates_and_descent (2 * N + 1) ((optionEquivLeft ℤ σ).symm p) :=
  height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.gheight_option_bound (by rwa [AlgEquiv.apply_symm_apply])

theorem derivative_height_bound_homogeneous_decomposition_height {σ : Type} {g : ℕ} {W : Polynomial (MvPolynomial σ ℤ)}
    (hW : bounded_univariate_poly_of_mv g W) :
    bounded_univariate_poly_of_mv (2 * g) (Polynomial.derivative W) := by
  refine ⟨(Polynomial.natDegree_derivative_le W).trans (by have := hW.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_zero_x _
  have hk : k + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  rw [hC, two_mul]
  exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height (hW.2 (k + 1))
      (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_C_polynomial_l1_norm_height
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))

theorem derivative_nonzero_at_root {K γ ι : Type} [Field K] [CharZero K] (c : γ → K)
    (x : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h_int_structure : W.Monic) (hW : polynomial_eval_via_hom c x ϑ W = 0)
    (exists_orthogonal_nilpotent_element : multivariate_polynomial_homogeneous.recursive_system_structure.polynomial_coefficient_vanishing_integral_over_ideal c x ϑ W) : polynomial_eval_via_hom c x ϑ (Polynomial.derivative W) ≠
        0 := by
  intro h
  have hn : W.natDegree ≠ 0 := fun h0 => by
    rw [h_int_structure.natDegree_eq_zero] at h0
    rw [h0] at hW
    simp [polynomial_eval_via_hom] at hW
  have := exists_orthogonal_nilpotent_element _ (Polynomial.degree_derivative_lt h_int_structure.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn),
      h_int_structure.coeff_natDegree] at this
  simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous] at this
  exact_mod_cast this

theorem parameter_lower_bound {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : 1000 * (b + 1) ^ 2 ≤ G b := by
  have h1 : (b + 2) ^ 12 ≤ tower_growth_function_number_field_approximation_and_witt_vectors a b :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.zero_le a])).trans
        (Nat.pow_le_pow_left (by omega) _)
  have h2 : 2 ^ 10 ≤ (b + 2) ^ 10 := Nat.pow_le_pow_left (by omega) _
  have h3 : (b + 1) ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
  have h4 : (b + 2) ^ 12 = (b + 2) ^ 2 * (b + 2) ^ 10 := by ring
  have := hG.2 b
  nlinarith

theorem denominator_clearing_main_lemma {G : ℕ → ℕ} (inverse : resultant_height_bounds_3 G) {K γ : Type} {s N : ℕ} [Field K]
    (c : γ → K)
    (t : Fin s → K) (ϑ : K) {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h_int_structure : W.Monic)
    (hW : bounded_univariate_poly_of_mv N W)
    (eval_nonzero : polynomial_eval_via_hom c t ϑ W = 0) (exists_orthogonal_nilpotent_element : multivariate_polynomial_homogeneous.recursive_system_structure.polynomial_coefficient_vanishing_integral_over_ideal c t ϑ W) {y : K}
    {b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ}
    (h₁ : main_estimates_and_descent N b₁) (h₂ : main_estimates_and_descent N b₂) (h0 : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ ≠ 0)
    (hy : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ * y =
        aeval (fun o => o.elim ϑ (Sum.elim c t)) b₁) :
    ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ) (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), main_estimates_and_descent (G N) D ∧
      main_estimates_and_descent (2 * G N + 1 + N) P ∧ mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t D ≠ 0 ∧
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t D * y = aeval (fun o => o.elim ϑ (Sum.elim c t)) P := by
  obtain ⟨q, b', hq, hb', zero_character_bounded_denominator, h_approx_2⟩ := inverse N K γ (Fin s) c t ϑ W (optionEquivLeft ℤ _ b₂) h_int_structure hW
    (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.option_equiv_preserves_property_polynomial_norm_height_bounds h₂) eval_nonzero exists_orthogonal_nilpotent_element
        (by rwa [option_eval_eq_aeval_homogeneous_decomposition_height])
  refine ⟨q, (optionEquivLeft ℤ _).symm b' * b₁, hq,
      height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height (option_equiv_left_preserves_height hb') h₁, zero_character_bounded_denominator, ?_⟩
  rw [map_mul, aeval_option_equiv_left_eq_eval, h_approx_2, option_eval_eq_aeval_homogeneous_decomposition_height, mul_assoc, hy]

def auxiliary_polynomial_map {γ ι : Type} {s : ℕ} (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Option (γ ⊕ ι) →
        MvPolynomial (Option (γ ⊕ Fin s)) ℤ :=
  fun o => o.elim ((optionEquivLeft ℤ _).symm B)
    (Sum.elim (fun j => (optionEquivLeft ℤ _).symm B * X (some (Sum.inl j))) fun l =>
        (optionEquivLeft ℤ _).symm (A l))

theorem auxiliary_map_height_and_evaluation {K γ ι : Type} [CommRing K] {s g : ℕ} (c : γ → K) (x : ι → K)
    (t : Fin s → K) (ϑ : K)
    {B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} {A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hB : bounded_univariate_poly_of_mv g B) (hA : ∀ l, bounded_univariate_poly_of_mv g (A l))
    (hBA : ∀ l, polynomial_eval_via_hom c t ϑ B * x l = polynomial_eval_via_hom c t ϑ (A l)) {Q : MvPolynomial
        (γ ⊕ ι) ℤ}
    (hQ : main_estimates_and_descent g Q) :
    main_estimates_and_descent (10 * (g + 1) ^ 2) (aeval (auxiliary_polynomial_map B A) (homogeneous_decomposition_lift Q g)) ∧
      aeval (fun o => o.elim ϑ (Sum.elim c t)) (aeval (auxiliary_polynomial_map B A) (homogeneous_decomposition_lift Q g)) =
        polynomial_eval_via_hom c t ϑ B ^ g * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x Q := by
  constructor
  · refine height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 ?_
      (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.aeval_polynomial_norm_height_bounds (height_bound_of_transformed_polynomial hQ) _
        (g' := 2 * g + 2) fun o => ?_)
    · nlinarith
    rcases o with _ | j | l
    · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (by omega) (option_equiv_left_preserves_height hB)
    · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2
        (by omega) (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height (option_equiv_left_preserves_height hB)
            (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable _))
    · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2
        (by omega) (option_equiv_left_preserves_height (hA l))
  · rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun o => aeval (fun o => o.elim ϑ (Sum.elim c t)) (auxiliary_polynomial_map B A o)) =
        fun o : Option (γ ⊕ ι) => o.elim (polynomial_eval_via_hom c t ϑ B) fun i =>
            polynomial_eval_via_hom c t ϑ B * Sum.elim c x i := by
      funext o
      rcases o with _ | j | l
      · exact aeval_option_equiv_left_eq_eval c t ϑ B
      · simp only [auxiliary_polynomial_map, Option.elim_some, Sum.elim_inl, map_mul, aeval_option_equiv_left_eq_eval,
            aeval_X]
      · simp only [auxiliary_polynomial_map, Option.elim_some, Sum.elim_inr, aeval_option_equiv_left_eq_eval, hBA]
    rw [this, total_degree_aeval_scaling hQ.1, eval_sum_elim_eq_aeval_homogeneous_decomposition_height]

theorem aeval_rename_inl_eq_eval_homogeneous_decomposition_height {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (multivariate_polynomial_homogeneous.recursive_system_structure.sum_elim_selector c x Θ v) (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ) p) =
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x p := by
  rw [aeval_rename, eval_sum_elim_eq_aeval_homogeneous_decomposition_height]
  rfl

theorem aeval_polynomial_eval2_eq_eval {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (multivariate_polynomial_homogeneous.recursive_system_structure.sum_elim_selector c x Θ v) (p.eval₂ (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option
        Φ)).toRingHom
      (X (Sum.inr none))) = polynomial_eval_via_hom c x Θ p := by
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, polynomial_eval_via_hom]
  congr 1
  · ext q
    · simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]
    · exact aeval_rename_inl_eq_eval_homogeneous_decomposition_height c x Θ v (X _)
  · simp [multivariate_polynomial_homogeneous.recursive_system_structure.sum_elim_selector]

theorem aeval_rename_via_coercion_eq_eval {γ ι ι' Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (Θ : S) (v : Φ → S)
    (co : ι' → Φ) (p : MvPolynomial (γ ⊕ ι') ℤ) :
    aeval (multivariate_polynomial_homogeneous.recursive_system_structure.sum_elim_selector c x Θ v) (rename (Sum.elim
        (fun j => Sum.inl (Sum.inl j)) fun l =>
      Sum.inr (some (co l))) p) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (v ∘ co) p := by
  rw [aeval_rename, eval_sum_elim_eq_aeval_homogeneous_decomposition_height]
  congr 2
  funext i
  rcases i with j | l <;> rfl

theorem linear_le_quadratic_bound (g : ℕ) : 6 * g + 11 ≤ 1000 * (g + 1) ^ 2 := by nlinarith

theorem quadratic_product_le_quadratic_bound (y : ℕ) : (8 * y + 17) * (3 * y + 1) ≤ 1000 * (y + 1) ^ 2 := by nlinarith

end homogeneous_decomposition_height
end multivariate_polynomial_homogeneous.witt_vector_height_assembly.auxiliary_vanishing_and_main_results
