import Proofs.irreducible_factor_vanishing
import Proofs.mv_polynomial_l1_norm

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.graded_valuation_witt_vectors
  bounded_height_framework.V.integral_over_ideal
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)
open Fintype (card)

namespace homogeneous_decomposition_height

theorem evaluation_via_sum_elim_witt_vector_valuation_filtration_3 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_split_vars_hom c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem option_eval_eq_aeval_homogeneous_scaling_and_degree_bounds_3 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (R : MvPolynomial (Option (γ ⊕ ι)) ℤ) :
    poly_eval_via_split_hom c x Θ (optionEquivLeft ℤ _ R) = aeval (fun o => o.elim Θ (Sum.elim c x)) R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    simp only [poly_eval_via_split_hom, optionEquivLeft_C, Polynomial.eval₂_C, algHom_C, algebraMap_int_eq]
    simp [eval_split_vars_hom]
  | add p q hp hq => simp [poly_eval_via_split_hom, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [poly_eval_via_split_hom, map_mul, Polynomial.eval₂_mul] at *
    rw [hp]
    cases i with
    | none => simp [optionEquivLeft_X_none]
    | some j => simp [optionEquivLeft_X_some, evaluation_via_sum_elim_witt_vector_valuation_filtration_3]

theorem homogeneous_aeval_scaling_homogeneous_decomposition_height {σ S : Type} [CommRing S] {P : MvPolynomial σ ℤ} {k : ℕ}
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
  rw [this, homogeneous_aeval_scaling_homogeneous_decomposition_height (homogeneousComponent_isHomogeneous k Q), ← mul_assoc]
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

theorem transformed_poly_degree_bound {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : main_estimates_and_descent g Q) :
    main_estimates_and_descent (3 * g + 1) (homogeneous_decomposition_lift Q g) := by
  have h := sum_polynomial_norm_height_bounds (Finset.range (g + 1))
    (fun k => (X none ^ (g - k) * rename some (homogeneousComponent k Q) :
        MvPolynomial (Option σ) ℤ))
    (g := g + g) fun k _ => height_le_mono (by omega)
      (valuation_mul_mem (height_bound_pow (height_variable_polynomial_height_bounds_3 none) (g - k))
          (height_rename_preserves (homogeneous_component_preserves_height hQ k) some))
  rw [Finset.card_range] at h
  exact height_le_mono (by omega) h

theorem algebraic_independent_specialization_homogeneous_scaling_and_degree_bounds {F K S γ ι : Type} [Field F] [Field K] [Algebra F K]
    [CommRing S]
    (c : γ → F) (t : ι → K) (ht : AlgebraicIndependent F t) (c' : γ → S) (T : ι → S)
    (hc : ideal_vanishes_at_point_diophantine_approximation_framework_2_3 (kernel_eval_map c) c') {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : eval_split_vars_hom (algebraMap F K ∘ c) t f = 0) : eval_split_vars_hom c' T f = 0 := by
  let ψ : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι (MvPolynomial γ ℤ) :=
    eval₂Hom (C.comp (Int.castRingHom _)) (Sum.elim (fun j => C (X j)) X)
  have key : ∀ (R : Type) [CommRing R] (a : γ → R) (z : ι → R) (p : MvPolynomial (γ ⊕ ι) ℤ),
      eval_split_vars_hom a z p = eval₂ (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z (ψ p) := by
    intro R _ a z p
    have : (eval_split_vars_hom a z : MvPolynomial (γ ⊕ ι) ℤ →+* R) =
        (eval₂Hom (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z).comp ψ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [eval_split_vars_hom, ψ]
      · cases i <;> simp [eval_split_vars_hom, ψ]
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

theorem option_equiv_symm_aeval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (fun o => o.elim Θ (Sum.elim c x)) ((optionEquivLeft ℤ _).symm p) = poly_eval_via_split_hom c x Θ p := by
  rw [← option_eval_eq_aeval_homogeneous_scaling_and_degree_bounds_3, AlgEquiv.apply_symm_apply]

theorem rename_some_eval_eq_custom {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) : aeval (fun o => o.elim Θ (Sum.elim c x)) (rename some p) =
        eval_split_vars_hom c x p := by
  rw [aeval_rename, evaluation_via_sum_elim_witt_vector_valuation_filtration_3]
  rfl

theorem option_symm_degree_bound {σ : Type} {N : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : bounded_univariate_poly_of_mv N p) :
    main_estimates_and_descent (2 * N + 1) ((optionEquivLeft ℤ σ).symm p) :=
  gheight_option_bound (by rwa [AlgEquiv.apply_symm_apply])

theorem derivative_degree_bound_homogeneous_scaling_and_degree_bounds_3 {σ : Type} {g : ℕ} {W : Polynomial (MvPolynomial σ ℤ)}
    (hW : bounded_univariate_poly_of_mv g W) :
    bounded_univariate_poly_of_mv (2 * g) (Polynomial.derivative W) := by
  refine ⟨(Polynomial.natDegree_derivative_le W).trans (by have := hW.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact of_zero_x _
  have hk : k + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  rw [hC, two_mul]
  exact valuation_mul_mem (hW.2 (k + 1)) (height_C_polynomial_l1_norm_height
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))

theorem monic_poly_derivative_nonzero_homogeneous_scaling_and_degree_bounds {K γ ι : Type} [Field K] [CharZero K] (c : γ → K)
    (x : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h_int_structure : W.Monic) (hW : poly_eval_via_split_hom c x ϑ W = 0)
    (exists_orthogonal_nilpotent_element : separable_polynomial_condition c x ϑ W) : poly_eval_via_split_hom c x ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : W.natDegree ≠ 0 := fun h0 => by
    rw [h_int_structure.natDegree_eq_zero] at h0
    rw [h0] at hW
    simp [poly_eval_via_split_hom] at hW
  have := exists_orthogonal_nilpotent_element _ (Polynomial.degree_derivative_lt h_int_structure.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn),
      h_int_structure.coeff_natDegree] at this
  simp [eval_split_vars_hom] at this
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

theorem inverse_growth_denominator_clearing {G : ℕ → ℕ} (inverse : resultant_height_bounds_3 G) {K γ : Type} {s N : ℕ} [Field K]
    (c : γ → K)
    (t : Fin s → K) (ϑ : K) {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h_int_structure : W.Monic)
    (hW : bounded_univariate_poly_of_mv N W)
    (eval_nonzero : poly_eval_via_split_hom c t ϑ W = 0) (exists_orthogonal_nilpotent_element : separable_polynomial_condition c t ϑ W) {y : K}
    {b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ}
    (h₁ : main_estimates_and_descent N b₁) (h₂ : main_estimates_and_descent N b₂) (h0 : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ ≠ 0)
    (hy : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ * y =
        aeval (fun o => o.elim ϑ (Sum.elim c t)) b₁) :
    ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ) (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), main_estimates_and_descent (G N) D ∧
      main_estimates_and_descent (2 * G N + 1 + N) P ∧ eval_split_vars_hom c t D ≠ 0 ∧
      eval_split_vars_hom c t D * y = aeval (fun o => o.elim ϑ (Sum.elim c t)) P := by
  obtain ⟨q, b', hq, hb', zero_character_bounded_denominator, h_approx_2⟩ := inverse N K γ (Fin s) c t ϑ W (optionEquivLeft ℤ _ b₂) h_int_structure hW
    (height_option_equiv h₂) eval_nonzero exists_orthogonal_nilpotent_element (by rwa [option_eval_eq_aeval_homogeneous_scaling_and_degree_bounds_3])
  refine ⟨q, (optionEquivLeft ℤ _).symm b' * b₁, hq,
      valuation_mul_mem (option_symm_degree_bound hb') h₁, zero_character_bounded_denominator, ?_⟩
  rw [map_mul, option_equiv_symm_aeval, h_approx_2, option_eval_eq_aeval_homogeneous_scaling_and_degree_bounds_3, mul_assoc, hy]

def scaled_exponent_bound {γ ι : Type} {s : ℕ} (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Option (γ ⊕ ι) →
        MvPolynomial (Option (γ ⊕ Fin s)) ℤ :=
  fun o => o.elim ((optionEquivLeft ℤ _).symm B)
    (Sum.elim (fun j => (optionEquivLeft ℤ _).symm B * X (some (Sum.inl j))) fun l =>
        (optionEquivLeft ℤ _).symm (A l))

theorem composed_poly_degree_and_eval {K γ ι : Type} [CommRing K] {s g : ℕ} (c : γ → K) (x : ι → K)
    (t : Fin s → K) (ϑ : K)
    {B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} {A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hB : bounded_univariate_poly_of_mv g B) (hA : ∀ l, bounded_univariate_poly_of_mv g (A l))
    (hBA : ∀ l, poly_eval_via_split_hom c t ϑ B * x l = poly_eval_via_split_hom c t ϑ (A l)) {Q : MvPolynomial (γ ⊕ ι) ℤ}
    (hQ : main_estimates_and_descent g Q) :
    main_estimates_and_descent (10 * (g + 1) ^ 2) (aeval (scaled_exponent_bound B A) (homogeneous_decomposition_lift Q g)) ∧
      aeval (fun o => o.elim ϑ (Sum.elim c t)) (aeval (scaled_exponent_bound B A) (homogeneous_decomposition_lift Q g)) =
        poly_eval_via_split_hom c t ϑ B ^ g * eval_split_vars_hom c x Q := by
  constructor
  · refine height_le_mono ?_ (height_aeval (transformed_poly_degree_bound hQ) _
        (g' := 2 * g + 2) fun o => ?_)
    · nlinarith
    rcases o with _ | j | l
    · exact height_le_mono (by omega) (option_symm_degree_bound hB)
    · exact height_le_mono (by omega) (valuation_mul_mem (option_symm_degree_bound hB) (height_variable_polynomial_height_bounds_3 _))
    · exact height_le_mono (by omega) (option_symm_degree_bound (hA l))
  · rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun o => aeval (fun o => o.elim ϑ (Sum.elim c t)) (scaled_exponent_bound B A o)) =
        fun o : Option (γ ⊕ ι) => o.elim (poly_eval_via_split_hom c t ϑ B) fun i =>
            poly_eval_via_split_hom c t ϑ B * Sum.elim c x i := by
      funext o
      rcases o with _ | j | l
      · exact option_equiv_symm_aeval c t ϑ B
      · simp only [scaled_exponent_bound, Option.elim_some, Sum.elim_inl, map_mul, option_equiv_symm_aeval,
            aeval_X]
      · simp only [scaled_exponent_bound, Option.elim_some, Sum.elim_inr, option_equiv_symm_aeval, hBA]
    rw [this, total_degree_aeval_scaling hQ.1, evaluation_via_sum_elim_witt_vector_valuation_filtration_3]

theorem extended_rename_eval_eq_custom {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (sum_elim_selector c x Θ v) (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ) p) = eval_split_vars_hom c x p := by
  rw [aeval_rename, evaluation_via_sum_elim_witt_vector_valuation_filtration_3]
  rfl

theorem poly_eval_rename_eq_custom {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (sum_elim_selector c x Θ v) (p.eval₂ (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ)).toRingHom
        (X (Sum.inr none))) =
      poly_eval_via_split_hom c x Θ p := by
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, poly_eval_via_split_hom]
  congr 1
  · ext q
    · simp [eval_split_vars_hom]
    · exact extended_rename_eval_eq_custom c x Θ v (X _)
  · simp [sum_elim_selector]

theorem reindex_eval_eq_custom {γ ι ι' Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (Θ : S) (v : Φ → S)
    (co : ι' → Φ) (p : MvPolynomial (γ ⊕ ι') ℤ) :
    aeval (sum_elim_selector c x Θ v) (rename (Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l =>
        Sum.inr (some (co l))) p) =
      eval_split_vars_hom c (v ∘ co) p := by
  rw [aeval_rename, evaluation_via_sum_elim_witt_vector_valuation_filtration_3]
  congr 2
  funext i
  rcases i with j | l <;> rfl

theorem linear_le_quadratic_bound (g : ℕ) : 6 * g + 11 ≤ 1000 * (g + 1) ^ 2 := by nlinarith

theorem quadratic_product_le_quadratic_bound (y : ℕ) : (8 * y + 17) * (3 * y + 1) ≤ 1000 * (y + 1) ^ 2 := by nlinarith

end homogeneous_decomposition_height
open homogeneous_decomposition_height in
theorem parametrization_property_from_growth_auxiliary_vanishing_and_main_results_2 : parametrization_property_from_growth_auxiliary_vanishing_and_main_results_3 := by
  intro _ cover a G hG inverse g s F K γ ι Ψ _ _ _ _ _ _ _ c e x θ W B A num den hs hcard _ hW hB hA
      h_int_structure hind hx0
    hnd eval_nonzero exists_orthogonal_nilpotent_element h_orthogonal hBA
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set c' : γ → K := algebraMap F K ∘ c with hc'
  set t : Fin s → K := x ∘ e with ht
  set ϑ : K := eval_split_vars_hom c' x θ with h_threshold_pos
  let ev : MvPolynomial (Option (γ ⊕ Fin s)) ℤ →ₐ[ℤ] K := aeval fun o => o.elim ϑ (Sum.elim c' t)
  have hsg : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨k, transition_matrix_existence, abs_k_bound, transfer_prop_a⟩ : ∃ k : ℤ, (k : K) ≠ 0 ∧ ϑ + k ≠ 0 ∧ k.natAbs ≤ 2 := by
    by_cases h : ϑ + 1 = 0
    · refine ⟨2, by norm_num, fun h2 => one_ne_zero (α := K) ?_, by norm_num⟩
      push_cast at h2
      linear_combination h2 - h
    · exact ⟨1, by norm_num, by simpa using h, by norm_num⟩
  have hW' := monic_poly_derivative_nonzero_homogeneous_scaling_and_degree_bounds c' t ϑ h_int_structure eval_nonzero exists_orthogonal_nilpotent_element
  let N₁ := 10 * (g + 1) ^ 2
  let fraction_ring_embedding : K → Prop := fun y => ∃ b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ, main_estimates_and_descent N₁ b₁ ∧
      main_estimates_and_descent N₁ b₂ ∧
    ev b₂ ≠ 0 ∧ ev b₂ * y = ev b₁
  have house_one_le_one_house_function_and_theta_polynomials : ∀ N, main_estimates_and_descent N (1 : MvPolynomial (Option (γ ⊕ Fin s)) ℤ) := fun N => by
    simpa using height_C_polynomial_l1_norm_height (σ := Option (γ ⊕ Fin s)) (g := N) (m := 1)
        (by simpa using Nat.one_le_two_pow)
  have hconst : ∀ p, main_estimates_and_descent N₁ p → fraction_ring_embedding (ev p) := fun p hp => ⟨p, 1, hp, house_one_le_one_house_function_and_theta_polynomials N₁, by simp, by simp⟩
  have hβ : ev ((optionEquivLeft ℤ _).symm B ^ g) = poly_eval_via_split_hom c' t ϑ B ^ g := by
    rw [map_pow]
    exact congrArg (· ^ g) (option_equiv_symm_aeval c' t ϑ B)
  have h_bounded_height_4 : main_estimates_and_descent N₁ ((optionEquivLeft ℤ _).symm B ^ g) :=
    height_le_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (height_bound_pow (option_symm_degree_bound hB) g)
  have coefficients_realizable_as_mvpolynomials : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, main_estimates_and_descent g Q → ∃ b, main_estimates_and_descent N₁ b ∧
      ev b = ev ((optionEquivLeft ℤ _).symm B ^ g) * eval_split_vars_hom c' x Q := fun Q hQ => by
    obtain ⟨h1, h2⟩ := composed_poly_degree_and_eval c' x t ϑ hB hA hBA hQ
    exact ⟨_, h1, h2.trans (by rw [hβ])⟩
  have beta_ne_zero : ev ((optionEquivLeft ℤ _).symm B ^ g) ≠ 0 := by rw [hβ]; exact pow_ne_zero _ h_orthogonal
  have fraction_ring_emb : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, main_estimates_and_descent g Q → fraction_ring_embedding (eval_split_vars_hom c' x Q) := fun Q hQ => by
    obtain ⟨b, hb, hbe⟩ := coefficients_realizable_as_mvpolynomials Q hQ
    exact ⟨b, _, hb, h_bounded_height_4, beta_ne_zero, hbe.symm⟩
  have hinv : ∀ y, fraction_ring_embedding y → y ≠ 0 → fraction_ring_embedding y⁻¹ := fun y ⟨b₁, b₂, h₁, h₂, h0, hy⟩ hy0 =>
    ⟨b₂, b₁, h₂, h₁, by rw [← hy]; exact mul_ne_zero h0 hy0, by
        rw [← hy, mul_assoc, mul_inv_cancel₀ hy0, mul_one]⟩
  let saturation_connectedness_transfer : MvPolynomial (γ ⊕ ι) ℤ := ∏ i, X (Sum.inr (e i))
  have h_matrix_eq_3 : eval_split_vars_hom c' x saturation_connectedness_transfer = ∏ i, t i := by simp [saturation_connectedness_transfer, eval_split_vars_hom]; rfl
  let F₁ : Finset K := (Finset.univ.image x ∪ Finset.univ.image
      (fun f => eval_split_vars_hom c' x (num f) / eval_split_vars_hom c' x (den f)) ∪
    Finset.univ.image fun f => eval_split_vars_hom c' x (den f)) ∪
        {∏ i, t i, ϑ + k, (k : K), poly_eval_via_split_hom c' t ϑ (Polynomial.derivative W)}
  have hF₁ : ∀ y ∈ F₁, y ≠ 0 ∧ fraction_ring_embedding y := by
    intro y hy
    simp only [F₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hy
    rcases hy with ((⟨l, rfl⟩ | ⟨f, rfl⟩) | ⟨f, rfl⟩) | rfl | rfl | rfl | rfl
    · refine ⟨hx0 l, (optionEquivLeft ℤ _).symm (A l), (optionEquivLeft ℤ _).symm B,
        height_le_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (option_symm_degree_bound (hA l)),
        height_le_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (option_symm_degree_bound hB), ?_, ?_⟩
      · exact (option_equiv_symm_aeval c' t ϑ B).trans_ne h_orthogonal
      · exact (congrArg (· * x l) (option_equiv_symm_aeval c' t ϑ B)).trans
          ((hBA l).trans (option_equiv_symm_aeval c' t ϑ (A l)).symm)
    · obtain ⟨hn, hd, quadratic_form_real_part_nonnegativity, moller_character_formula⟩ := hnd f
      obtain ⟨b₁, hb₁, he₁⟩ := coefficients_realizable_as_mvpolynomials _ hn
      obtain ⟨b₂, hb₂, he₂⟩ := coefficients_realizable_as_mvpolynomials _ hd
      refine ⟨div_ne_zero quadratic_form_real_part_nonnegativity moller_character_formula, b₁, b₂, hb₁, hb₂, by rw [he₂]; exact mul_ne_zero beta_ne_zero moller_character_formula, ?_⟩
      rw [he₁, he₂]
      field_simp
    · exact ⟨(hnd f).2.2.2, fraction_ring_emb _ (hnd f).2.1⟩
    · refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => hx0 _, ?_⟩
      rw [← h_matrix_eq_3]
      exact fraction_ring_emb saturation_connectedness_transfer (height_le_mono (by simp; omega)
          (prod_polynomial_norm_height_bounds Finset.univ _ fun i _ => height_variable_polynomial_height_bounds_3 _))
    · refine ⟨abs_k_bound, ?_⟩
      have := hconst (X none + C k) (height_le_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (grade_additivity_sum (height_variable_polynomial_height_bounds_3 none) (height_C_polynomial_l1_norm_height (by simpa using transfer_prop_a))))
      simpa [ev] using this
    · refine ⟨transition_matrix_existence, ?_⟩
      have := hconst (C k) (height_le_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (height_C_polynomial_l1_norm_height (g := 1) (by simpa using transfer_prop_a)))
      simpa [ev] using this
    · refine ⟨hW', ?_⟩
      have := hconst _ (height_le_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (option_symm_degree_bound (derivative_degree_bound_homogeneous_scaling_and_degree_bounds_3 hW)))
      rwa [option_equiv_symm_aeval] at this
  let F₀ : Finset K := F₁ ∪ F₁.image (·⁻¹)
  have hF₀ : ∀ y ∈ F₀, y ≠ 0 ∧ y⁻¹ ∈ F₀ ∧ fraction_ring_embedding y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact ⟨(hF₁ y h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), (hF₁ y h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact ⟨inv_ne_zero (hF₁ z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz,
        hinv z (hF₁ z hz).2 (hF₁ z hz).1⟩
  have mem_union_left_2 : ∀ y ∈ F₁, y ∈ F₀ := fun y hy => Finset.mem_union_left _ hy
  have h_card_bound_15 : F₀.card ≤ 4 * g + 8 := by
    have h₁ : F₁.card ≤ card ι + card Ψ + card Ψ + 4 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_four))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_)) ?_) <;> exact Finset.card_image_le.trans (by simp)
    have h₀ : F₀.card ≤ F₁.card + F₁.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    omega
  let N₂ := 2 * G N₁ + 1 + N₁
  have h_size_component : bounded_univariate_poly_of_mv N₁ W := ⟨hW.1.trans (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith),
    fun j => height_le_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (hW.2 j)⟩
  have hrep : ∀ y : {y // y ∈ F₀}, ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ)
      (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ),
      main_estimates_and_descent N₂ D ∧ main_estimates_and_descent N₂ P ∧ eval_split_vars_hom c' t D ≠ 0 ∧ eval_split_vars_hom c' t D * y.1 = ev P := by
    intro y
    obtain ⟨b₁, b₂, h₁, h₂, h0, hy⟩ := (hF₀ y.1 y.2).2.2
    obtain ⟨D, P, hD, hP, hD0, h_divisor⟩ := inverse_growth_denominator_clearing inverse c' t ϑ h_int_structure h_size_component eval_nonzero exists_orthogonal_nilpotent_element h₁
        h₂ h0 hy
    exact ⟨D, P, height_le_mono (by omega) hD, hP, hD0, h_divisor⟩
  choose D P hD hP hD0 h_divisor using hrep
  let dl : MvPolynomial (γ ⊕ Fin s) ℤ := ∏ f, D f
  have h_is_unit : eval_split_vars_hom c' t dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hD0 f
  let F : Finset K := F₀ ∪ {eval_split_vars_hom c' t dl, (eval_split_vars_hom c' t dl)⁻¹}
  have h_finset_cover : ∀ y ∈ F, y ∈ F₀ ∨ y = eval_split_vars_hom c' t dl ∨ y = (eval_split_vars_hom c' t dl)⁻¹ := fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => by simpa using h
  have f_contains_f0 : ∀ y ∈ F₀, y ∈ F := fun y hy => Finset.mem_union_left _ hy
  have hF0 : ∀ y ∈ F, y ≠ 0 := fun y hy => by
    rcases h_finset_cover y hy with h | rfl | rfl
    · exact (hF₀ y h).1
    · exact h_is_unit
    · exact inv_ne_zero h_is_unit
  have h_cont_inv : ∀ y ∈ F, y⁻¹ ∈ F := fun y hy => by
    rcases h_finset_cover y hy with h | rfl | rfl
    · exact f_contains_f0 _ (hF₀ y h).2.1
    · simp [F]
    · simp [F]
  have hcard : F.card ≤ 4 * g + 10 :=
    (Finset.card_union_le _ _).trans (by
        have := Finset.card_le_two (a := eval_split_vars_hom c' t dl) (b := (eval_split_vars_hom c' t dl)⁻¹); omega)
  let N₃ := (2 * F₀.card + 1) * N₂
  have slope_eq_lambda : ∀ f : {y // y ∈ F}, ∃ p, main_estimates_and_descent N₃ p ∧ eval_split_vars_hom c' t dl * f.1 = ev p := by
    intro f
    rcases h_finset_cover f.1 f.2 with h | h | h
    · refine ⟨P ⟨f.1, h⟩ * rename some (∏ f' ∈ Finset.univ.erase ⟨f.1, h⟩, D f'), height_le_mono ?_
        (valuation_mul_mem (hP _) (height_rename_preserves (prod_polynomial_norm_height_bounds _ _ fun f' _ => hD f') some)), ?_⟩
      · have : (Finset.univ.erase (⟨f.1, h⟩ : {y // y ∈ F₀})).card ≤ F₀.card :=
          (Finset.card_erase_le).trans (by simp)
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [map_mul, ← h_divisor, rename_some_eval_eq_custom, map_prod, map_prod,
            ← Finset.mul_prod_erase Finset.univ _
          (Finset.mem_univ (⟨f.1, h⟩ : {y // y ∈ F₀}))]
        ring
    · refine ⟨rename some (dl * dl), height_le_mono ?_ (height_rename_preserves (valuation_mul_mem
        (prod_polynomial_norm_height_bounds Finset.univ _ fun f' _ => hD f')
            (prod_polynomial_norm_height_bounds Finset.univ _ fun f' _ => hD f')) some), ?_⟩
      · simp only [Finset.card_univ, Fintype.card_coe]
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [rename_some_eval_eq_custom, h, map_mul]
    · refine ⟨1, house_one_le_one_house_function_and_theta_polynomials N₃, ?_⟩
      rw [h, mul_inv_cancel₀ h_is_unit, map_one]
  choose h_choose_3 term_yicfut slope_eq_lambda using slope_eq_lambda
  have isderm_implies_vanishing : ∀ y ∈ F₁, y ∈ F := fun y hy => f_contains_f0 _ (mem_union_left_2 _ hy)
  have h_inv_in_f : ∀ {y}, y ∈ F₁ → y⁻¹ ∈ F := fun hy => h_cont_inv _ (isderm_implies_vanishing _ hy)
  let Φ := {y // y ∈ F}
  let co : ι → Φ := fun l => ⟨x l, isderm_implies_vanishing _ (by simp [F₁])⟩
  let sym : Ψ → Φ := fun f => ⟨eval_split_vars_hom c' x (num f) / eval_split_vars_hom c' x (den f), isderm_implies_vanishing _ (by simp [F₁])⟩
  let has_deriv_at_inverse : Ψ → Φ := fun f => ⟨(eval_split_vars_hom c' x (den f))⁻¹, h_inv_in_f (by simp [F₁])⟩
  let pt : Φ := ⟨∏ i, t i, isderm_implies_vanishing _ (by simp [F₁])⟩
  let property_B_monotone_in_R : Φ := ⟨ϑ + k, isderm_implies_vanishing _ (by simp [F₁])⟩
  let sa' : Φ := ⟨k, isderm_implies_vanishing _ (by simp [F₁])⟩
  let eval_sum_poly : Φ := ⟨(eval_split_vars_hom c' t dl)⁻¹, by simp [F]⟩
  let pointwise_eq_of_set_family : Φ := ⟨(poly_eval_via_split_hom c' t ϑ (Polynomial.derivative W))⁻¹, h_inv_in_f (by simp [F₁])⟩
  let 𝓜 : auxiliary_structure_system_frame γ s Φ Unit :=
    { dl := dl
      W := W
      el := fun f => optionEquivLeft ℤ _ (h_choose_3 f)
      mp := fun _ => 1
      inv := fun f => ⟨f.1⁻¹, h_cont_inv f.1 f.2⟩
      fr := fun _ i => co (e i)
      root := ()
      par := id
      rk := fun _ => 0
      pos := fun _ => ⟨0, hs⟩
      P := fun _ => 0
      u := fun _ => pt
      u' := fun _ => pt
      lattice_elem_from_scalars := fun _ => pt
      monic := ⟨h_int_structure, fun _ => Polynomial.monic_one⟩
      relfinrank_le_poly_degree := fun _ => Nat.zero_le _
      adjoin_single_finite_dim_le_degree := rfl
      step := fun β h => absurd (Subsingleton.elim β ()) h }
  have hgen : ∀ f, eval_split_vars_hom c' t 𝓜.dl * f.1 = poly_eval_via_split_hom c' t ϑ (𝓜.el f) := fun f =>
    (slope_eq_lambda f).trans (option_eval_eq_aeval_homogeneous_scaling_and_degree_bounds_3 c' t ϑ (h_choose_3 f)).symm
  have spec : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      ideal_vanishes_at_point_diophantine_approximation_framework_2_3 (kernel_eval_map c) c'' → IsUnit (eval_split_vars_hom c'' T 𝓜.dl) → poly_eval_via_split_hom c'' T Θ 𝓜.W = 0 →
      (∀ f, eval_split_vars_hom c'' T 𝓜.dl * v' f = poly_eval_via_split_hom c'' T Θ (𝓜.el f)) →
      ∀ H : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ, aeval (sum_elim_selector c' t ϑ Subtype.val) H = 0 →
        aeval (sum_elim_selector c'' T Θ v') H = 0 := by
    intro S _ c'' T Θ v' hc hu hΘ boolean_component_weight H hH
    exact cover K S γ (Fin s) Φ 𝓜.dl W 𝓜.el c' t ϑ Subtype.val c'' T Θ v' h_int_structure exists_orthogonal_nilpotent_element eval_nonzero hgen
      (fun f hf => algebraic_independent_specialization_homogeneous_scaling_and_degree_bounds c t hind c'' T hc hf) hu hΘ boolean_component_weight H
          (RingHom.mem_ker.2 hH)
  let ρ : γ ⊕ ι → (γ ⊕ Fin s) ⊕ Option Φ :=
      Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (some (co l))
  let boolean_formula : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ :=
    (Polynomial.derivative W).eval₂ (rename
        (Sum.inl : γ ⊕ Fin s → (γ ⊕ Fin s) ⊕ Option Φ)).toRingHom
      (X (Sum.inr none))
  have hypothesis_name : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      ideal_vanishes_at_point_diophantine_approximation_framework_2_3 (kernel_eval_map c) c'' → IsUnit (eval_split_vars_hom c'' T 𝓜.dl) → poly_eval_via_split_hom c'' T Θ 𝓜.W = 0 →
      (∀ f, eval_split_vars_hom c'' T 𝓜.dl * v' f = poly_eval_via_split_hom c'' T Θ (𝓜.el f)) → ∀ i, v' (co (e i)) = T i := by
    intro S _ c'' T Θ v' hc hu hΘ boolean_component_weight i
    have h := spec S c'' T Θ v' hc hu hΘ boolean_component_weight
        (X (Sum.inr (some (co (e i)))) - X (Sum.inl (Sum.inr i)))
      (by simp [sum_elim_selector, co, t])
    simpa [sum_elim_selector, sub_eq_zero] using h
  have hdiff : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      ideal_vanishes_at_point_diophantine_approximation_framework_2_3 (kernel_eval_map c) c'' → IsUnit (eval_split_vars_hom c'' T 𝓜.dl) → poly_eval_via_split_hom c'' T Θ 𝓜.W = 0 →
      (∀ f, eval_split_vars_hom c'' T 𝓜.dl * v' f = poly_eval_via_split_hom c'' T Θ (𝓜.el f)) →
      v' pointwise_eq_of_set_family * poly_eval_via_split_hom c'' T Θ (Polynomial.derivative W) = 1 := by
    intro S _ c'' T Θ v' hc hu hΘ boolean_component_weight
    have h := spec S c'' T Θ v' hc hu hΘ boolean_component_weight (X (Sum.inr (some pointwise_eq_of_set_family)) * boolean_formula - 1) (by
      rw [map_sub, map_mul, map_one, poly_eval_rename_eq_custom, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hW'))
    rwa [map_sub, map_mul, map_one, poly_eval_rename_eq_custom, aeval_X, sub_eq_zero] at h
  have relative_form_holds : root_inversion_property 𝓜 (kernel_eval_map c) := by
    intro S _ c'' T Θ v' hc hu hΘ boolean_component_weight
    refine ⟨IsUnit.of_mul_eq_one_right _ (hdiff S c'' T Θ v' hc hu hΘ boolean_component_weight), fun f => ?_,
      hypothesis_name S c'' T Θ v' hc hu hΘ boolean_component_weight, ?_, fun β hβ => absurd (Subsingleton.elim β ()) hβ⟩
    · have h := spec S c'' T Θ v' hc hu hΘ boolean_component_weight
          (X (Sum.inr (some f)) * X (Sum.inr (some (𝓜.inv f))) - 1)
        (by simp [sum_elim_selector, 𝓜, mul_inv_cancel₀ (hF0 f.1 f.2)])
      simpa [sum_elim_selector, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ boolean_component_weight (X (Sum.inr (some pt)) - ∏ i, X (Sum.inl (Sum.inr i)))
        (by simp [sum_elim_selector, pt])
      simpa [sum_elim_selector, sub_eq_zero] using h
  have complete : theta_difference_representation 𝓜 (kernel_eval_map c) := by
    refine ⟨property_B_monotone_in_R, sa', eval_sum_poly, pointwise_eq_of_set_family, fun S _ c'' T Θ v' hc hu hΘ boolean_component_weight =>
        ⟨?_, ?_, hdiff S c'' T Θ v' hc hu hΘ boolean_component_weight⟩⟩
    · have h := spec S c'' T Θ v' hc hu hΘ boolean_component_weight
          (X (Sum.inr (some property_B_monotone_in_R)) - X (Sum.inr (some sa')) - X (Sum.inr none))
        (by simp [sum_elim_selector, property_B_monotone_in_R, sa'])
      simpa [sum_elim_selector, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ boolean_component_weight (X (Sum.inr (some eval_sum_poly)) * rename Sum.inl dl - 1) (by
        rw [map_sub, map_mul, map_one, extended_rename_eval_eq_custom, aeval_X]
        exact sub_eq_zero.2 (inv_mul_cancel₀ h_is_unit))
      rwa [map_sub, map_mul, map_one, extended_rename_eval_eq_custom, aeval_X, sub_eq_zero] at h
  have analyticity_hyp := parameter_lower_bound hG
  have hmono : ∀ b, b ≤ G b := fun b => by have := analyticity_hyp b; nlinarith
  have hN₁ : N₁ ≤ G g := le_trans (Nat.mul_le_mul_right _ (by norm_num)) (analyticity_hyp g)
  have h2 : G N₁ ≤ G (G g) := hG.1 hN₁
  have h12 : G g ≤ G (G g) := hmono _
  have h23 : G (G g) ≤ G (G (G g)) := hmono _
  have im_lower_bound_relaxation : G (G (G g)) ≤ G^[4] g := hmono _
  have hgy : g ≤ G (G g) := (hmono g).trans h12
  have h_linear_map_2 : 6 * g + 11 ≤ G^[4] g :=
    le_trans (linear_le_quadratic_bound g) ((analyticity_hyp g).trans (h12.trans (h23.trans im_lower_bound_relaxation)))
  have hN₂ : N₂ ≤ 3 * G (G g) + 1 := by show 2 * G N₁ + 1 + N₁ ≤ _; omega
  have hN₃ : N₃ ≤ G^[4] g := by
    have e1 : N₃ ≤ (8 * G (G g) + 17) * (3 * G (G g) + 1) := Nat.mul_le_mul (by omega) hN₂
    have e2 : (8 * G (G g) + 17) * (3 * G (G g) + 1) ≤ 1000 * (G (G g) + 1) ^ 2 := quadratic_product_le_quadratic_bound _
    exact e1.trans (e2.trans ((analyticity_hyp _).trans im_lower_bound_relaxation))
  have bounded : bounded_model_condition (G^[4] g) 𝓜 := by
    refine ⟨?_, height_le_mono ((?_ : _ ≤ N₃).trans hN₃) (prod_polynomial_norm_height_bounds Finset.univ _ fun f _ => hD f),
      ⟨hW.1.trans (by omega), fun j => height_le_mono (by omega) (hW.2 j)⟩,
      fun f => height_option_equiv (height_le_mono hN₃ (term_yicfut f)), fun _ => of_zero_x _⟩
    · have hΦ : Fintype.card Φ = F.card := Fintype.card_coe F
      show s + card γ + Fintype.card Φ + card Unit ≤ _
      rw [hΦ, Fintype.card_unit]
      omega
    · simp only [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨Φ, inferInstance, 𝓜, Subtype.val, co, sym, ⟨relative_form_holds, complete, bounded⟩, rfl,
    ⟨isUnit_iff_ne_zero.2 h_is_unit, eval_nonzero, hgen⟩, rfl, ?_⟩
  intro S _ c'' T Θ v' hc ⟨hu, hΘ, boolean_component_weight⟩
  refine ⟨funext (hypothesis_name S c'' T Θ v' hc hu hΘ boolean_component_weight), fun f => ⟨?_, ?_⟩, fun h hh => ?_⟩
  · have h := spec S c'' T Θ v' hc hu hΘ boolean_component_weight (X (Sum.inr (some (has_deriv_at_inverse f))) * rename ρ (den f) - 1) (by
      rw [map_sub, map_mul, map_one, reindex_eval_eq_custom, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ (hnd f).2.2.2))
    rw [map_sub, map_mul, map_one, reindex_eval_eq_custom, aeval_X, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  · have h := spec S c'' T Θ v' hc hu hΘ boolean_component_weight
        (X (Sum.inr (some (sym f))) * rename ρ (den f) - rename ρ (num f)) (by
      rw [map_sub, map_mul, reindex_eval_eq_custom, reindex_eval_eq_custom, aeval_X]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ (hnd f).2.2.2))
    rwa [map_sub, map_mul, reindex_eval_eq_custom, reindex_eval_eq_custom, aeval_X,
        sub_eq_zero] at h
  · have h' := spec S c'' T Θ v' hc hu hΘ boolean_component_weight (rename ρ h)
        (by rw [reindex_eval_eq_custom]; exact hh)
    rwa [reindex_eval_eq_custom] at h'

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.auxiliary_vanishing_and_main_results
