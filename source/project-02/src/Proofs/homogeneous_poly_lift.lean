module
public import Proofs.bounded_height_transfer
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.pullback_context
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.graded_valuation_witt_vectors bounded_height_framework.V.integral_over_ideal
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)
open Fintype (card)

namespace homogeneous_decomposition_height

theorem eval_sum_elim_eq_aeval_homogeneous_scaling_and_degree_bounds_2 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (p : MvPolynomial (γ ⊕ ι) ℤ) :
    ring_hom_from_pq c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem option_eval_eq_aeval_homogeneous_scaling_and_degree_bounds_2 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (R : MvPolynomial (Option (γ ⊕ ι)) ℤ) :
    poly_eval_via_split_hom c x Θ (optionEquivLeft ℤ _ R) = aeval (fun o => o.elim Θ (Sum.elim c x)) R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    simp only [poly_eval_via_split_hom, optionEquivLeft_C, Polynomial.eval₂_C, algHom_C, algebraMap_int_eq]
    simp [ring_hom_from_pq]
  | add p q hp hq => simp [poly_eval_via_split_hom, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [poly_eval_via_split_hom, map_mul, Polynomial.eval₂_mul] at *
    rw [hp]
    cases i with
    | none => simp [optionEquivLeft_X_none]
    | some j => simp [optionEquivLeft_X_some, eval_sum_elim_eq_aeval_homogeneous_scaling_and_degree_bounds_2]


theorem aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling {σ S : Type} [CommRing S] {P : MvPolynomial σ ℤ} {k : ℕ}
    (hP : P.IsHomogeneous k) (d : S) (y : σ → S) : aeval (fun i => d * y i) P = d ^ k * aeval y P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hk : ∑ i ∈ m.support, m i = k := by
    have := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk]
  ring

def homogeneous_decomposition_lift {σ : Type} (Q : MvPolynomial σ ℤ) (n : ℕ) : MvPolynomial (Option σ) ℤ :=
  ∑ k ∈ Finset.range (n + 1), X none ^ (n - k) * rename some (homogeneousComponent k Q)

theorem lifted_poly_aeval_scaling {σ S : Type} [CommRing S] {Q : MvPolynomial σ ℤ} {n : ℕ} (hQ : Q.totalDegree ≤ n)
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
  rw [this, aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling (homogeneousComponent_isHomogeneous k Q), ← mul_assoc]
  change d ^ (n - k) * d ^ k * _ = _
  rw [pow_sub_mul_pow d (by rw [Finset.mem_range] at hk; omega)]

theorem homogeneous_component_preserves_bound_homogeneous_scaling_and_degree_bounds {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : bounded_height_number_field_structure g Q) (k : ℕ) :
    bounded_height_number_field_structure g (homogeneousComponent k Q) := by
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

theorem lifted_poly_growth_bound {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : bounded_height_number_field_structure g Q) :
    bounded_height_number_field_structure (3 * g + 1) (homogeneous_decomposition_lift Q g) := by
  have h := height_finset_sum_number_field_approximation_and_witt_vectors (Finset.range (g + 1))
    (fun k => (X none ^ (g - k) * rename some (homogeneousComponent k Q) : MvPolynomial (Option σ) ℤ))
    (g := g + g) fun k _ => poly_degree_monotone_algebraic_independence_bounding (by omega)
      (valuation_mul_ball_containment_transcendence (height_pow_number_field_approximation_and_witt_vectors (degree_of_variable none) (g - k)) (height_rename_injective_number_field_approximation_and_witt_vectors (homogeneous_component_preserves_bound_homogeneous_scaling_and_degree_bounds hQ k) some))
  rw [Finset.card_range] at h
  exact poly_degree_monotone_algebraic_independence_bounding (by omega) h

theorem algebraic_indep_specialization {F K S γ ι : Type} [Field F] [Field K] [Algebra F K] [CommRing S]
    (c : γ → F) (t : ι → K) (ht : AlgebraicIndependent F t) (c' : γ → S) (T : ι → S)
    (hc : complex_algebraic_independence_condition (obstruction_set c) c') {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : ring_hom_from_pq (algebraMap F K ∘ c) t f = 0) : ring_hom_from_pq c' T f = 0 := by
  let ψ : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι (MvPolynomial γ ℤ) :=
    eval₂Hom (C.comp (Int.castRingHom _)) (Sum.elim (fun j => C (X j)) X)
  have key : ∀ (R : Type) [CommRing R] (a : γ → R) (z : ι → R) (p : MvPolynomial (γ ⊕ ι) ℤ),
      ring_hom_from_pq a z p = eval₂ (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z (ψ p) := by
    intro R _ a z p
    have : (ring_hom_from_pq a z : MvPolynomial (γ ⊕ ι) ℤ →+* R) =
        (eval₂Hom (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z).comp ψ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [ring_hom_from_pq, ψ]
      · cases i <;> simp [ring_hom_from_pq, ψ]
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
  rw [← option_eval_eq_aeval_homogeneous_scaling_and_degree_bounds_2, AlgEquiv.apply_symm_apply]

theorem rename_some_aeval_eq_eval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) : aeval (fun o => o.elim Θ (Sum.elim c x)) (rename some p) = ring_hom_from_pq c x p := by
  rw [aeval_rename, eval_sum_elim_eq_aeval_homogeneous_scaling_and_degree_bounds_2]
  rfl

theorem option_equiv_growth_bound {σ : Type} {N : ℕ} {p : Polynomial (MvPolynomial σ ℤ)} (hp : bounded_univariate_poly_of_mv N p) :
    bounded_height_number_field_structure (2 * N + 1) ((optionEquivLeft ℤ σ).symm p) :=
  gheight_option_bound (by rwa [AlgEquiv.apply_symm_apply])

theorem poly_height_derivative {σ : Type} {g : ℕ} {W : Polynomial (MvPolynomial σ ℤ)} (hW : bounded_univariate_poly_of_mv g W) :
    bounded_univariate_poly_of_mv (2 * g) (Polynomial.derivative W) := by
  refine ⟨(Polynomial.natDegree_derivative_le W).trans (by have := hW.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact zero_polynomial_satisfies_property _
  have hk : k + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  rw [hC, two_mul]
  exact valuation_mul_ball_containment_transcendence (hW.2 (k + 1)) (height_constant_number_field_approximation_and_witt_vectors (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))

theorem monic_derivative_nonvanishing {K γ ι : Type} [Field K] [CharZero K] (c : γ → K) (x : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (h_int_structure : W.Monic) (hW : poly_eval_via_split_hom c x ϑ W = 0)
    (exists_orthogonal_nilpotent_element : separable_polynomial_condition c x ϑ W) : poly_eval_via_split_hom c x ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : W.natDegree ≠ 0 := fun h0 => by
    rw [h_int_structure.natDegree_eq_zero] at h0
    rw [h0] at hW
    simp [poly_eval_via_split_hom] at hW
  have := exists_orthogonal_nilpotent_element _ (Polynomial.degree_derivative_lt h_int_structure.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn), h_int_structure.coeff_natDegree] at this
  simp [ring_hom_from_pq] at this
  exact_mod_cast this

theorem parameter_lower_bound {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : 1000 * (b + 1) ^ 2 ≤ G b := by
  have h1 : (b + 2) ^ 12 ≤ tower_growth_function_number_field_approximation_and_witt_vectors a b :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.zero_le a])).trans (Nat.pow_le_pow_left (by omega) _)
  have h2 : 2 ^ 10 ≤ (b + 2) ^ 10 := Nat.pow_le_pow_left (by omega) _
  have h3 : (b + 1) ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
  have h4 : (b + 2) ^ 12 = (b + 2) ^ 2 * (b + 2) ^ 10 := by ring
  have := hG.2 b
  nlinarith

theorem division_elimination_bound {G : ℕ → ℕ} (inverse : resultant_height_bounds_2 G) {K γ : Type} {s N : ℕ} [Field K] (c : γ → K)
    (t : Fin s → K) (ϑ : K) {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h_int_structure : W.Monic) (hW : bounded_univariate_poly_of_mv N W)
    (eval_nonzero_2 : poly_eval_via_split_hom c t ϑ W = 0) (exists_orthogonal_nilpotent_element : separable_polynomial_condition c t ϑ W) {y : K} {b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ}
    (h₁ : bounded_height_number_field_structure N b₁) (h₂ : bounded_height_number_field_structure N b₂) (h0 : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ ≠ 0)
    (hy : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ * y = aeval (fun o => o.elim ϑ (Sum.elim c t)) b₁) :
    ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ) (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), bounded_height_number_field_structure (G N) D ∧
      bounded_height_number_field_structure (2 * G N + 1 + N) P ∧ ring_hom_from_pq c t D ≠ 0 ∧
      ring_hom_from_pq c t D * y = aeval (fun o => o.elim ϑ (Sum.elim c t)) P := by
  obtain ⟨q, b', hq, hb', zero_character_bounded_denominator, h_approx_4⟩ := inverse N K γ (Fin s) c t ϑ W (optionEquivLeft ℤ _ b₂) h_int_structure hW
    (g_tightness_option_equiv h₂) eval_nonzero_2 exists_orthogonal_nilpotent_element (by rwa [option_eval_eq_aeval_homogeneous_scaling_and_degree_bounds_2])
  refine ⟨q, (optionEquivLeft ℤ _).symm b' * b₁, hq, valuation_mul_ball_containment_transcendence (option_equiv_growth_bound hb') h₁, zero_character_bounded_denominator, ?_⟩
  rw [map_mul, option_equiv_symm_aeval, h_approx_4, option_eval_eq_aeval_homogeneous_scaling_and_degree_bounds_2, mul_assoc, hy]

def option_lift_map {γ ι : Type} {s : ℕ} (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Option (γ ⊕ ι) → MvPolynomial (Option (γ ⊕ Fin s)) ℤ :=
  fun o => o.elim ((optionEquivLeft ℤ _).symm B)
    (Sum.elim (fun j => (optionEquivLeft ℤ _).symm B * X (some (Sum.inl j))) fun l => (optionEquivLeft ℤ _).symm (A l))

theorem lifted_evaluation_identity {K γ ι : Type} [CommRing K] {s g : ℕ} (c : γ → K) (x : ι → K) (t : Fin s → K) (ϑ : K)
    {B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} {A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hB : bounded_univariate_poly_of_mv g B) (hA : ∀ l, bounded_univariate_poly_of_mv g (A l))
    (hBA : ∀ l, poly_eval_via_split_hom c t ϑ B * x l = poly_eval_via_split_hom c t ϑ (A l)) {Q : MvPolynomial (γ ⊕ ι) ℤ} (hQ : bounded_height_number_field_structure g Q) :
    bounded_height_number_field_structure (10 * (g + 1) ^ 2) (aeval (option_lift_map B A) (homogeneous_decomposition_lift Q g)) ∧
      aeval (fun o => o.elim ϑ (Sum.elim c t)) (aeval (option_lift_map B A) (homogeneous_decomposition_lift Q g)) =
        poly_eval_via_split_hom c t ϑ B ^ g * ring_hom_from_pq c x Q := by
  constructor
  · refine poly_degree_monotone_algebraic_independence_bounding ?_ (cone_aeval (lifted_poly_growth_bound hQ) _ (g' := 2 * g + 2) fun o => ?_)
    · nlinarith
    rcases o with _ | j | l
    · exact poly_degree_monotone_algebraic_independence_bounding (by omega) (option_equiv_growth_bound hB)
    · exact poly_degree_monotone_algebraic_independence_bounding (by omega) (valuation_mul_ball_containment_transcendence (option_equiv_growth_bound hB) (degree_of_variable _))
    · exact poly_degree_monotone_algebraic_independence_bounding (by omega) (option_equiv_growth_bound (hA l))
  · rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun o => aeval (fun o => o.elim ϑ (Sum.elim c t)) (option_lift_map B A o)) =
        fun o : Option (γ ⊕ ι) => o.elim (poly_eval_via_split_hom c t ϑ B) fun i => poly_eval_via_split_hom c t ϑ B * Sum.elim c x i := by
      funext o
      rcases o with _ | j | l
      · exact option_equiv_symm_aeval c t ϑ B
      · simp only [option_lift_map, Option.elim_some, Sum.elim_inl, map_mul, option_equiv_symm_aeval, aeval_X]
      · simp only [option_lift_map, Option.elim_some, Sum.elim_inr, option_equiv_symm_aeval, hBA]
    rw [this, lifted_poly_aeval_scaling hQ.1, eval_sum_elim_eq_aeval_homogeneous_scaling_and_degree_bounds_2]

theorem aeval_rename_inl_homogeneous_scaling_and_degree_bounds {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (combine_evaluation_data c x Θ v) (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ) p) = ring_hom_from_pq c x p := by
  rw [aeval_rename, eval_sum_elim_eq_aeval_homogeneous_scaling_and_degree_bounds_2]
  rfl

theorem aeval_eval2_rename_inl {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (combine_evaluation_data c x Θ v) (p.eval₂ (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ)).toRingHom (X (Sum.inr none))) =
      poly_eval_via_split_hom c x Θ p := by
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, poly_eval_via_split_hom]
  congr 1
  · ext q
    · simp [ring_hom_from_pq]
    · exact aeval_rename_inl_homogeneous_scaling_and_degree_bounds c x Θ v (X _)
  · simp [combine_evaluation_data]

theorem aeval_rename_via_coercion {γ ι ι' Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S)
    (co : ι' → Φ) (p : MvPolynomial (γ ⊕ ι') ℤ) :
    aeval (combine_evaluation_data c x Θ v) (rename (Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (some (co l))) p) =
      ring_hom_from_pq c (v ∘ co) p := by
  rw [aeval_rename, eval_sum_elim_eq_aeval_homogeneous_scaling_and_degree_bounds_2]
  congr 2
  funext i
  rcases i with j | l <;> rfl

theorem linear_le_quadratic_bound (g : ℕ) : 6 * g + 11 ≤ 1000 * (g + 1) ^ 2 := by nlinarith

theorem quadratic_product_le_quadratic_bound (y : ℕ) : (8 * y + 17) * (3 * y + 1) ≤ 1000 * (y + 1) ^ 2 := by nlinarith

end homogeneous_decomposition_height
open homogeneous_decomposition_height in
theorem main_conjecture_bounded_height_transfer : main_conjecture_statement_auxiliary_vanishing_and_main_results := by
  intro _ cover a G hG inverse g s F K γ ι Ψ _ _ _ _ _ _ _ c e x θ W B A num den hs hcard _ hW hB hA h_int_structure hind hx0
    hnd eval_nonzero_2 exists_orthogonal_nilpotent_element h_orthogonal_4 hBA
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set c' : γ → K := algebraMap F K ∘ c with hc'
  set t : Fin s → K := x ∘ e with ht
  set ϑ : K := ring_hom_from_pq c' x θ with h_threshold_pos
  let ev : MvPolynomial (Option (γ ⊕ Fin s)) ℤ →ₐ[ℤ] K := aeval fun o => o.elim ϑ (Sum.elim c' t)
  have hsg : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨k, transition_matrix_existence, abs_k_bound, transfer_prop_a⟩ : ∃ k : ℤ, (k : K) ≠ 0 ∧ ϑ + k ≠ 0 ∧ k.natAbs ≤ 2 := by
    by_cases h : ϑ + 1 = 0
    · refine ⟨2, by norm_num, fun h2 => one_ne_zero (α := K) ?_, by norm_num⟩
      push_cast at h2
      linear_combination h2 - h
    · exact ⟨1, by norm_num, by simpa using h, by norm_num⟩
  have hW' := monic_derivative_nonvanishing c' t ϑ h_int_structure eval_nonzero_2 exists_orthogonal_nilpotent_element
  let N₁ := 10 * (g + 1) ^ 2
  let integrality_condition_height_bound_main_theorems : K → Prop := fun y => ∃ b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ, bounded_height_number_field_structure N₁ b₁ ∧ bounded_height_number_field_structure N₁ b₂ ∧
    ev b₂ ≠ 0 ∧ ev b₂ * y = ev b₁
  have house_one_le_one_house_function_and_theta_polynomials : ∀ N, bounded_height_number_field_structure N (1 : MvPolynomial (Option (γ ⊕ Fin s)) ℤ) := fun N => by
    simpa using height_constant_number_field_approximation_and_witt_vectors (σ := Option (γ ⊕ Fin s)) (g := N) (m := 1) (by simpa using Nat.one_le_two_pow)
  have hconst : ∀ p, bounded_height_number_field_structure N₁ p → integrality_condition_height_bound_main_theorems (ev p) := fun p hp => ⟨p, 1, hp, house_one_le_one_house_function_and_theta_polynomials N₁, by simp, by simp⟩
  have hβ : ev ((optionEquivLeft ℤ _).symm B ^ g) = poly_eval_via_split_hom c' t ϑ B ^ g := by
    rw [map_pow]
    exact congrArg (· ^ g) (option_equiv_symm_aeval c' t ϑ B)
  have h_bounded_height_9 : bounded_height_number_field_structure N₁ ((optionEquivLeft ℤ _).symm B ^ g) :=
    poly_degree_monotone_algebraic_independence_bounding (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (height_pow_number_field_approximation_and_witt_vectors (option_equiv_growth_bound hB) g)
  have coefficients_realizable_as_mvpolynomials : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, bounded_height_number_field_structure g Q → ∃ b, bounded_height_number_field_structure N₁ b ∧
      ev b = ev ((optionEquivLeft ℤ _).symm B ^ g) * ring_hom_from_pq c' x Q := fun Q hQ => by
    obtain ⟨h1, h2⟩ := lifted_evaluation_identity c' x t ϑ hB hA hBA hQ
    exact ⟨_, h1, h2.trans (by rw [hβ])⟩
  have beta_ne_zero : ev ((optionEquivLeft ℤ _).symm B ^ g) ≠ 0 := by rw [hβ]; exact pow_ne_zero _ h_orthogonal_4
  have fraction_ring_emb : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, bounded_height_number_field_structure g Q → integrality_condition_height_bound_main_theorems (ring_hom_from_pq c' x Q) := fun Q hQ => by
    obtain ⟨b, hb, hbe⟩ := coefficients_realizable_as_mvpolynomials Q hQ
    exact ⟨b, _, hb, h_bounded_height_9, beta_ne_zero, hbe.symm⟩
  have hinv : ∀ y, integrality_condition_height_bound_main_theorems y → y ≠ 0 → integrality_condition_height_bound_main_theorems y⁻¹ := fun y ⟨b₁, b₂, h₁, h₂, h0, hy⟩ hy0 =>
    ⟨b₂, b₁, h₂, h₁, by rw [← hy]; exact mul_ne_zero h0 hy0, by rw [← hy, mul_assoc, mul_inv_cancel₀ hy0, mul_one]⟩
  let saturation_connectedness_transfer : MvPolynomial (γ ⊕ ι) ℤ := ∏ i, X (Sum.inr (e i))
  have h_matrix_eq_3 : ring_hom_from_pq c' x saturation_connectedness_transfer = ∏ i, t i := by simp [saturation_connectedness_transfer, ring_hom_from_pq]; rfl
  let F₁ : Finset K := (Finset.univ.image x ∪ Finset.univ.image (fun f => ring_hom_from_pq c' x (num f) / ring_hom_from_pq c' x (den f)) ∪
    Finset.univ.image fun f => ring_hom_from_pq c' x (den f)) ∪ {∏ i, t i, ϑ + k, (k : K), poly_eval_via_split_hom c' t ϑ (Polynomial.derivative W)}
  have hF₁ : ∀ y ∈ F₁, y ≠ 0 ∧ integrality_condition_height_bound_main_theorems y := by
    intro y hy
    simp only [F₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hy
    rcases hy with ((⟨l, rfl⟩ | ⟨f, rfl⟩) | ⟨f, rfl⟩) | rfl | rfl | rfl | rfl
    · refine ⟨hx0 l, (optionEquivLeft ℤ _).symm (A l), (optionEquivLeft ℤ _).symm B,
        poly_degree_monotone_algebraic_independence_bounding (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (option_equiv_growth_bound (hA l)),
        poly_degree_monotone_algebraic_independence_bounding (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (option_equiv_growth_bound hB), ?_, ?_⟩
      · exact (option_equiv_symm_aeval c' t ϑ B).trans_ne h_orthogonal_4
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
      exact fraction_ring_emb saturation_connectedness_transfer (poly_degree_monotone_algebraic_independence_bounding (by simp; omega) (height_finset_prod_number_field_approximation_and_witt_vectors Finset.univ _ fun i _ => degree_of_variable _))
    · refine ⟨abs_k_bound, ?_⟩
      have := hconst (X none + C k) (poly_degree_monotone_algebraic_independence_bounding (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (height_bound_addition_bound_increases (degree_of_variable none) (height_constant_number_field_approximation_and_witt_vectors (by simpa using transfer_prop_a))))
      simpa [ev] using this
    · refine ⟨transition_matrix_existence, ?_⟩
      have := hconst (C k) (poly_degree_monotone_algebraic_independence_bounding (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (height_constant_number_field_approximation_and_witt_vectors (g := 1) (by simpa using transfer_prop_a)))
      simpa [ev] using this
    · refine ⟨hW', ?_⟩
      have := hconst _ (poly_degree_monotone_algebraic_independence_bounding (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (option_equiv_growth_bound (poly_height_derivative hW)))
      rwa [option_equiv_symm_aeval] at this
  let F₀ : Finset K := F₁ ∪ F₁.image (·⁻¹)
  have hF₀ : ∀ y ∈ F₀, y ≠ 0 ∧ y⁻¹ ∈ F₀ ∧ integrality_condition_height_bound_main_theorems y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact ⟨(hF₁ y h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), (hF₁ y h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact ⟨inv_ne_zero (hF₁ z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz,
        hinv z (hF₁ z hz).2 (hF₁ z hz).1⟩
  have mem_union_left_2 : ∀ y ∈ F₁, y ∈ F₀ := fun y hy => Finset.mem_union_left _ hy
  have h_card_bound_51 : F₀.card ≤ 4 * g + 8 := by
    have h₁ : F₁.card ≤ card ι + card Ψ + card Ψ + 4 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_four))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_)) ?_) <;> exact Finset.card_image_le.trans (by simp)
    have h₀ : F₀.card ≤ F₁.card + F₁.card := (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    omega
  let N₂ := 2 * G N₁ + 1 + N₁
  have h_size_component_2 : bounded_univariate_poly_of_mv N₁ W := ⟨hW.1.trans (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith),
    fun j => poly_degree_monotone_algebraic_independence_bounding (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (hW.2 j)⟩
  have hrep : ∀ y : {y // y ∈ F₀}, ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ) (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ),
      bounded_height_number_field_structure N₂ D ∧ bounded_height_number_field_structure N₂ P ∧ ring_hom_from_pq c' t D ≠ 0 ∧ ring_hom_from_pq c' t D * y.1 = ev P := by
    intro y
    obtain ⟨b₁, b₂, h₁, h₂, h0, hy⟩ := (hF₀ y.1 y.2).2.2
    obtain ⟨D, P, hD, hP, hD0, h_divisor_2⟩ := division_elimination_bound inverse c' t ϑ h_int_structure h_size_component_2 eval_nonzero_2 exists_orthogonal_nilpotent_element h₁ h₂ h0 hy
    exact ⟨D, P, poly_degree_monotone_algebraic_independence_bounding (by omega) hD, hP, hD0, h_divisor_2⟩
  choose D P hD hP hD0 h_divisor_2 using hrep
  let dl : MvPolynomial (γ ⊕ Fin s) ℤ := ∏ f, D f
  have h_is_unit_5 : ring_hom_from_pq c' t dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hD0 f
  let F : Finset K := F₀ ∪ {ring_hom_from_pq c' t dl, (ring_hom_from_pq c' t dl)⁻¹}
  have h_finset_cover : ∀ y ∈ F, y ∈ F₀ ∨ y = ring_hom_from_pq c' t dl ∨ y = (ring_hom_from_pq c' t dl)⁻¹ := fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => by simpa using h
  have f_contains_f0 : ∀ y ∈ F₀, y ∈ F := fun y hy => Finset.mem_union_left _ hy
  have hF0 : ∀ y ∈ F, y ≠ 0 := fun y hy => by
    rcases h_finset_cover y hy with h | rfl | rfl
    · exact (hF₀ y h).1
    · exact h_is_unit_5
    · exact inv_ne_zero h_is_unit_5
  have h_cont_inv : ∀ y ∈ F, y⁻¹ ∈ F := fun y hy => by
    rcases h_finset_cover y hy with h | rfl | rfl
    · exact f_contains_f0 _ (hF₀ y h).2.1
    · simp [F]
    · simp [F]
  have hcard : F.card ≤ 4 * g + 10 :=
    (Finset.card_union_le _ _).trans (by have := Finset.card_le_two (a := ring_hom_from_pq c' t dl) (b := (ring_hom_from_pq c' t dl)⁻¹); omega)
  let N₃ := (2 * F₀.card + 1) * N₂
  have slope_eq_lambda : ∀ f : {y // y ∈ F}, ∃ p, bounded_height_number_field_structure N₃ p ∧ ring_hom_from_pq c' t dl * f.1 = ev p := by
    intro f
    rcases h_finset_cover f.1 f.2 with h | h | h
    · refine ⟨P ⟨f.1, h⟩ * rename some (∏ f' ∈ Finset.univ.erase ⟨f.1, h⟩, D f'), poly_degree_monotone_algebraic_independence_bounding ?_
        (valuation_mul_ball_containment_transcendence (hP _) (height_rename_injective_number_field_approximation_and_witt_vectors (height_finset_prod_number_field_approximation_and_witt_vectors _ _ fun f' _ => hD f') some)), ?_⟩
      · have : (Finset.univ.erase (⟨f.1, h⟩ : {y // y ∈ F₀})).card ≤ F₀.card :=
          (Finset.card_erase_le).trans (by simp)
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [map_mul, ← h_divisor_2, rename_some_aeval_eq_eval, map_prod, map_prod, ← Finset.mul_prod_erase Finset.univ _
          (Finset.mem_univ (⟨f.1, h⟩ : {y // y ∈ F₀}))]
        ring
    · refine ⟨rename some (dl * dl), poly_degree_monotone_algebraic_independence_bounding ?_ (height_rename_injective_number_field_approximation_and_witt_vectors (valuation_mul_ball_containment_transcendence
        (height_finset_prod_number_field_approximation_and_witt_vectors Finset.univ _ fun f' _ => hD f') (height_finset_prod_number_field_approximation_and_witt_vectors Finset.univ _ fun f' _ => hD f')) some), ?_⟩
      · simp only [Finset.card_univ, Fintype.card_coe]
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [rename_some_aeval_eq_eval, h, map_mul]
    · refine ⟨1, house_one_le_one_house_function_and_theta_polynomials N₃, ?_⟩
      rw [h, mul_inv_cancel₀ h_is_unit_5, map_one]
  choose h_choose_5 term_vyyoda slope_eq_lambda using slope_eq_lambda
  have isderm_implies_vanishing : ∀ y ∈ F₁, y ∈ F := fun y hy => f_contains_f0 _ (mem_union_left_2 _ hy)
  have h_inv_in_f : ∀ {y}, y ∈ F₁ → y⁻¹ ∈ F := fun hy => h_cont_inv _ (isderm_implies_vanishing _ hy)
  let Φ := {y // y ∈ F}
  let co : ι → Φ := fun l => ⟨x l, isderm_implies_vanishing _ (by simp [F₁])⟩
  let sym : Ψ → Φ := fun f => ⟨ring_hom_from_pq c' x (num f) / ring_hom_from_pq c' x (den f), isderm_implies_vanishing _ (by simp [F₁])⟩
  let has_deriv_at_inverse : Ψ → Φ := fun f => ⟨(ring_hom_from_pq c' x (den f))⁻¹, h_inv_in_f (by simp [F₁])⟩
  let pt : Φ := ⟨∏ i, t i, isderm_implies_vanishing _ (by simp [F₁])⟩
  let property_B_monotone_in_R : Φ := ⟨ϑ + k, isderm_implies_vanishing _ (by simp [F₁])⟩
  let sa' : Φ := ⟨k, isderm_implies_vanishing _ (by simp [F₁])⟩
  let eval_sum_poly : Φ := ⟨(ring_hom_from_pq c' t dl)⁻¹, by simp [F]⟩
  let pointwise_eq_of_set_family : Φ := ⟨(poly_eval_via_split_hom c' t ϑ (Polynomial.derivative W))⁻¹, h_inv_in_f (by simp [F₁])⟩
  let 𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ Unit :=
    { dl := dl
      W := W
      el := fun f => optionEquivLeft ℤ _ (h_choose_5 f)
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
      finrank_monotone := fun _ => Nat.zero_le _
      adjoin_single_finite_dim_le_degree := rfl
      step := fun β h => absurd (Subsingleton.elim β ()) h }
  have hgen : ∀ f, ring_hom_from_pq c' t 𝓜.dl * f.1 = poly_eval_via_split_hom c' t ϑ (𝓜.el f) := fun f =>
    (slope_eq_lambda f).trans (option_eval_eq_aeval_homogeneous_scaling_and_degree_bounds_2 c' t ϑ (h_choose_5 f)).symm
  have spec : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      complex_algebraic_independence_condition (obstruction_set c) c'' → IsUnit (ring_hom_from_pq c'' T 𝓜.dl) → poly_eval_via_split_hom c'' T Θ 𝓜.W = 0 →
      (∀ f, ring_hom_from_pq c'' T 𝓜.dl * v' f = poly_eval_via_split_hom c'' T Θ (𝓜.el f)) →
      ∀ H : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ, aeval (combine_evaluation_data c' t ϑ Subtype.val) H = 0 →
        aeval (combine_evaluation_data c'' T Θ v') H = 0 := by
    intro S _ c'' T Θ v' hc hu hΘ frame_derivative_formula H hH
    exact cover K S γ (Fin s) Φ 𝓜.dl W 𝓜.el c' t ϑ Subtype.val c'' T Θ v' h_int_structure exists_orthogonal_nilpotent_element eval_nonzero_2 hgen
      (fun f hf => algebraic_indep_specialization c t hind c'' T hc hf) hu hΘ frame_derivative_formula H (RingHom.mem_ker.2 hH)
  let ρ : γ ⊕ ι → (γ ⊕ Fin s) ⊕ Option Φ := Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (some (co l))
  let boolean_formula : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ :=
    (Polynomial.derivative W).eval₂ (rename (Sum.inl : γ ⊕ Fin s → (γ ⊕ Fin s) ⊕ Option Φ)).toRingHom
      (X (Sum.inr none))
  have hypothesis_name : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      complex_algebraic_independence_condition (obstruction_set c) c'' → IsUnit (ring_hom_from_pq c'' T 𝓜.dl) → poly_eval_via_split_hom c'' T Θ 𝓜.W = 0 →
      (∀ f, ring_hom_from_pq c'' T 𝓜.dl * v' f = poly_eval_via_split_hom c'' T Θ (𝓜.el f)) → ∀ i, v' (co (e i)) = T i := by
    intro S _ c'' T Θ v' hc hu hΘ frame_derivative_formula i
    have h := spec S c'' T Θ v' hc hu hΘ frame_derivative_formula (X (Sum.inr (some (co (e i)))) - X (Sum.inl (Sum.inr i)))
      (by simp [combine_evaluation_data, co, t])
    simpa [combine_evaluation_data, sub_eq_zero] using h
  have hdiff : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      complex_algebraic_independence_condition (obstruction_set c) c'' → IsUnit (ring_hom_from_pq c'' T 𝓜.dl) → poly_eval_via_split_hom c'' T Θ 𝓜.W = 0 →
      (∀ f, ring_hom_from_pq c'' T 𝓜.dl * v' f = poly_eval_via_split_hom c'' T Θ (𝓜.el f)) →
      v' pointwise_eq_of_set_family * poly_eval_via_split_hom c'' T Θ (Polynomial.derivative W) = 1 := by
    intro S _ c'' T Θ v' hc hu hΘ frame_derivative_formula
    have h := spec S c'' T Θ v' hc hu hΘ frame_derivative_formula (X (Sum.inr (some pointwise_eq_of_set_family)) * boolean_formula - 1) (by
      rw [map_sub, map_mul, map_one, aeval_eval2_rename_inl, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hW'))
    rwa [map_sub, map_mul, map_one, aeval_eval2_rename_inl, aeval_X, sub_eq_zero] at h
  have t_maps_to_aeval : implicit_function_property 𝓜 (obstruction_set c) := by
    intro S _ c'' T Θ v' hc hu hΘ frame_derivative_formula
    refine ⟨IsUnit.of_mul_eq_one_right _ (hdiff S c'' T Θ v' hc hu hΘ frame_derivative_formula), fun f => ?_,
      hypothesis_name S c'' T Θ v' hc hu hΘ frame_derivative_formula, ?_, fun β hβ => absurd (Subsingleton.elim β ()) hβ⟩
    · have h := spec S c'' T Θ v' hc hu hΘ frame_derivative_formula (X (Sum.inr (some f)) * X (Sum.inr (some (𝓜.inv f))) - 1)
        (by simp [combine_evaluation_data, 𝓜, mul_inv_cancel₀ (hF0 f.1 f.2)])
      simpa [combine_evaluation_data, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ frame_derivative_formula (X (Sum.inr (some pt)) - ∏ i, X (Sum.inl (Sum.inr i)))
        (by simp [combine_evaluation_data, pt])
      simpa [combine_evaluation_data, sub_eq_zero] using h
  have complete : nondegeneracy_property 𝓜 (obstruction_set c) := by
    refine ⟨property_B_monotone_in_R, sa', eval_sum_poly, pointwise_eq_of_set_family, fun S _ c'' T Θ v' hc hu hΘ frame_derivative_formula => ⟨?_, ?_, hdiff S c'' T Θ v' hc hu hΘ frame_derivative_formula⟩⟩
    · have h := spec S c'' T Θ v' hc hu hΘ frame_derivative_formula (X (Sum.inr (some property_B_monotone_in_R)) - X (Sum.inr (some sa')) - X (Sum.inr none))
        (by simp [combine_evaluation_data, property_B_monotone_in_R, sa'])
      simpa [combine_evaluation_data, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ frame_derivative_formula (X (Sum.inr (some eval_sum_poly)) * rename Sum.inl dl - 1) (by
        rw [map_sub, map_mul, map_one, aeval_rename_inl_homogeneous_scaling_and_degree_bounds, aeval_X]
        exact sub_eq_zero.2 (inv_mul_cancel₀ h_is_unit_5))
      rwa [map_sub, map_mul, map_one, aeval_rename_inl_homogeneous_scaling_and_degree_bounds, aeval_X, sub_eq_zero] at h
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
  have bounded : system_size_bound (G^[4] g) 𝓜 := by
    refine ⟨?_, poly_degree_monotone_algebraic_independence_bounding ((?_ : _ ≤ N₃).trans hN₃) (height_finset_prod_number_field_approximation_and_witt_vectors Finset.univ _ fun f _ => hD f),
      ⟨hW.1.trans (by omega), fun j => poly_degree_monotone_algebraic_independence_bounding (by omega) (hW.2 j)⟩,
      fun f => g_tightness_option_equiv (poly_degree_monotone_algebraic_independence_bounding hN₃ (term_vyyoda f)), fun _ => zero_polynomial_satisfies_property _⟩
    · have hΦ : Fintype.card Φ = F.card := Fintype.card_coe F
      show s + card γ + Fintype.card Φ + card Unit ≤ _
      rw [hΦ, Fintype.card_unit]
      omega
    · simp only [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨Φ, inferInstance, 𝓜, Subtype.val, co, sym, ⟨t_maps_to_aeval, complete, bounded⟩, rfl,
    ⟨isUnit_iff_ne_zero.2 h_is_unit_5, eval_nonzero_2, hgen⟩, rfl, ?_⟩
  intro S _ c'' T Θ v' hc ⟨hu, hΘ, frame_derivative_formula⟩
  refine ⟨funext (hypothesis_name S c'' T Θ v' hc hu hΘ frame_derivative_formula), fun f => ⟨?_, ?_⟩, fun h hh => ?_⟩
  · have h := spec S c'' T Θ v' hc hu hΘ frame_derivative_formula (X (Sum.inr (some (has_deriv_at_inverse f))) * rename ρ (den f) - 1) (by
      rw [map_sub, map_mul, map_one, aeval_rename_via_coercion, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ (hnd f).2.2.2))
    rw [map_sub, map_mul, map_one, aeval_rename_via_coercion, aeval_X, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  · have h := spec S c'' T Θ v' hc hu hΘ frame_derivative_formula (X (Sum.inr (some (sym f))) * rename ρ (den f) - rename ρ (num f)) (by
      rw [map_sub, map_mul, aeval_rename_via_coercion, aeval_rename_via_coercion, aeval_X]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ (hnd f).2.2.2))
    rwa [map_sub, map_mul, aeval_rename_via_coercion, aeval_rename_via_coercion, aeval_X, sub_eq_zero] at h
  · have h' := spec S c'' T Θ v' hc hu hΘ frame_derivative_formula (rename ρ h) (by rw [aeval_rename_via_coercion]; exact hh)
    rwa [aeval_rename_via_coercion] at h'

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.pullback_context
