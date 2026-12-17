import Proofs.bounded_weight_filtration
import Proofs.monomial_index_filtration
import Proofs.iterated_map_product_bound

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)
open bounded_height_framework.height_bound_implications.Core (witt_vector_truncation_agreement_core_diophantine_approximation)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)

namespace witt_frobenius_filtration

def def_witt_frobenius_filtration (p m : ℕ) {ι S : Type} [CommRing S] (r : S) : computable_with_exp_bound S fun _ : Option ι => m + 1 :=
  C r * variable_X_at_index m none ^ p ^ m

lemma frobenius_power_identity_witt_frobenius_filtration {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S]
    (hδ : δ = 0 ∨ δ = 1) (a : S) :
    ((δ : computable_with_exp_bound S fun _ : Option ι => m + 1) * C a * variable_X_at_index m none) ^ p ^ m =
      def_witt_frobenius_filtration p m (ι := ι) ((δ : S) * a ^ p ^ m) := by
  have pm_intertwining : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h_delta_in_p : ((δ : computable_with_exp_bound S fun _ : Option ι => m + 1)) ^ p ^ m = δ := by
    rcases hδ with h | h <;> simp [h, zero_pow pm_intertwining]
  rw [mul_pow, mul_pow, h_delta_in_p, def_witt_frobenius_filtration, map_mul, map_pow, map_natCast]

lemma frobenius_power_witt_polynomial {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (a : S) :
    (1 + (δ : computable_with_exp_bound S fun _ : Option ι => m + 1) * C a * variable_X_at_index m none) ^ p ^ m =
      1 + def_witt_frobenius_filtration p m (ι := ι) ((δ : S) * a ^ p ^ m) := by
  rw [add_pow_char_pow, one_pow, frobenius_power_identity_witt_frobenius_filtration hδ]

lemma frobenius_sum_power_identity {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (a : S) (n : ℕ) :
    (∑ i ∈ Finset.range n, (-((δ : computable_with_exp_bound S fun _ : Option ι => m + 1) * C a * variable_X_at_index m
        none)) ^ i) ^ p ^ m =
      ∑ i ∈ Finset.range n, (-def_witt_frobenius_filtration p m (ι := ι) ((δ : S) * a ^ p ^ m)) ^ i := by
  rw [← iterateFrobenius_def (R := computable_with_exp_bound S fun _ : Option ι => m + 1) (p := p) (n := m), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, map_neg, iterateFrobenius_def, frobenius_power_identity_witt_frobenius_filtration hδ]

lemma unit_witt_coeff_power_identity {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (u u₁ : WittVector p S) (hu : u * u₁ = 1) (N : ℕ) :
    (witt_vector_shifted_sum p m ι u δ).coeff 0 ^ (N * p ^ m) = C (u.coeff 0 ^ (N * p ^ m)) *
      (1 + def_witt_frobenius_filtration p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ N := by
  have coeff_zero_prod_2 : u.coeff 0 * u₁.coeff 0 = 1 := by
    have := congrArg (fun z => WittVector.constantCoeff z) hu
    simpa only [map_mul, map_one, WittVector.constantCoeff_apply] using this
  have h0 : (witt_vector_shifted_sum p m ι u δ).coeff 0 = C (u.coeff 0) *
      (1 + (δ : computable_with_exp_bound S fun _ : Option ι => m + 1) * C (u₁.coeff 0) * variable_X_at_index m none) := by
    rw [← WittVector.constantCoeff_apply]
    simp only [witt_vector_shifted_sum, map_add, map_mul, map_natCast, WittVector.constantCoeff_apply,
      WittVector.map_coeff, witt_poly_coeff_zero_is_X]
    have : C (u.coeff 0) * C (u₁.coeff 0) = (1 : computable_with_exp_bound S fun _ : Option ι => m + 1) := by
      rw [← map_mul, coeff_zero_prod_2, map_one]
    linear_combination (-(δ : computable_with_exp_bound S fun _ : Option ι => m + 1) * variable_X_at_index m none) * this
  rw [h0, mul_pow, map_pow]
  congr 1
  rw [mul_comm N, pow_mul, frobenius_power_witt_polynomial hδ]

lemma coeff_zero_of_teichmuller_product {p : ℕ} [Fact p.Prime] {m δ n : ℕ} {ι S : Type} [CommRing S]
    (x : tree_lift_data p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (l : ι) :
    (teichmuller_lift_component p m x u₁ e δ n l).coeff 0 = C ((x l).coeff 0) *
      ((1 + (δ : computable_with_exp_bound S fun _ : Option ι => m + 1) * C (u₁.coeff 0) * variable_X_at_index m none) ^ (e l).toNat *
        (∑ i ∈ Finset.range n, (-((δ : computable_with_exp_bound S fun _ : Option ι => m + 1) * C (u₁.coeff 0) *
          variable_X_at_index m none)) ^ i) ^ (-e l).toNat) * (1 + variable_X_at_index m (some l)) := by
  rw [← WittVector.constantCoeff_apply]
  simp only [teichmuller_lift_component, unit_correction_factor, map_mul, map_add, map_pow, map_sum, map_neg, map_one,
    map_natCast, WittVector.constantCoeff_apply, WittVector.map_coeff, witt_poly_coeff_zero_is_X]

lemma product_coeff_power_factorization {p : ℕ} [Fact p.Prime] {m δ n D : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    [Fintype ι] (hδ : δ = 0 ∨ δ = 1) (x : tree_lift_data p ι S) (u₁ : WittVector p S) (e : ι → ℤ) :
    (∏ l, (teichmuller_lift_component p m x u₁ e δ n l).coeff 0) ^ (D * p ^ m) =
      C (∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
        (1 + def_witt_frobenius_filtration p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ (D * ∑ l, (e l).toNat) *
        (∑ i ∈ Finset.range n, (-def_witt_frobenius_filtration p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ i) ^
          (D * ∑ l, (-e l).toNat) * ∏ l, (1 + variable_X_at_index m (some l)) ^ (D * p ^ m) := by
  simp only [coeff_zero_of_teichmuller_product, ← Finset.prod_pow]
  rw [← frobenius_power_witt_polynomial hδ, ← frobenius_sum_power_identity hδ]
  simp only [← pow_mul, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, map_prod, map_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [mul_pow, ← pow_mul]
  ring

theorem main_congruence_witt_teichmuller (hSub : matrix_proportionality) {p : ℕ} [Fact p.Prime] {m Γ θ D N ε δ : ℕ}
    {K S ι : Type} [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype ι] (hΓ : 2 * m + 2 ≤ Γ)
    (Q : witt_mv_polynomial K (m + 1) ι) (e : ι → ℤ) (R : computable_with_exp_bound K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : tree_lift_data p ι A) (u : WittVector p A)
        (t : ι → A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
          (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
      (∀ l, witt_vector_truncation_agreement_core_diophantine_approximation (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l =>
            WittVector.teichmuller p (t l)) R)
    (x u' t : tree_lift_data p ι S) (u u₁ : WittVector p S) (hu : u * u₁ = 1)
    (hx : ∀ l, IsUnit ((x l).coeff 0)) (hu0 : IsUnit (u.coeff 0)) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hεδ : ε = 0 ∨ δ = 0)
    (hδ : δ = 0 ∨ δ = 1) :
    Ideal.Quotient.mk (ideal_of_high_index_monomials p m Γ (Option ι) S ((θ + 1) * p ^ m))
        (C (u.coeff 0 ^ (N * p ^ m)) *
          Polynomial.eval₂ (Int.castRingHom _)
              (def_witt_frobenius_filtration p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m))
            ((1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
              (∑ i ∈ Finset.range ((θ + 1) * p ^ m + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l,
                  (e l).toNat)) *
          evaluated_lifted_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)) =
      Ideal.Quotient.mk (ideal_of_high_index_monomials p m Γ (Option ι) S ((θ + 1) * p ^ m))
        (C (∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
          product_times_evaluation p m ((θ + 1) * p ^ m) δ D R u u' fun l => (t l).coeff 0) := by
  classical
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  set B := (θ + 1) * p ^ m with hB
  have key := ideal_quotient_evaluation_identity_witt_frobenius_filtration_3 (B := B) (n := B + 1) hSub hΓ
      (Nat.lt_succ_self B) Q D N ε e R hR x u' t
    u u₁ δ hu hx hu0 ht hxu hεδ
  have hG : ev K _ (Sum.elim (fun o : Option ι => o.elim (witt_vector_shifted_sum p m ι u δ) (witt_vector_component_scaled p m u'))
      fun l => WittVector.teichmuller p (teichmuller_approx_def p m (B + 1) t l)) R =
      ev K _ (teichmuller_lift_polynomial p m B δ u u' fun l => (t l).coeff 0) R := by
    congr 1
  rw [unit_witt_coeff_power_identity hδ u u₁ hu N, product_coeff_power_factorization hδ x u₁ e, hG] at key
  clear hR hx ht hxu hG
  set Z := def_witt_frobenius_filtration p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m) with morphism_evaluation_at_points
  set g := ∑ i ∈ Finset.range (B + 1), (-Z) ^ i with hg
  set mk := Ideal.Quotient.mk (ideal_of_high_index_monomials p m Γ (Option ι) S B) with main_conjunction_third_group_holds
  have pm_intertwining : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h_z_nonneg : constantCoeff (-Z) = 0 := by
    rw [map_neg, morphism_evaluation_at_points, def_witt_frobenius_filtration, map_mul, map_pow, variable_X_at_index, constantCoeff_X, zero_pow pm_intertwining, mul_zero,
      neg_zero]
  have hinv : mk (1 + Z) * mk g = 1 := by
    have h1 := mul_neg_geom_sum (-Z) (B + 1)
    rw [sub_neg_eq_add] at h1
    rw [← map_mul, hg, h1, map_sub, map_one, pow_succ, (Ideal.Quotient.eq_zero_iff_mem).mpr
      (Ideal.mul_mem_right _ _ (pow_B_in_ideal hΓ h_z_nonneg B)), sub_zero]
  have hw : (mk (1 + Z) * mk g) ^ (D * ∑ l, (e l).toNat + D * ∑ l, (-e l).toNat) = 1 := by
    rw [hinv, one_pow]
  have homogeneous_form_eval_diophantine_approximation_main_2 : Polynomial.eval₂ (Int.castRingHom _) Z
      ((1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
        (∑ i ∈ Finset.range (B + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l, (e l).toNat)) =
      (1 + Z) ^ (N + D * ∑ l, (-e l).toNat) * g ^ (D * ∑ l, (e l).toNat) := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_pow, Polynomial.eval₂_add,
      Polynomial.eval₂_one, Polynomial.eval₂_X, Polynomial.eval₂_finsetSum, hg]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_X]
  rw [homogeneous_form_eval_diophantine_approximation_main_2]
  unfold product_times_evaluation
  simp only [map_mul, map_pow] at key ⊢
  linear_combination (mk (1 + Z) ^ (D * ∑ l, (-e l).toNat) * mk g ^ (D * ∑ l, (e l).toNat)) * key +
    (mk (C (∏ l, (x l).coeff 0 ^ (D * p ^ m))) * mk (∏ l, (1 + variable_X_at_index m (some l)) ^ (D * p ^ m)) *
      mk (ev K _ (teichmuller_lift_polynomial p m B δ u u' fun l => (t l).coeff 0) R)) * hw

theorem coeff_bound_submodule_membership (sl_condition : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) {p : ℕ} [Fact p.Prime] {m Γ θ : ℕ} {K S ι η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (hΓ : 1 ≤ Γ) (w : η → WittVector p S)
    (𝔅 : Submodule K S) (a b : ℝ) (s r : S) (F : Polynomial ℤ) (hF : F.coeff 0 = 1)
    (P : computable_with_exp_bound S fun _ : Option ι => m + 1) (J : grid_index_type fun _ : Option ι => m + 1)
    (left_kernel_of_one_minus_eps : index p m Γ J < (θ + 1) * p ^ m)
    (ideal_restriction_norm_bound : ∀ I, index p m Γ I < θ * p ^ m → P.coeff I ∈ 𝔅 * witt_vector_weight_submodule p K (m + 1) w a)
    (hsr : ∀ j ≤ θ, s * r ^ j ∈ witt_vector_weight_submodule p K (m + 1) w b) :
    (C s * Polynomial.eval₂ (Int.castRingHom _) (def_witt_frobenius_filtration p m (ι := ι) r) F * P).coeff J -
      s * P.coeff J ∈ 𝔅 * witt_vector_weight_submodule p K (m + 1) w (a + b) := by
  classical
  set v0 := monomial_single_variable m (none : Option ι) with cons_le_sum_pairs
  have hE : Polynomial.eval₂ (Int.castRingHom _) (def_witt_frobenius_filtration p m (ι := ι) r) F =
      ∑ j ∈ F.support, X v0 ^ (j * p ^ m) * C ((F.coeff j : S) * r ^ j) := by
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [def_witt_frobenius_filtration, variable_X_at_index, eq_intCast, mul_pow, ← pow_mul, map_mul, map_pow,
        map_intCast, cons_le_sum_pairs]
    ring
  have hsum : (C s * Polynomial.eval₂ (Int.castRingHom _) (def_witt_frobenius_filtration p m (ι := ι) r) F * P).coeff J =
      ∑ j ∈ F.support, (if Finsupp.single v0 (j * p ^ m) ≤ J then s * ((F.coeff j : S) * r ^ j) *
        P.coeff (J - Finsupp.single v0 (j * p ^ m)) else 0) := by
    rw [hE, Finset.mul_sum, Finset.sum_mul, coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show C s * (X v0 ^ (j * p ^ m) * C ((F.coeff j : S) * r ^ j)) * P =
      monomial (Finsupp.single v0 (j * p ^ m)) (s * ((F.coeff j : S) * r ^ j)) * P by
        rw [← C_mul_X_pow_eq_monomial]; simp only [map_mul]; ring, coeff_monomial_mul']
  obtain ⟨hmono, -, hmul, -⟩ := sl_condition p K (m + 1) η S w
  have h0 : (0 : ℕ) ∈ F.support := by rw [Polynomial.mem_support_iff, hF]; exact one_ne_zero
  rw [hsum, ← Finset.add_sum_erase _ _ h0]
  simp only [zero_mul, zero_le, ite_true, hF, Int.cast_one, pow_zero, mul_one,
    Finsupp.single_zero, tsub_zero]
  rw [add_sub_cancel_left]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
  split_ifs with hle
  · set J' := J - Finsupp.single v0 (j * p ^ m) with hJ'
    have h_period_domain_exists : J = J' + Finsupp.single v0 (j * p ^ m) :=
      (tsub_add_cancel_of_le hle).symm
    have hidx := index_add_single (p := p) (Γ := Γ) J' (j * p ^ m)
    rw [← h_period_domain_exists] at hidx
    have pm_intertwining : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    have h2 : j * p ^ m ≤ j * p ^ m * Γ := Nat.le_mul_of_pos_right _ hΓ
    have h5 : p ^ m ≤ j * p ^ m := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj0)
    have h3 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
    have j_le_theta : j ≤ θ := by
      by_contra h
      rw [not_le] at h
      have h1 : (θ + 1) * p ^ m ≤ j * p ^ m := Nat.mul_le_mul_right _ h
      omega
    have low_bound_apply : index p m Γ J' < θ * p ^ m := by omega
    have h_deg := ideal_restriction_norm_bound J' low_bound_apply
    have h_coeff_in_submodule : s * ((F.coeff j : S) * r ^ j) ∈ witt_vector_weight_submodule p K (m + 1) w b := by
      have hF' := integers_in_valuation_set sl_condition (K := K) m w (F.coeff j)
      have := hmul _ _ _ _ hF' (hsr j j_le_theta)
      rw [zero_add] at this
      convert this using 1; ring
    have hpr : P.coeff J' * (s * ((F.coeff j : S) * r ^ j)) ∈
        𝔅 * witt_vector_weight_submodule p K (m + 1) w a * witt_vector_weight_submodule p K (m + 1) w b := Submodule.mul_mem_mul h_deg h_coeff_in_submodule
    refine (mul_le_mul' le_rfl (Submodule.mul_le.mpr fun x hx y hy => hmul _ _ _ _ hx hy)) ?_
    rw [mul_comm (s * _), ← mul_assoc 𝔅]
    exact hpr
  · exact Submodule.zero_mem _

theorem coeff_membership_witt_submodule {p : ℕ} [Fact p.Prime] {m b δ D k θ : ℕ}
    {K S ι κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι]
    (hδ : δ = 0 ∨ δ = 1)
    (R : computable_with_exp_bound K fun _ : Option ι ⊕ ι => m + 1) (h_intro_var_25 : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Option ι ⊕ ι => m + 1) K 1 k)
    (u : WittVector p S) (u' t : tree_lift_data p ι S) (y : Option ι × κ → WittVector p S)
    (J : grid_index_type fun _ : Option ι => m + 1) (left_kernel_of_one_minus_eps : monomial_p_weight p J < (θ + 1) * p ^ m) :
    (product_times_evaluation p m b δ D R u u' fun l => (t l).coeff 0).coeff J ∈
      witt_vector_weight_submodule p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
          (k + θ + 1 : ℕ) := by
  classical
  set flat_case_split : (Option ι ⊕ ι) ⊕ Option ι × κ → WittVector p S :=
    Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y with weighted_monomial_function
  set φ := ev K (fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) flat_case_split with hφ
  set U := witt_poly_extended_index p m K ι κ with hU
  have total_coeff_degree := coeff_membership_in_restricted (κ := κ) b δ D k θ hδ R h_intro_var_25 J left_kernel_of_one_minus_eps
  have hX : ∀ v : (Option ι ⊕ ι) ⊕ Option ι × κ, ∀ j (hj : j < m + 1),
      φ (X (σ := tree_node_tree_pullback_submodule fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) ⟨(v, j), hj⟩) =
        (flat_case_split v).coeff j := by
    intro v j hj
    rw [hφ]
    unfold ev
    erw [aeval_X]
  have hE : ∀ v, witt_vector_truncation_agreement_core_diophantine_approximation (m + 1) (WittVector.map (φ : _ →+* S) (U v)) (flat_case_split v) := by
    intro v j hj
    rw [WittVector.map_coeff]
    simp only [hU, witt_poly_extended_index, teichm_ller_lift, WittVector.coeff_mk, dite_eq_left hj]
    exact hX v j hj
  have height_of_finite_family_nonneg : (φ : _ →+* S) ∘ (fun l => (U (.inl (.inr l))).coeff 0) = fun l => (t l).coeff 0 :=
    funext fun l => by
      have := hE (.inl (.inr l)) 0 (Nat.succ_pos m)
      rw [WittVector.map_coeff] at this
      exact this
  have hW : MvPolynomial.map (φ : _ →+* S) (product_times_evaluation p m b δ D R (U (.inl (.inl none)))
      (fun l => U (.inl (.inl (some l)))) (fun l => (U (.inl (.inr l))).coeff 0)) =
      product_times_evaluation p m b δ D R u u' fun l => (t l).coeff 0 := by
    unfold product_times_evaluation
    rw [map_mul]
    congr 1
    · simp [map_prod, map_pow, map_add, map_one, variable_X_at_index, map_X]
    · have h1 := weighted_degree_ideal.ev_witt_map_commutes
          (MvPolynomial.mapAlgHom (σ := tree_node_tree_pullback_submodule fun _ : Option ι => m + 1) φ)
        (teichmuller_lift_polynomial p m b δ (U (.inl (.inl none))) (fun l => U (.inl (.inl (some l))))
          (fun l => (U (.inl (.inr l))).coeff 0)) R
      have is_unit_preserved_under_ring_map : (MvPolynomial.mapAlgHom (σ := tree_node_tree_pullback_submodule fun _ : Option ι => m + 1) φ).toRingHom =
          MvPolynomial.map (φ : _ →+* S) := RingHom.ext fun P => by simp
      rw [is_unit_preserved_under_ring_map, teichmuller_poly_map_compat, height_of_finite_family_nonneg] at h1
      rw [MvPolynomial.mapAlgHom_apply] at h1
      rw [h1]
      exact ev_congruence_mod_ideal m b δ (hE _) (fun l => hE _) _ R
  rw [← hW, coeff_map]
  exact Submodule.mem_map_of_mem total_coeff_degree

end witt_frobenius_filtration

end bounded_height_framework.witt_vector_valuation_filtration
