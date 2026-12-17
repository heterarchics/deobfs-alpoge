module
public import Proofs.coeff_abs_sum_bounds_2
public import Proofs.polynomial_height_bound_2
public import Proofs.poly_weight_subadditivity
public import Proofs.poly_norm_valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.coefficientwise_boundedness
open Polynomial bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.field_extension_data (sum_abs_coeffs_bounded_complexity_framework polynomial_height_multiplicativity_bound multivariate_polynomial_weight_subadditivity)

variable {σ : Type}

def field_extension_data (d b : ℕ) (F : (MvPolynomial σ ℤ)[X]) : Prop := F.natDegree ≤ d ∧ ∀ k, bounded_height_number_field_structure b (F.coeff k)

theorem coeff_bound_monotone_coefficientwise_boundedness {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure b P) (hb : b ≤ b') : bounded_height_number_field_structure b' P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right (by norm_num) hb)⟩

theorem coeff_bound_zero_coefficientwise_boundedness (b : ℕ) : bounded_height_number_field_structure b (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem coeff_bound_add_coefficientwise_boundedness {b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure b P) (hQ : bounded_height_number_field_structure b Q) :
    bounded_height_number_field_structure (b + 1) (P + Q) := by
  refine ⟨(MvPolynomial.totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ _)) (hQ.1.trans (Nat.le_succ _))),
    ?_⟩
  have h := multivariate_polynomial_weight_subadditivity P Q
  have hP2 : sum_abs_coeffs_bounded_complexity_framework P ≤ 2 ^ b := hP.2
  have card_lower_bound_3 : sum_abs_coeffs_bounded_complexity_framework Q ≤ 2 ^ b := hQ.2
  show sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ 2 ^ (b + 1)
  rw [pow_succ]
  omega

theorem coeff_bound_neg_coefficientwise_boundedness {b : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure b P) : bounded_height_number_field_structure b (-P) := by
  refine ⟨by rw [MvPolynomial.totalDegree_neg]; exact hP.1, ?_⟩
  simpa [MvPolynomial.support_neg] using hP.2

theorem coeff_bound_sub_coefficientwise_boundedness {b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure b P) (hQ : bounded_height_number_field_structure b Q) :
    bounded_height_number_field_structure (b + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact coeff_bound_add_coefficientwise_boundedness hP (coeff_bound_neg_coefficientwise_boundedness hQ)

theorem coeff_bound_mul_coefficientwise_boundedness {b b' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure b P) (hQ : bounded_height_number_field_structure b' Q) :
    bounded_height_number_field_structure (b + b') (P * Q) :=
  bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.field_extension_data.prod_predicate_from_mul.valuation_mul_ball_containment_transcendence polynomial_height_multiplicativity_bound hP hQ

theorem coeff_bound_finset_sum_coefficientwise_boundedness {ι : Type} (s : Finset ι) {b : ℕ} (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, bounded_height_number_field_structure b (f i)) :
    bounded_height_number_field_structure (b + s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeff_bound_zero_coefficientwise_boundedness b
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ← add_assoc]
    have h1 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h2 := coeff_bound_monotone_coefficientwise_boundedness (hf a (Finset.mem_insert_self a s)) (Nat.le_add_right b s.card)
    exact coeff_bound_add_coefficientwise_boundedness h2 h1

theorem monotone_in_L {d d' b b' : ℕ} {F : (MvPolynomial σ ℤ)[X]} (h : field_extension_data d b F) (hd : d ≤ d') (hb : b ≤ b') :
    field_extension_data d' b' F := ⟨h.1.trans hd, fun k => coeff_bound_monotone_coefficientwise_boundedness (h.2 k) hb⟩

theorem coeff_bound_const_poly {b : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure b P) : field_extension_data 0 b (C P) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact hP
  · exact coeff_bound_zero_coefficientwise_boundedness b

theorem coeff_bound_X (b : ℕ) : field_extension_data 1 b (X : (MvPolynomial σ ℤ)[X]) := by
  refine ⟨natDegree_X_le, fun k => ?_⟩
  rw [coeff_X]
  split_ifs
  · exact ⟨by simp, by simpa using Nat.one_le_two_pow⟩
  · exact coeff_bound_zero_coefficientwise_boundedness b

theorem poly_degree_coeff_bound_add {d b : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : field_extension_data d b F) (hG : field_extension_data d b G) :
    field_extension_data d (b + 1) (F + G) :=
  ⟨(natDegree_add_le F G).trans (max_le hF.1 hG.1), fun k => by rw [coeff_add]; exact coeff_bound_add_coefficientwise_boundedness (hF.2 k) (hG.2 k)⟩

theorem valuation_of_neg {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : field_extension_data d b F) : field_extension_data d b (-F) :=
  ⟨by rw [natDegree_neg]; exact hF.1, fun k => by rw [coeff_neg]; exact coeff_bound_neg_coefficientwise_boundedness (hF.2 k)⟩

theorem poly_degree_coeff_bound_sub {d b : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : field_extension_data d b F) (hG : field_extension_data d b G) :
    field_extension_data d (b + 1) (F - G) := by
  rw [sub_eq_add_neg]
  exact poly_degree_coeff_bound_add hF (valuation_of_neg hG)

theorem poly_degree_coeff_bound_finset_sum {ι : Type} (s : Finset ι) {d b : ℕ} (f : ι → (MvPolynomial σ ℤ)[X])
    (hf : ∀ i ∈ s, field_extension_data d b (f i)) : field_extension_data d (b + s.card) (∑ i ∈ s, f i) := by
  refine ⟨natDegree_sum_le_of_forall_le s f fun i hi => (hf i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  exact coeff_bound_finset_sum_coefficientwise_boundedness s _ fun i hi => (hf i hi).2 k

theorem poly_degree_coeff_bound_mul {d d' b b' : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : field_extension_data d b F) (hG : field_extension_data d' b' G) :
    field_extension_data (d + d') (b + b' + (d + 1)) (F * G) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hF.1 hG.1), fun k => ?_⟩
  rw [coeff_mul]
  have h : bounded_height_number_field_structure (b + b' + ((Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d)).card)
      (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d), F.coeff x.1 * G.coeff x.2) :=
    coeff_bound_finset_sum_coefficientwise_boundedness _ _ fun x _ => coeff_bound_mul_coefficientwise_boundedness (hF.2 _) (hG.2 _)
  have hsum : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, F.coeff x.1 * G.coeff x.2 =
      ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d), F.coeff x.1 * G.coeff x.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF.1 (not_le.mp hx)), zero_mul]
  rw [hsum]
  refine coeff_bound_monotone_coefficientwise_boundedness h (Nat.add_le_add_left ?_ _)
  calc ((Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d)).card
      ≤ (Finset.range (d + 1)).card := by
        refine Finset.card_le_card_of_injOn Prod.fst (fun x hx => ?_) (fun x hx y hy hxy => ?_)
        · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
          simp [Nat.lt_succ_of_le hx.2]
        · simp only [Finset.coe_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_ofPred_eq] at hx hy
          ext
          · exact hxy
          · omega
    _ = d + 1 := Finset.card_range _

theorem power_bound_preservation {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : field_extension_data d b F) (k : ℕ) :
    field_extension_data (k * d) (k * (b + (k + 1) * (d + 1))) (F ^ k) := by
  induction k with
  | zero =>
    simp only [zero_mul]
    refine ⟨by simp, fun j => ?_⟩
    rw [pow_zero, coeff_one]
    split_ifs
    · exact bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.field_extension_data.prod_predicate_from_mul.constant_one_genericity
    · exact coeff_bound_zero_coefficientwise_boundedness 0
  | succ k ih =>
    rw [pow_succ]
    refine monotone_in_L (poly_degree_coeff_bound_mul ih hF) (by ring_nf; omega) ?_
    nlinarith

theorem derivative_bound_preservation {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : field_extension_data d b F) :
    field_extension_data d (b + d) (derivative F) := by
  refine ⟨(natDegree_derivative_le F).trans ((Nat.sub_le _ _).trans hF.1), fun k => ?_⟩
  rw [coeff_derivative]
  by_cases hk : k + 1 ≤ d
  · have h := hF.2 (k + 1)
    refine ⟨?_, ?_⟩
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [show ((k : MvPolynomial σ ℤ) + 1) = MvPolynomial.C ((k : ℤ) + 1) by simp,
        MvPolynomial.totalDegree_C]
      have := h.1
      omega
    · rw [show F.coeff (k + 1) * ((k : MvPolynomial σ ℤ) + 1) = ((k : ℤ) + 1) • F.coeff (k + 1) by
        rw [zsmul_eq_mul]; push_cast; ring]
      have h2 : sum_abs_coeffs_bounded_complexity_framework (F.coeff (k + 1)) ≤ 2 ^ b := h.2
      show sum_abs_coeffs_bounded_complexity_framework (((k : ℤ) + 1) • F.coeff (k + 1)) ≤ 2 ^ (b + d)
      have hs : sum_abs_coeffs_bounded_complexity_framework (((k : ℤ) + 1) • F.coeff (k + 1)) ≤ (k + 1) * sum_abs_coeffs_bounded_complexity_framework (F.coeff (k + 1)) := by
        unfold sum_abs_coeffs_bounded_complexity_framework
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (MvPolynomial.support_smul) (fun _ _ _ => Nat.zero_le _)).trans
          (Finset.sum_le_sum fun a _ => ?_)
        rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      have transfer_prop_a : k + 1 ≤ 2 ^ d := hk.trans (Nat.lt_two_pow_self).le
      calc _ ≤ (k + 1) * sum_abs_coeffs_bounded_complexity_framework (F.coeff (k + 1)) := hs
        _ ≤ 2 ^ d * 2 ^ b := Nat.mul_le_mul transfer_prop_a h2
        _ = 2 ^ (b + d) := by rw [pow_add, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF.1 (by omega)), zero_mul]
    exact coeff_bound_zero_coefficientwise_boundedness _

theorem mod_by_monic_bound {g d D b : ℕ} {W F : (MvPolynomial σ ℤ)[X]} (hW : W.Monic) (hWs : field_extension_data d g W)
    (hF : field_extension_data D b F) : field_extension_data d (b + (g + 1) * D + (D + 2)) (F %ₘ W) := by
  classical
  have hsplit : F %ₘ W = ∑ k ∈ Finset.range (D + 1), C (F.coeff k) * (X ^ k %ₘ W) := by
    conv_lhs => rw [F.as_sum_range' (D + 1) (Nat.lt_succ_of_le hF.1)]
    rw [← modByMonicHom_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [modByMonicHom_apply, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul]
  rw [hsplit]
  have log_height_bound : ∀ k ∈ Finset.range (D + 1), field_extension_data d (b + (g + 1) * D + 1) (C (F.coeff k) * (X ^ k %ₘ W)) := by
    intro k hk
    have hk' : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine ⟨?_, fun j => ?_⟩
    · refine natDegree_C_mul_le _ _ |>.trans ?_
      by_cases implies_sum_bounds : W = 1
      · subst implies_sum_bounds; simp
      · exact (natDegree_modByMonic_le _ hW).trans hWs.1
    · rw [coeff_C_mul]
      have h1 := bounded_height_framework.V.algebraic_independence_bounding.has_nat_size.coefficient_divisibility_mod_remainder_instance σ g k W hW (fun i => hWs.2 i) j
      refine coeff_bound_monotone_coefficientwise_boundedness (coeff_bound_mul_coefficientwise_boundedness (hF.2 k) h1) ?_
      have : (g + 1) * k ≤ (g + 1) * D := Nat.mul_le_mul_left _ hk'
      omega
  have := poly_degree_coeff_bound_finset_sum _ _ log_height_bound
  rw [Finset.card_range] at this
  exact monotone_in_L this le_rfl (by omega)

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.coefficientwise_boundedness
