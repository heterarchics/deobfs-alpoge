import Proofs.hensel_lift_transcendence_3
import Proofs.coeff_norm_submultiplicative

section

open scoped BigOperators
noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
open MvPolynomial

namespace power_series_coeff_one

theorem witt_mul_coeff_one_char_p (f g : PowerSeries ℚ) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.constantCoeff f * PowerSeries.coeff 1 g + PowerSeries.coeff 1 f *
          PowerSeries.constantCoeff g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem coeff_one_pow_power_series_coeff_one_2 (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff 1 (f ^ n) = n * PowerSeries.constantCoeff f ^ (n - 1) * PowerSeries.coeff
        1 f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, witt_mul_coeff_one_char_p, ih, map_pow]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

theorem constantCoeff_aeval_commutes {σ : Type} (z : σ → PowerSeries ℚ) (Q : MvPolynomial σ ℤ) :
    PowerSeries.constantCoeff (aeval z Q) = aeval (fun l => PowerSeries.constantCoeff (z l)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C k => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem coeff_one_aeval_mvpolynomial {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → PowerSeries ℚ)
    (Q : MvPolynomial σ ℤ) :
    PowerSeries.coeff 1 (aeval z Q) =
      ∑ l, aeval (fun l => PowerSeries.constantCoeff (z l)) (pderiv l Q) * PowerSeries.coeff 1
          (z l) := by
  induction Q using MvPolynomial.induction_on with
  | C k =>
    have hk : (algebraMap ℤ (PowerSeries ℚ)) k = PowerSeries.C (k : ℚ) := by simp
    rw [aeval_C, hk, PowerSeries.coeff_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, aeval_X, witt_mul_coeff_one_char_p, hp, constantCoeff_aeval_commutes]
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, apply_ite (aeval _), ite_mul]
    exact Finset.sum_congr rfl fun x _ => by ring

theorem coeff_one_eval2_composition {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → PowerSeries ℚ)
    (p : Polynomial (MvPolynomial σ ℤ)) (η : PowerSeries ℚ) :
    PowerSeries.coeff 1 (p.eval₂ (aeval z).toRingHom η) =
      p.sum (fun k e => PowerSeries.coeff 1 (aeval z e) * PowerSeries.constantCoeff η ^ k) +
        p.derivative.eval₂ (aeval fun l => PowerSeries.constantCoeff (z l)).toRingHom
          (PowerSeries.constantCoeff η) * PowerSeries.coeff 1 η := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.sum_add_index _ _ _ (by simp)
      (by intros; simp [add_mul]), Polynomial.derivative_add, Polynomial.eval₂_add]
    ring
  | monomial n e =>
    rw [Polynomial.eval₂_monomial, Polynomial.sum_monomial_index _ _ (by simp),
        Polynomial.derivative_monomial,
      Polynomial.eval₂_monomial, witt_mul_coeff_one_char_p, coeff_one_pow_power_series_coeff_one_2]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast, map_pow,
        constantCoeff_aeval_commutes]
    ring

theorem nonvanishing_coeff_at_zero_root (Q : Polynomial (PowerSeries ℚ)) (hQ : Q ≠ 0)
    (π : PowerSeries ℚ)
    (hπ : π ≠ 0) (pi_ne_zero_2 : PowerSeries.constantCoeff π = 0) (h : Q.eval π = 0) :
    ∃ k, Q.coeff k ≠ 0 ∧ PowerSeries.constantCoeff (Q.coeff k) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, k = Q.natTrailingDegree := ⟨_, rfl⟩
  refine ⟨k, ?_, ?_⟩
  · exact hk ▸ mt Polynomial.trailingCoeff_eq_zero.mp hQ
  obtain ⟨Q', hQ'⟩ : Polynomial.X ^ k ∣ Q :=
    Polynomial.X_pow_dvd_iff.mpr fun _ hd =>
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hk ▸ hd)
  have hcoeff : Q.coeff k = Q'.coeff 0 := by
    rw [hQ', Polynomial.coeff_X_pow_mul']
    simp
  have bounded_integral_power_and_root : Q'.eval π = 0 := by
    rw [hQ', Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hπ)
  have hcc : PowerSeries.constantCoeff (Q'.eval π) = 0 := by rw [bounded_integral_power_and_root, map_zero]
  rw [← Polynomial.eval₂_hom, pi_ne_zero_2, Polynomial.eval₂_at_zero] at hcc
  rw [hcoeff]
  exact hcc

variable {X b s r d : ℕ} {a : Fin d → ℚ}

theorem coeff_int_mul_smul (n : ℕ) (k : ℤ) (f : PowerSeries ℚ) :
    PowerSeries.coeff n (algebraMap ℤ (PowerSeries ℚ) k * f) = k * PowerSeries.coeff n f := by
  rw [show algebraMap ℤ (PowerSeries ℚ) k = PowerSeries.C (k : ℚ) by simp, PowerSeries.coeff_C_mul]

def span_single (S : number_field_height_closure.galois_descent_data_galois_descent_heights X b s r a) (e : Fin s → ℚ) (j : Fin s) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then S.restrict_evaluation_to_finset j else if n = 1 then e j else 0

theorem truncated_series_constant_coeff (S : number_field_height_closure.galois_descent_data_galois_descent_heights X b s r a) (e : Fin s → ℚ) (j : Fin s) :
    PowerSeries.constantCoeff (span_single S e j) = S.restrict_evaluation_to_finset j := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, span_single, PowerSeries.coeff_mk]
  simp

theorem truncated_series_coeff_one (S : number_field_height_closure.galois_descent_data_galois_descent_heights X b s r a) (e : Fin s → ℚ) (j : Fin s) :
    PowerSeries.coeff 1 (span_single S e j) = e j := by
  simp [span_single, PowerSeries.coeff_mk]

def submodule_x (S : number_field_height_closure.galois_descent_data_galois_descent_heights X b s r a) (l : Fin d) : MvPolynomial (Fin s ⊕ Fin r) ℤ :=
  ∑ j, C (S.right l (.inl j) * S.scale) * MvPolynomial.X (.inl j) + ∑ i,
      C (S.right l (.inr i)) * MvPolynomial.X (.inr i)

theorem coeff_linear_form_aeval (S : number_field_height_closure.galois_descent_data_galois_descent_heights X b s r a) (z : Fin s ⊕ Fin r → PowerSeries ℚ) (l :
    Fin d)
    (n : ℕ) :
    PowerSeries.coeff n (aeval z (submodule_x S l)) =
      ∑ j, (S.right l (.inl j) * S.scale : ℚ) * PowerSeries.coeff n (z (.inl j)) +
        ∑ i, (S.right l (.inr i) : ℚ) * PowerSeries.coeff n (z (.inr i)) := by
  simp only [submodule_x, map_add, map_sum, map_mul, aeval_X, aeval_C]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
  · rw [← map_mul, coeff_int_mul_smul]
    push_cast
    ring
  · rw [coeff_int_mul_smul]

theorem left_right_inverse_hensel_lift_main_2 (S : number_field_height_closure.galois_descent_data_galois_descent_heights X b s r a) (l : Fin d) :
    ∑ m, (S.right l m : ℚ) * ∑ k, (S.left m k : ℚ) * a k = a l := by
  have h := congrFun (congrFun S.inv.2.1 l)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hk : ∀ k, ∑ m, (S.right l m : ℚ) * ((S.left m k : ℚ) * a k) =
      (if l = k then 1 else 0) * a k := by
    intro k
    have hk := h k
    rw [Matrix.mul_apply, Matrix.one_apply] at hk
    have hq := congrArg (fun x : ℤ => (x : ℚ)) hk
    push_cast at hq
    rw [← hq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  simp [hk]

theorem linear_form_degree_bound_power_series_coeff_one_2 (S : number_field_height_closure.galois_descent_data_galois_descent_heights X b s r a) (hX : 2 ≤ X) (hsr : s + r = d) (hdb : d ≤ b) (l :
    Fin d) :
    (submodule_x S l).totalDegree ≤ 1 ∧ multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (submodule_x S l) ≤ X ^ (3 * b) := by
  have hX1 : 1 ≤ X := by omega
  have h_diff_at_zero : d ≤ X ^ b := hdb.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hX b))
  have log_height_bound : ∀ (k : ℤ) (v : Fin s ⊕ Fin r),
      (C k * MvPolynomial.X v : MvPolynomial (Fin s ⊕ Fin r) ℤ).totalDegree ≤ 1 ∧
          multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (C k * MvPolynomial.X v : MvPolynomial (Fin s ⊕ Fin r) ℤ) = k.natAbs := by
    intro k v
    refine ⟨(totalDegree_mul _ _).trans ?_, ?_⟩
    · rw [totalDegree_C, totalDegree_X]
    · rw [C_mul_X_eq_monomial, height_bound_framework_3.coefficient_norm.coeff_nat_abs_norm.coeff_nat_abs_monomial]
  constructor
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ _ => (log_height_bound _ _).1)
  · have hpos : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
    unfold submodule_x
    refine (height_bound_framework_3.coefficient_norm.coeff_nat_abs_norm.coeff_nat_abs_add_le _ _).trans
      ((add_le_add (height_bound_framework_3.coefficient_norm.coeff_nat_abs_norm.coeff_nat_abs_finset_sum_le _ _)
          (height_bound_framework_3.coefficient_norm.coeff_nat_abs_norm.coeff_nat_abs_finset_sum_le _ _)).trans ?_)
    refine (add_le_add (Finset.sum_le_sum fun j _ => (?_ : _ ≤ X ^ b * X ^ b))
      (Finset.sum_le_sum fun i _ => (?_ : _ ≤ X ^ b * X ^ b))).trans ?_
    · rw [(log_height_bound _ _).2, Int.natAbs_mul]
      exact Nat.mul_le_mul (S.inv.2.2.2 l _) S.scale_nonzero_bound.2
    · rw [(log_height_bound _ _).2]
      exact (S.inv.2.2.2 l _).trans (Nat.le_mul_of_pos_right _ hpos)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      calc s * (X ^ b * X ^ b) + r * (X ^ b * X ^ b) = d * (X ^ b * X ^ b) := by rw [← hsr, add_mul]
        _ ≤ X ^ b * (X ^ b * X ^ b) := Nat.mul_le_mul_right _ h_diff_at_zero
        _ = X ^ (3 * b) := by ring

def lift (S : number_field_height_closure.galois_descent_data_galois_descent_heights X b s r a) (c : ℕ) (ξ : MvPolynomial (Fin d) ℤ) :
    MvPolynomial (Fin s ⊕ Fin r) ℤ :=
  ∑ m ∈ ξ.support, C (ξ.coeff m * S.scale ^ (c - m.sum fun _ e => e)) * ∏ l ∈ m.support,
      submodule_x S l ^ m l

theorem lift_aeval_identity (S : number_field_height_closure.galois_descent_data_galois_descent_heights X b s r a) {c : ℕ} {ξ : MvPolynomial (Fin d) ℤ}
    (hξ : ξ.totalDegree ≤ c)
    (z : Fin s ⊕ Fin r → PowerSeries ℚ) (γ : Fin d → PowerSeries ℚ)
    (hγ : ∀ l, aeval z (submodule_x S l) = S.scale * γ l) :
    aeval z (lift S c ξ) = (S.scale : PowerSeries ℚ) ^ c * aeval γ ξ := by
  rw [lift, aeval_def γ, eval₂_eq, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have total_coeff_degree : (m.sum fun _ e => e) ≤ c := (le_totalDegree hm).trans hξ
  have house_pow_le_pow_house : (S.scale : PowerSeries ℚ) ^ (c - m.sum fun _ e => e) *
      (S.scale : PowerSeries ℚ) ^ (∑ l ∈ m.support, m l) = (S.scale : PowerSeries ℚ) ^ c := by
    rw [← pow_add]
    exact congrArg _ (Nat.sub_add_cancel total_coeff_degree)
  simp only [map_mul, map_prod, map_pow, map_intCast, hγ, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, eq_intCast]
  rw [← house_pow_le_pow_house]
  ring

theorem lift_height_bound_power_series_coeff_one_2 (S : number_field_height_closure.galois_descent_data_galois_descent_heights X b s r a) (hX : 2 ≤ X) (hsr : s + r = d) (hdb : d ≤ b) {c :
    ℕ}
    {ξ : MvPolynomial (Fin d) ℤ} (hξ : number_field_height_closure.size_constraints 2 c ξ) : number_field_height_closure.size_constraints X (c + 4 * b * c +
        b) (lift S c ξ) := by
  have hX1 : 1 ≤ X := by omega
  have total_coeff_degree : ∀ m ∈ ξ.support, ∑ l ∈ m.support, m l ≤ c :=
      fun m hm => (le_totalDegree hm).trans hξ.1
  constructor
  · refine (totalDegree_finsetSum _ _).trans
        (Finset.sup_le fun m hm => (totalDegree_mul _ _).trans ?_)
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans
        (le_trans ?_ (Nat.le_add_right_of_le (Nat.le_add_right _ _)))
    refine (Finset.sum_le_sum fun l _ => (totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ (linear_form_degree_bound_power_series_coeff_one_2 S hX hsr hdb l).1)).trans ?_
    simpa using total_coeff_degree m hm
  · calc multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (lift S c ξ)
        ≤ ∑ m ∈ ξ.support, (ξ.coeff m).natAbs * (X ^ (b * c) * X ^ (3 * b * c)) := by
          refine (height_bound_framework_3.coefficient_norm.coeff_nat_abs_norm.coeff_nat_abs_finset_sum_le _ _).trans
              (Finset.sum_le_sum fun m hm => ?_)
          refine (height_bound_framework_3.coefficient_norm.coeff_nat_abs_norm.coeff_nat_abs_mul_le _ _).trans ?_
          rw [C_apply, height_bound_framework_3.coefficient_norm.coeff_nat_abs_norm.coeff_nat_abs_monomial, Int.natAbs_mul,
              Int.natAbs_pow, mul_assoc]
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
          · calc S.scale.natAbs ^ (c - m.sum fun _ e => e) ≤ (X ^ b) ^ c :=
                  (Nat.pow_le_pow_left S.scale_nonzero_bound.2 _).trans
                    (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (Nat.sub_le _ _))
              _ = X ^ (b * c) := (pow_mul _ _ _).symm
          · refine (height_bound_framework_3.coefficient_norm.coeff_nat_abs_norm.coeff_nat_abs_finset_prod_le _ _).trans ?_
            calc ∏ l ∈ m.support, multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (submodule_x S l ^ m l) ≤ ∏ l ∈ m.support, X ^ (3 * b * m
                  l) :=
                  Finset.prod_le_prod
                      fun l _ => (height_bound_framework_3.coefficient_norm.coeff_nat_abs_norm.coeff_nat_abs_pow_le _
                          _).trans
                    ((Nat.pow_le_pow_left (linear_form_degree_bound_power_series_coeff_one_2 S hX hsr hdb l).2 _).trans
                        (pow_mul _ _ _).symm.le)
              _ = X ^ (3 * b * ∑ l ∈ m.support, m l) := by
                  rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
              _ ≤ X ^ (3 * b * c) := Nat.pow_le_pow_right hX1 (Nat.mul_le_mul_left _ (total_coeff_degree m hm))
      _ = multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height ξ * (X ^ (b * c) * X ^ (3 * b * c)) := by rw [← Finset.sum_mul]; rfl
      _ ≤ X ^ c * (X ^ (b * c) * X ^ (3 * b * c)) :=
          Nat.mul_le_mul_right _ (hξ.2.trans (Nat.pow_le_pow_left hX c))
      _ ≤ X ^ (c + 4 * b * c + b) := by
          rw [← pow_add, ← pow_add]
          exact Nat.pow_le_pow_right hX1 (by nlinarith)

theorem bounded_poly_degree_monotone_in_bound {σ : Type} {Y b b' : ℕ} (hY : 1 ≤ Y) (h : b ≤ b') {P : MvPolynomial σ ℤ}
    (hP : number_field_height_closure.size_constraints Y b P) :
    number_field_height_closure.size_constraints Y b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hY h)⟩

theorem eqn_coeff_one_equals_weighted_sum (S : number_field_height_closure.galois_descent_data_galois_descent_heights X b s r a) (w : Fin s → Fin r → ℚ) (group_action_jet_smoothness : partial_derivative_expansion S w)
    (e : Fin s → ℚ)
    (i : Fin r) {η : PowerSeries ℚ} (hη : (S.eqn i).eval₂ (aeval (span_single S e)).toRingHom η = 0)
    (h_coeff_eq : PowerSeries.constantCoeff η = scaled_left_sum S i) :
    PowerSeries.coeff 1 η = ∑ j, e j * w j i := by
  have h1 := congrArg (PowerSeries.coeff 1) hη
  rw [coeff_one_eval2_composition, map_zero, h_coeff_eq] at h1
  simp only [truncated_series_constant_coeff, coeff_one_aeval_mvpolynomial, truncated_series_coeff_one] at h1
  obtain ⟨hD, hw⟩ := group_action_jet_smoothness i
  set D := (S.eqn i).derivative.eval₂ (aeval S.restrict_evaluation_to_finset).toRingHom (scaled_left_sum S i) with hd_def
  have hsum : (S.eqn i).sum (fun k P => (∑ j, aeval S.restrict_evaluation_to_finset (pderiv j P) * e j) * scaled_left_sum S
      i ^ k) = -(D * ∑ j, e j * w j i) := by
    have hswap : (S.eqn i).sum (fun k P =>
        (∑ j, aeval S.restrict_evaluation_to_finset (pderiv j P) * e j) * scaled_left_sum S i ^ k) = ∑ j,
            e j * (S.eqn i).sum (fun k P => aeval S.restrict_evaluation_to_finset (pderiv j P) * scaled_left_sum S i ^ k) := by
      simp only [Polynomial.sum_def, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hswap, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by linear_combination e j * hw j
  rw [hsum] at h1
  have house_zero_eq_zero_house_function_and_theta_polynomials : D * (PowerSeries.coeff 1 η - ∑ j, e j * w j i) = 0 := by linear_combination h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp house_zero_eq_zero_house_function_and_theta_polynomials).resolve_left hD)

end power_series_coeff_one

open power_series_coeff_one in
theorem eqn_coeff_one_restated : power_series_coeff_one := by
  intro bounded_integral_power_and_root complex_sign_to_zmod2 X b c s r d N a S w ξ hX hsr hdb group_action_jet_smoothness hξ
  by_cases hrel : number_field_height_closure.exists_bounded_vanishing_polynomial_algebraic_height_bounds_5 X ((4 * (c + 1) * (b + 1)) ^ 16 ^ (d + 1)) S.restrict_evaluation_to_finset
  · exact Or.inl hrel
  refine Or.inr fun e => ?_
  have hX1 : 1 ≤ X := by omega
  have hlift : ∀ i, ∃ η : PowerSeries ℚ, (S.eqn i).eval₂ (aeval (span_single S e)).toRingHom η = 0 ∧
      PowerSeries.constantCoeff η = scaled_left_sum S i := by
    intro i
    have is_unit_preserved_under_ring_map : ((S.eqn i).map (aeval (span_single S e)).toRingHom).map PowerSeries.constantCoeff =
        (S.eqn i).map (aeval S.restrict_evaluation_to_finset).toRingHom := by
      rw [Polynomial.map_map]
      congr 1
      exact MvPolynomial.ringHom_ext (fun k => by simp) (fun j => by simp [truncated_series_constant_coeff])
    obtain ⟨η, h0, hc⟩ := bounded_integral_power_and_root ℚ ((S.eqn i).map (aeval (span_single S e)).toRingHom) (scaled_left_sum S i)
      (by rw [is_unit_preserved_under_ring_map, Polynomial.eval_map]; exact (S.monic_height_bound i).2.2)
      (by rw [is_unit_preserved_under_ring_map, Polynomial.derivative_map, Polynomial.eval_map]; exact (group_action_jet_smoothness i).1)
    exact ⟨η, by rwa [Polynomial.eval_map] at h0, hc⟩
  choose η hη h_coeff_eq using hlift
  have eta_le_one : ∀ i, PowerSeries.coeff 1 (η i) = ∑ j, e j * w j i :=
      fun i => eqn_coeff_one_equals_weighted_sum S w group_action_jet_smoothness e i (hη i) (h_coeff_eq i)
  set z : Fin s ⊕ Fin r → PowerSeries ℚ := Sum.elim (span_single S e) η with hz
  set γ : Fin d → PowerSeries ℚ := fun l =>
      PowerSeries.C ((S.scale : ℚ)⁻¹) * aeval z (submodule_x S l) with hγ
  have homogeneous_scaling_identity : (S.scale : ℚ) ≠ 0 := Int.cast_ne_zero.mpr S.scale_nonzero_bound.1
  have h_scale_eq_const : (S.scale : PowerSeries ℚ) = PowerSeries.C (S.scale : ℚ) := by simp
  have group_convolution_form : ∀ l, aeval z (submodule_x S l) = (S.scale : PowerSeries ℚ) * γ l := by
    intro l
    simp only [hγ, ← mul_assoc]
    rw [h_scale_eq_const, ← map_mul, mul_inv_cancel₀ homogeneous_scaling_identity, map_one, one_mul]
  have hcoeff : ∀ n l, PowerSeries.coeff n (γ l) =
      (S.scale : ℚ)⁻¹ * PowerSeries.coeff n (aeval z (submodule_x S l)) :=
    fun n l => PowerSeries.coeff_C_mul _ _ _
  have h_diag_bound : ∀ l, PowerSeries.coeff 0 (γ l) = a l := by
    intro l
    rw [hcoeff, coeff_linear_form_aeval]
    simp only [hz, Sum.elim_inl, Sum.elim_inr, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      truncated_series_constant_coeff, h_coeff_eq, scaled_left_sum, number_field_height_closure.galois_descent_data_galois_descent_heights.restrict_evaluation_to_finset]
    rw [← left_right_inverse_hensel_lift_main_2 S l, Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> field_simp
  have h_gamma_bound_4 : ∀ l, PowerSeries.coeff 1 (γ l) = ∑ j, e j * Matrix.of (right_coefficient_correction S w) j l := by
    intro l
    rw [hcoeff, coeff_linear_form_aeval]
    simp only [hz, Sum.elim_inl, Sum.elim_inr, truncated_series_coeff_one, eta_le_one, Matrix.of_apply, right_coefficient_correction]
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by field_simp
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by field_simp
  refine ⟨γ, fun l => ⟨h_diag_bound l, h_gamma_bound_4 l⟩, fun j hj => ?_⟩
  by_contra kernel_nonzero
  have hG : ∀ i, (S.eqn i).Monic ∧ number_field_height_closure.poly_of_mv_poly_bounded_algebraic_height_bounds_5 X (c + 4 * b * c + b) (S.eqn i) := fun i =>
    ⟨(S.monic_height_bound i).1, (S.monic_height_bound i).2.1.1.trans (by omega),
      fun k => bounded_poly_degree_monotone_in_bound hX1 (by omega) ((S.monic_height_bound i).2.1.2 k)⟩
  obtain ⟨R, quadratic_fourier_bound, hRs, hR⟩ := complex_sign_to_zmod2 X (c + 4 * b * c + b) s r S.eqn (lift S c (ξ j)) hX hG
    (power_series_coeff_one.lift_height_bound_power_series_coeff_one_2 S hX hsr hdb (hξ j))
  have hπ : aeval z (lift S c (ξ j)) = (S.scale : PowerSeries ℚ) ^ c * aeval γ (ξ j) :=
    lift_aeval_identity S (hξ j).1 z γ group_convolution_form
  have h_scale_ne_zero : (S.scale : PowerSeries ℚ) ≠ 0 := by
    rw [h_scale_eq_const]
    exact fun h => homogeneous_scaling_identity (by simpa using congrArg PowerSeries.constantCoeff h)
  have aeval_ne_zero : aeval z (lift S c (ξ j)) ≠ 0 := by
    rw [hπ]
    exact mul_ne_zero (pow_ne_zero _ h_scale_ne_zero) kernel_nonzero
  have pi_ne_zero_2 : PowerSeries.constantCoeff (aeval z (lift S c (ξ j))) = 0 := by
    have ha : (fun l => PowerSeries.constantCoeff (γ l)) = a :=
      funext fun l => by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h_diag_bound]
    rw [hπ, map_mul, constantCoeff_aeval_commutes, ha, hj, mul_zero]
  obtain ⟨k, hk, transition_matrix_existence⟩ := nonvanishing_coeff_at_zero_root (R.map (aeval (span_single S e)).toRingHom)
    (quadratic_fourier_bound.map _).ne_zero _ aeval_ne_zero pi_ne_zero_2 (by
      rw [Polynomial.eval_map]
      convert hR (PowerSeries ℚ) (span_single S e) η (by convert hη; exact Subsingleton.elim _ _) <;>
        exact Subsingleton.elim _ _)
  rw [Polynomial.coeff_map] at hk transition_matrix_existence
  refine hrel ⟨R.coeff k, fun h0 => hk (by rw [h0, map_zero]), bounded_poly_degree_monotone_in_bound hX1 ?_ (hRs.2 k), ?_⟩
  · have hrd : r + 1 ≤ d + 1 := by omega
    have hbase : c + 4 * b * c + b + 2 ≤ 4 * (c + 1) * (b + 1) := by nlinarith
    exact (Nat.pow_le_pow_left hbase _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by norm_num) hrd))
  · have hcc := constantCoeff_aeval_commutes (span_single S e) (R.coeff k)
    simp only [truncated_series_constant_coeff] at hcc
    rw [← hcc]
    exact transition_matrix_existence

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
