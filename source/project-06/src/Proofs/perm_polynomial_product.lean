module
public import Proofs.valuation_height_bounds_6
public import Proofs.elliptic_invariants_lattice
public import Proofs.eisenstein_power_series_2
import Proofs.qexpansion_algebra
import Proofs.power_series_multidiff

@[expose] public section

namespace valuation_height_bounds_3

open UpperHalfPlane

section matrix_row_operations_rref

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]

omit [DecidableEq ι] in
private lemma map_commutes_with_def {S : Type} [CommRing S] (φ : R →+* S)
    (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map φ (perm_polynomial_product_valuation_height_bounds_5_3 E y) = perm_polynomial_product_valuation_height_bounds_5_3 E (φ ∘ y) := by
  simp [perm_polynomial_product_valuation_height_bounds_5_3, map_prod, map_sub, map_sum, map_mul]

private lemma insert_perm_recurrence {E : Finset (Equiv.Perm ι)} {e : Equiv.Perm ι} (he : e ∉ E)
    (y : ι → R) : perm_polynomial_product_valuation_height_bounds_5_3 (insert e E) y =
      (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a))) *
        perm_polynomial_product_valuation_height_bounds_5_3 E y := by
  unfold perm_polynomial_product_valuation_height_bounds_5_3
  rw [Finset.prod_insert he]

private lemma coeff_linear_factor_product (y : ι → R) (e : Equiv.Perm ι)
    (Q : MvPolynomial (Option ι) R) (m : Option ι →₀ ℕ) :
    ((MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a))) * Q).coeff m =
      (if none ∈ m.support then Q.coeff (m - Finsupp.single none 1) else 0) -
        ∑ a, y (e a) * (if some a ∈ m.support then Q.coeff (m - Finsupp.single (some a) 1)
          else 0) := by
  rw [sub_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_X_mul', Finset.sum_mul,
    MvPolynomial.coeff_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm (MvPolynomial.X _) (MvPolynomial.C _), mul_assoc, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_X_mul']

private lemma coeff_vanishes_large_none_degree (E : Finset (Equiv.Perm ι)) (y : ι → R)
    (m : Option ι →₀ ℕ) (hm : E.card < m none) : (perm_polynomial_product_valuation_height_bounds_5_3 E y).coeff m = 0 := by
  induction E using Finset.induction_on generalizing m with
  | empty =>
    have hm0 : m ≠ 0 := fun h => by simp [h] at hm
    simp [perm_polynomial_product_valuation_height_bounds_5_3, MvPolynomial.coeff_one, Ne.symm hm0]
  | insert e s he ih =>
    rw [Finset.card_insert_of_notMem he] at hm
    rw [insert_perm_recurrence he, coeff_linear_factor_product]
    have h1 : (if none ∈ m.support then (perm_polynomial_product_valuation_height_bounds_5_3 s y).coeff (m - Finsupp.single none 1)
        else 0) = 0 := by
      split_ifs
      · exact ih _ (by simp; omega)
      · rfl
    rw [h1, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs
    · rw [ih _ (by simp; omega), mul_zero]
    · rw [mul_zero]

private lemma coeff_scaling_y (E : Finset (Equiv.Perm ι)) (t : R) (y : ι → R)
    (m : Option ι →₀ ℕ) :
    (perm_polynomial_product_valuation_height_bounds_5_3 E fun i => t * y i).coeff m =
      t ^ (E.card - m none) * (perm_polynomial_product_valuation_height_bounds_5_3 E y).coeff m := by
  induction E using Finset.induction_on generalizing m with
  | empty => simp [perm_polynomial_product_valuation_height_bounds_5_3]
  | insert e s he ih =>
    rw [Finset.card_insert_of_notMem he]
    have hL := coeff_linear_factor_product (fun i => t * y i) e (perm_polynomial_product_valuation_height_bounds_5_3 s fun i => t * y i) m
    rw [insert_perm_recurrence he, insert_perm_recurrence he, hL, coeff_linear_factor_product]
    have hA : (if none ∈ m.support then
          (perm_polynomial_product_valuation_height_bounds_5_3 s fun i => t * y i).coeff (m - Finsupp.single none 1) else 0) =
        t ^ (s.card + 1 - m none) * (if none ∈ m.support then
          (perm_polynomial_product_valuation_height_bounds_5_3 s y).coeff (m - Finsupp.single none 1) else 0) := by
      split_ifs with h
      · rw [ih]
        have hn : m none ≠ 0 := Finsupp.mem_support_iff.1 h
        have hδ : (m - Finsupp.single none 1 : Option ι →₀ ℕ) none = m none - 1 := by simp
        rw [hδ]
        by_cases hle : m none - 1 ≤ s.card
        · rw [show s.card - (m none - 1) = s.card + 1 - m none by omega]
        · rw [coeff_vanishes_large_none_degree s y _ (by rw [hδ]; omega), mul_zero, mul_zero]
      · rw [mul_zero]
    have hB : ∀ a, t * y (e a) * (if some a ∈ m.support then
          (perm_polynomial_product_valuation_height_bounds_5_3 s fun i => t * y i).coeff (m - Finsupp.single (some a) 1) else 0) =
        t ^ (s.card + 1 - m none) * (y (e a) * (if some a ∈ m.support then
          (perm_polynomial_product_valuation_height_bounds_5_3 s y).coeff (m - Finsupp.single (some a) 1) else 0)) := by
      intro a
      split_ifs
      · rw [ih]
        have hδ : (m - Finsupp.single (some a) 1 : Option ι →₀ ℕ) none = m none := by simp
        rw [hδ]
        by_cases hle : m none ≤ s.card
        · rw [show s.card + 1 - m none = s.card - m none + 1 by omega, pow_succ]
          ring
        · rw [coeff_vanishes_large_none_degree s y _ (by rw [hδ]; omega)]
          ring
      · ring
    rw [hA, Finset.sum_congr rfl fun a _ => hB a, ← Finset.mul_sum, ← mul_sub]

end matrix_row_operations_rref

section Series

private lemma pred_sum_closed_valuation_height_bounds_5 {p A : ℕ} {α : Type} (s : Finset α) {f : α → ℍ → ℂ}
    {φ : α → PowerSeries ℂ} (h : ∀ i ∈ s, has_sum_qparam_condition p A (f i) (φ i)) :
    has_sum_qparam_condition p A (fun τ => ∑ i ∈ s, f i τ) (∑ i ∈ s, φ i) := by
  intro τ
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  exact hasSum_sum fun i hi => h i hi τ

private lemma base_case_approximation_valuation_height_bounds_5 (p : ℕ) : has_sum_qparam_condition p 0 (fun _ => 1) 1 := by
  intro τ
  simp only [pow_zero, mul_one, PowerSeries.coeff_one]
  convert hasSum_ite_eq 0 (1 : ℂ) using 1
  funext n
  split_ifs <;> simp_all

private lemma has_sum_qparam_condition.pred_zero_unique {p : ℕ} {f g : ℍ → ℂ} {φ : PowerSeries ℂ}
    (hf : has_sum_qparam_condition p 0 f φ) (hg : has_sum_qparam_condition p 0 g φ) : f = g := by
  funext τ
  have h1 := hf τ
  have h2 := hg τ
  simp only [pow_zero, one_mul] at h1 h2
  exact h1.unique h2

private def pred_zero_subring (p : ℕ) (hp : 0 < p) : Subring (PowerSeries ℂ) where
  carrier := {φ | ∃ f : ℍ → ℂ, has_sum_qparam_condition p 0 f φ}
  mul_mem' := by
    rintro φ ψ ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨_, hf.mul hp hg⟩
  one_mem' := ⟨_, base_case_approximation_valuation_height_bounds_5 p⟩
  add_mem' := by
    rintro φ ψ ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨_, hf.add hg⟩
  zero_mem' := ⟨fun _ => 0, fun τ => by simp⟩
  neg_mem' := by
    rintro φ ⟨f, hf⟩
    have e : PowerSeries.C (-1 : ℂ) * φ = -φ := by simp
    exact ⟨_, e ▸ hf.qexpansion_smul (-1)⟩

private lemma mem_pred_zero_subring_iff {p : ℕ} {hp : 0 < p} {φ : PowerSeries ℂ} :
    φ ∈ pred_zero_subring p hp ↔ ∃ f : ℍ → ℂ, has_sum_qparam_condition p 0 f φ := Iff.rfl

private noncomputable def choose_function {p : ℕ} {hp : 0 < p} (φ : pred_zero_subring p hp) : ℍ → ℂ :=
  (mem_pred_zero_subring_iff.1 φ.2).choose

private lemma choose_function_satisfies_pred {p : ℕ} {hp : 0 < p} (φ : pred_zero_subring p hp) : has_sum_qparam_condition p 0 (choose_function φ) φ :=
  (mem_pred_zero_subring_iff.1 φ.2).choose_spec

private noncomputable def pred_zero_ring_equiv (p : ℕ) (hp : 0 < p) : pred_zero_subring p hp →+* (ℍ → ℂ) where
  toFun := choose_function
  map_one' := (choose_function_satisfies_pred 1).pred_zero_unique (base_case_approximation_valuation_height_bounds_5 p)
  map_mul' φ ψ := (choose_function_satisfies_pred (φ * ψ)).pred_zero_unique ((choose_function_satisfies_pred φ).mul hp (choose_function_satisfies_pred ψ))
  map_zero' := (choose_function_satisfies_pred 0).pred_zero_unique fun τ => by simp
  map_add' φ ψ := (choose_function_satisfies_pred (φ + ψ)).pred_zero_unique ((choose_function_satisfies_pred φ).add (choose_function_satisfies_pred ψ))

private lemma teichmuller_lift_is_approximation {p : ℕ} (hp : 0 < p) {c : ℕ → ℤ}
    (hc : qparam_expansion_property 1 1 modular_j_invariant_ratio fun n => (c n : ℂ)) :
    has_sum_qparam_condition p p modular_j_invariant_ratio (p_thin_power_series ℂ p c) := by
  intro τ
  set T := Function.Periodic.qParam p (τ : ℂ)
  have hq : Function.Periodic.qParam ((1 : ℕ) : ℝ) (τ : ℂ) = T ^ p := by
    have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    simp only [T, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h := hc.2 τ
  rw [hq, pow_one] at h
  have hinj : Function.Injective fun n : ℕ => p * n := fun a b hab =>
    Nat.eq_of_mul_eq_mul_left hp hab
  refine (hinj.hasSum_iff fun r hr => ?_).1 ?_
  · have hd : ¬ p ∣ r := fun ⟨k, hk⟩ => hr ⟨k, hk.symm⟩
    simp [p_thin_power_series, PowerSeries.coeff_mk, hd]
  · convert h using 2 with n
    simp [p_thin_power_series, PowerSeries.coeff_mk, pow_mul, Nat.mul_div_cancel_left n hp]

end Series

theorem coeff_degree_bound_and_expansion {p : ℕ} (hp : 0 < p) {A : Subring ℂ} {ι : Type}
    [Fintype ι] (E : Finset (Equiv.Perm ι)) (f : ι → ℍ → ℂ) (S : ι → PowerSeries A)
    (hS : ∀ i, has_sum_qparam_condition p p (f i) ((S i).map A.subtype))
    (H : MvPolynomial (Option ι) (Polynomial A))
    (hH : ∀ τ : ℍ, perm_polynomial_product_valuation_height_bounds_5_3 E (fun i => f i τ) =
      MvPolynomial.map (Polynomial.eval₂RingHom A.subtype (modular_j_invariant_ratio τ)) H)
    (c : ℕ → ℤ) (hc0 : c 0 = 1) (hc : qparam_expansion_property 1 1 modular_j_invariant_ratio fun n => (c n : ℂ))
    (m : Option ι →₀ ℕ) :
    (H.coeff m).natDegree ≤ E.card - m none ∧
      (perm_polynomial_product_valuation_height_bounds_5_3 E S).coeff m = ∑ i ∈ Finset.range ((H.coeff m).natDegree + 1),
        PowerSeries.C ((H.coeff m).coeff i) * PowerSeries.X ^ (p * (E.card - m none - i)) *
          p_thin_power_series A p c ^ i := by
  classical
  set h := H.coeff m with hh
  set N := h.natDegree with hN
  set d := E.card - m none with hd
  set Φ := (perm_polynomial_product_valuation_height_bounds_5_3 E S).coeff m with hΦ
  set J := p_thin_power_series ℂ p c with def_j_eq
  let g : ι → ℍ → ℂ := fun i τ => Function.Periodic.qParam p (τ : ℂ) ^ p * f i τ
  have hg : ∀ i, has_sum_qparam_condition p 0 (g i) ((S i).map A.subtype) := fun i τ => by
    simpa only [g, pow_zero, one_mul] using hS i τ
  let S₀ : ι → pred_zero_subring p hp := fun i => ⟨(S i).map A.subtype, g i, hg i⟩
  have q_in_set : ∀ i, pred_zero_ring_equiv p hp (S₀ i) = g i := fun i => (choose_function_satisfies_pred (S₀ i)).pred_zero_unique (hg i)
  set P := perm_polynomial_product_valuation_height_bounds_5_3 E S₀ with hP
  have h_result_16 : ((P.coeff m : pred_zero_subring p hp) : PowerSeries ℂ) = Φ.map A.subtype := by
    have e := congrArg (fun Q : MvPolynomial (Option ι) (PowerSeries ℂ) => Q.coeff m)
      ((map_commutes_with_def (pred_zero_subring p hp).subtype E S₀).trans
        (map_commutes_with_def (PowerSeries.map A.subtype) E S).symm)
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at e
    exact e
  have complex_sign_to_zmod2 : ∀ τ, (perm_polynomial_product_valuation_height_bounds_5_3 E fun i => g i τ).coeff m = pred_zero_ring_equiv p hp (P.coeff m) τ := by
    intro τ
    have e : perm_polynomial_product_valuation_height_bounds_5_3 E (fun i => g i τ) =
        MvPolynomial.map ((Pi.evalRingHom (fun _ : ℍ => ℂ) τ).comp (pred_zero_ring_equiv p hp)) P := by
      rw [hP, map_commutes_with_def]
      congr 1
      funext i
      show g i τ = pred_zero_ring_equiv p hp (S₀ i) τ
      rw [q_in_set]
    rw [e, MvPolynomial.coeff_map]
    rfl
  have v_le_bound_expr : has_sum_qparam_condition p 0 (fun τ => (perm_polynomial_product_valuation_height_bounds_5_3 E fun i => g i τ).coeff m)
      (Φ.map A.subtype) := by
    have e := choose_function_satisfies_pred (P.coeff m)
    rw [h_result_16] at e
    convert e using 1
    funext τ
    exact complex_sign_to_zmod2 τ
  let F : ℍ → ℂ := fun τ => Polynomial.eval₂ A.subtype (modular_j_invariant_ratio τ) h
  have hF : has_sum_qparam_condition p (p * d) F (Φ.map A.subtype) := by
    intro τ
    have e2 : (perm_polynomial_product_valuation_height_bounds_5_3 E fun i => g i τ).coeff m =
        (Function.Periodic.qParam p (τ : ℂ) ^ p) ^ d * F τ := by
      rw [show (fun i => g i τ) = fun i => Function.Periodic.qParam p (τ : ℂ) ^ p * f i τ
        from rfl, coeff_scaling_y, hH τ, MvPolynomial.coeff_map]
      rfl
    rw [pow_mul, ← e2]
    simpa only [pow_zero, one_mul] using v_le_bound_expr τ
  have h_d_le_k : ∀ K, d ≤ K →
      has_sum_qparam_condition p (p * K) F (PowerSeries.X ^ (p * (K - d)) * Φ.map A.subtype) := by
    intro K hK
    have e := hF.qexpansion_shift_valuation_height_bounds_5 (p * (K - d))
    rwa [← mul_add, Nat.add_sub_cancel' hK] at e
  have left_kernel_of_one_minus_eps := teichmuller_lift_is_approximation hp hc
  have hji : ∀ K i, i ≤ K →
      has_sum_qparam_condition p (p * K) (fun τ => modular_j_invariant_ratio τ ^ i) (PowerSeries.X ^ (p * (K - i)) * J ^ i) := by
    intro K i hi
    have e := (left_kernel_of_one_minus_eps.pow hp i).qexpansion_shift_valuation_height_bounds_5 (p * (K - i))
    rwa [mul_comm i p, ← mul_add, Nat.add_sub_cancel' hi] at e
  have sum_deg_log_bound : ∀ K, N ≤ K → has_sum_qparam_condition p (p * K) F (∑ i ∈ Finset.range (N + 1),
      PowerSeries.C (A.subtype (h.coeff i)) * (PowerSeries.X ^ (p * (K - i)) * J ^ i)) := by
    intro K hK
    have e := pred_sum_closed_valuation_height_bounds_5 (Finset.range (N + 1)) fun i hi =>
      (hji K i (by rw [Finset.mem_range] at hi; omega)).qexpansion_smul (A.subtype (h.coeff i))
    convert e using 1
    funext τ
    exact Polynomial.eval₂_eq_sum_range _ _
  have j_squared_eq_neg_one : PowerSeries.constantCoeff J = 1 := by
    simp [def_j_eq, p_thin_power_series, PowerSeries.constantCoeff_mk, hc0]
  have h_det_nonzero : N ≤ d := by
    by_contra hlt'
    have hlt : d < N := not_le.1 hlt'
    have e := congrArg PowerSeries.constantCoeff
      (has_sum_qparam_condition.unique_2 hp (h_d_le_k N hlt.le) (sum_deg_log_bound N le_rfl))
    have hpos : p * (N - d) ≠ 0 := Nat.mul_ne_zero hp.ne' (by omega)
    have log_height_bound_2 : ∀ i ∈ Finset.range N, PowerSeries.constantCoeff
        (PowerSeries.C (A.subtype (h.coeff i)) * (PowerSeries.X ^ (p * (N - i)) * J ^ i)) = 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hi' : p * (N - i) ≠ 0 := Nat.mul_ne_zero hp.ne' (by omega)
      simp [hi']
    rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero log_height_bound_2] at e
    simp [hpos, j_squared_eq_neg_one] at e
    have e' : h.coeff N = 0 := by exact_mod_cast e.symm
    have height_bound_with_discriminant_height_and_lattice_definitions : h = 0 := Polynomial.leadingCoeff_eq_zero.1 e'
    have : N = 0 := by rw [hN, height_bound_with_discriminant_height_and_lattice_definitions, Polynomial.natDegree_zero]
    omega
  refine ⟨h_det_nonzero, ?_⟩
  have q_exists := has_sum_qparam_condition.unique_2 hp (h_d_le_k d le_rfl) (sum_deg_log_bound d h_det_nonzero)
  rw [Nat.sub_self, mul_zero, pow_zero, one_mul] at q_exists
  have alg_map_eq_x : PowerSeries.map A.subtype (p_thin_power_series A p c) = J := by
    ext r
    simp only [def_j_eq, p_thin_power_series, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> simp
  apply PowerSeries.map_injective A.subtype Subtype.val_injective
  rw [q_exists]
  simp only [map_sum, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X, alg_map_eq_x, mul_assoc]

end valuation_height_bounds_3
