module
public import Proofs.frobenius_weighted_homogeneity
import Proofs.witt_vector_evaluation

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section Weights
variable {k : Type*} [CommRing k] {w : Fin 2 → ℕ}

private theorem weighted_homogeneous_congr {φ : MvPolynomial (Fin 2) k} {n n' : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (e : n = n') : φ.IsWeightedHomogeneous w n' := e ▸ h

private theorem zero_is_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 {φ : MvPolynomial (Fin 2) k} (hφ : φ = 0) (n : ℕ) :
    φ.IsWeightedHomogeneous w n := by
  subst hφ
  intro d hd
  simp at hd

private theorem sum_weighted_homogeneous {ι : Type*} (s : Finset ι) (φ : ι → MvPolynomial (Fin 2) k)
    {n : ℕ} (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w n) : (∑ i ∈ s, φ i).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sum_mem _ fun i hi => (mem_weightedHomogeneousSubmodule k w n (φ i)).2 (h i hi))
private theorem sub_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_4 {φ ψ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) (hψ : ψ.IsWeightedHomogeneous w n) :
    (φ - ψ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ)
      ((mem_weightedHomogeneousSubmodule k w n ψ).2 hψ))
private theorem neg_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) : (-φ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.neg_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ))
private theorem scalar_mul_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (r : k) : (C r * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)
private theorem map_weighted_homogeneous {k' : Type*} [CommRing k'] (f : k →+* k')
    {φ : MvPolynomial (Fin 2) k} {n : ℕ} (h : φ.IsWeightedHomogeneous w n) :
    (map f φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_map] at hd
  exact h fun h0 => hd (by rw [h0, map_zero])
private theorem pderiv_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_4 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega
private theorem expand_preserves_weighted_homogeneity (q : ℕ) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) : (expand q φ).IsWeightedHomogeneous w (q * n) := by
  rw [φ.as_sum, map_sum]
  refine sum_weighted_homogeneous _ _ fun d hd => ?_
  rw [expand_monomial]
  have hdn : Finsupp.weight w d = n := h (mem_support_iff.1 hd)
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [map_nsmul, hdn, smul_eq_mul]

end Weights
private theorem weight_of_wt_finsupp (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, bounded_height_framework.diophantine_approximation_bounds_2.wt]
private theorem frobenius_weighted_homogeneous (p : ℕ) {w : Fin 2 → ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {δ : ℕ}
    (h : Φ.IsWeightedHomogeneous w δ) : (frobenius_defect_divided p Φ).IsWeightedHomogeneous w (p * δ) := by
  have hD : (expand p Φ - Φ ^ p).IsWeightedHomogeneous w (p * δ) :=
    sub_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_4 (expand_preserves_weighted_homogeneity p h) (by simpa using h.pow p)
  unfold frobenius_defect_divided
  exact sum_weighted_homogeneous _ _ fun d hd =>
    isWeightedHomogeneous_monomial _ _ _ (hD (mem_support_iff.1 hd))
private theorem specific_poly_weighted_homogeneous (a b : ℕ) (x : Fin 2 → ℤ) :
    IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (binomial_gap_polynomial a b x) (a * b) := by
  have h1 : IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (C (x 1 ^ a) * X 0 ^ b : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (x 1 ^ a)).mul
      ((isWeightedHomogeneous_X ℤ (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (0 : Fin 2)).pow b)
    convert this using 1
    simp [bounded_height_framework.diophantine_approximation_bounds_2.wt, mul_comm]
  have h2 : IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (C (x 0 ^ b) * X 1 ^ a : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (x 0 ^ b)).mul
      ((isWeightedHomogeneous_X ℤ (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (1 : Fin 2)).pow a)
    convert this using 1
    simp [bounded_height_framework.diophantine_approximation_bounds_2.wt]
  rw [binomial_gap_polynomial]
  exact sub_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_4 h1 h2
private theorem nat_degree_identity (p a b : ℕ) (hb : 0 < b) :
    p • b + p * (a * b) = p • ((b - 1) • a) + p * (a + b) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [smul_eq_mul, Nat.add_sub_cancel]
  ring
private theorem coprime_representation_uniqueness_weighted_homogeneity_frobenius_approximation {a b m0 m1 n0 n1 : ℕ} (hb : 0 < b) (hab : Nat.Coprime a b)
    (e : m0 * a + m1 * b = n0 * a + n1 * b) :
    m0 % b = n0 % b ∧ m1 + a * (m0 / b) = n1 + a * (n0 / b) := by
  have infimum_related_value : m0 % b = n0 % b := by
    have h1 : a * m0 % b = a * n0 % b := by
      have : (m0 * a + m1 * b) % b = (n0 * a + n1 * b) % b := by rw [e]
      rwa [mul_comm m0, mul_comm n0, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at this
    exact Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hab) h1
  refine ⟨infimum_related_value, Nat.eq_of_mul_eq_mul_left hb ?_⟩
  have h1 := Nat.mod_add_div m0 b
  have h2 := Nat.mod_add_div n0 b
  rw [← h1, ← h2, infimum_related_value] at e
  nlinarith [e]
private theorem monomial_two_var_eq_monomial {R : Type*} [CommSemiring R] (m : Fin 2 →₀ ℕ) (c : R) :
    monomial m c = C c * X 0 ^ m 0 * X 1 ^ m 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mul_assoc]
private theorem weighted_homogeneous_divisibility_weighted_homogeneity_frobenius_approximation {K : Type*} [Field K] {a b N : ℕ} (hb : 0 < b) (hab : Nat.Coprime a b)
    (z : Fin 2 → K) (h0 : z 0 ≠ 0) (h1 : z 1 ≠ 0) {f : MvPolynomial (Fin 2) K}
    (hf : f.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) N) (hz : eval z f = 0) :
    C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a ∣ f := by
  set lam : K := z 0 ^ b / z 1 ^ a with is_homogeneous_3
  have hza : z 1 ^ a ≠ 0 := pow_ne_zero _ h1
  have hl : C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a =
      C (z 1 ^ a) * (X 0 ^ b - C lam * X 1 ^ a : MvPolynomial (Fin 2) K) := by
    rw [mul_sub, ← mul_assoc, ← C_mul, is_homogeneous_3, mul_div_cancel₀ _ hza]
  rw [hl, (IsUnit.map C (Ne.isUnit hza)).mul_left_dvd]
  set h' : MvPolynomial (Fin 2) K := X 0 ^ b - C lam * X 1 ^ a with hh'
  by_cases rational_in_zmultiples_implies_zero : f = 0
  · rw [rational_in_zmultiples_implies_zero]; exact dvd_zero _
  obtain ⟨m₀, hm₀⟩ : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => rational_in_zmultiples_implies_zero (support_eq_empty.1 h)
  let T : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) K := fun m =>
    C (f.coeff m * lam ^ (m 0 / b)) * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b)))
  have hw : ∀ m ∈ f.support, m 0 * a + m 1 * b = m₀ 0 * a + m₀ 1 * b := fun m hm => by
    rw [← weight_of_wt_finsupp, ← weight_of_wt_finsupp, hf (mem_support_iff.1 hm), hf (mem_support_iff.1 hm₀)]
  have reduce_polynomial_identity_to_S : ∀ m ∈ f.support, h' ∣ monomial m (f.coeff m) - T m := by
    intro m hm
    obtain ⟨e1, e2⟩ := coprime_representation_uniqueness_weighted_homogeneity_frobenius_approximation hb hab (hw m hm)
    have e : (X 0 ^ m 0 : MvPolynomial (Fin 2) K) = X 0 ^ (m 0 % b) * (X 0 ^ b) ^ (m 0 / b) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    have key : monomial m (f.coeff m) - T m = C (f.coeff m) * X 0 ^ (m 0 % b) * X 1 ^ m 1 *
        ((X 0 ^ b) ^ (m 0 / b) - (C lam * X 1 ^ a) ^ (m 0 / b)) := by
      simp only [T, ← e1, ← e2]
      rw [monomial_two_var_eq_monomial, e, map_mul, map_pow]
      ring
    rw [key]
    exact Dvd.dvd.mul_left (sub_dvd_pow_sub_pow _ _ _) _
  set κ : K := ∑ m ∈ f.support, f.coeff m * lam ^ (m 0 / b)
  have hsum : h' ∣ f - C κ * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b))) := by
    have hT : C κ * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b))) = ∑ m ∈ f.support, T m := by
      simp only [T, κ, map_sum, Finset.sum_mul]
    rw [show f - C κ * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b))) =
        ∑ m ∈ f.support, (monomial m (f.coeff m) - T m) by
      rw [hT, Finset.sum_sub_distrib, support_sum_monomial_coeff]]
    exact Finset.dvd_sum reduce_polynomial_identity_to_S
  have h_house_bound_2 : eval z h' = 0 := by
    simp only [hh', map_sub, map_mul, map_pow, eval_X, eval_C, is_homogeneous_3, div_mul_cancel₀ _ hza, sub_self]
  obtain ⟨t, ht⟩ := hsum
  have homogeneous_form_eval_diophantine_approximation_main_2 := congrArg (eval z) ht
  simp only [map_sub, map_mul, map_pow, hz, h_house_bound_2, zero_mul, zero_sub, neg_eq_zero, eval_C, eval_X] at homogeneous_form_eval_diophantine_approximation_main_2
  have hκ : κ = 0 := by
    rcases mul_eq_zero.1 homogeneous_form_eval_diophantine_approximation_main_2 with h | h
    · exact h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd (pow_eq_zero_iff'.1 h).1 h0
      · exact absurd (pow_eq_zero_iff'.1 h).1 h1
  rw [hκ, C_0, zero_mul, sub_zero] at ht
  exact ⟨t, ht⟩
private theorem cancel_X0_power_divisibility {K : Type*} [Field K] {h y : MvPolynomial (Fin 2) K}
    (hX : ¬ X 0 ∣ h) : ∀ e : ℕ, h ∣ X 0 ^ e * y → h ∣ y
  | 0, hd => by simpa using hd
  | e + 1, ⟨t, ht⟩ => by
    have hp : Prime (X 0 : MvPolynomial (Fin 2) K) := by
      have hq := Polynomial.prime_X (R := MvPolynomial (Fin 1) K)
      rw [← finSuccEquiv_X_zero (R := K) (n := 1)] at hq
      exact (MulEquiv.prime_iff (finSuccEquiv K 1).toMulEquiv).mp hq
    have h_forall_k_j : X 0 ∣ h * t := ⟨X 0 ^ e * y, by rw [← ht]; ring⟩
    obtain ⟨t', rfl⟩ := (hp.dvd_or_dvd h_forall_k_j).resolve_left hX
    refine cancel_X0_power_divisibility hX e ⟨t', mul_left_cancel₀ hp.ne_zero ?_⟩
    linear_combination ht

private theorem taylor_coefficient_identity {R : Type*} [CommRing R] [IsDomain R] (u v : R) (hu : u ≠ 0)
    (F : Polynomial R) (n : ℕ) (c : ℕ → R)
    (hF : F = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j) :
    u ^ F.natDegree * c 0 =
      ∑ k ∈ Finset.range (F.natDegree + 1), F.coeff k * (-v) ^ k * u ^ (F.natDegree - k) := by
  have hφ : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective R (FractionRing R)
  set φ := algebraMap R (FractionRing R)
  have hu' : φ u ≠ 0 := (map_ne_zero_iff _ hφ).2 hu
  set t : FractionRing R := -(φ v) / φ u with t_def
  have ht : t * φ u = -(φ v) := div_mul_cancel₀ _ hu'
  have hom : Polynomial.eval₂ φ t (Polynomial.C u * Polynomial.X + Polynomial.C v) = 0 := by
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [mul_comm, ht]; ring
  have h1 : Polynomial.eval₂ φ t F = φ (c 0) := by
    rw [hF, Polynomial.eval₂_finsetSum, Finset.sum_range_succ']
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_pow, hom]
  have h2 : Polynomial.eval₂ φ t F = ∑ k ∈ Finset.range (F.natDegree + 1), φ (F.coeff k) * t ^ k :=
    Polynomial.eval₂_eq_sum_range _ _
  apply hφ
  rw [map_mul, map_pow, ← h1, h2, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ F.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have house_pow_le_pow_house : φ u ^ F.natDegree = φ u ^ (F.natDegree - k) * φ u ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  simp only [map_mul, map_pow, map_neg]
  rw [house_pow_le_pow_house, ← ht]
  ring

section section_name_29
variable {p : ℕ} [Fact p.Prime]

private theorem weighted_homogeneous_sum_preservation {a b E N unit_of_not_dvd : ℕ} {u v : mv_poly_ring_weighted_homogeneity_frobenius_approximation p} {Q : poly_over_mv_poly p} (hQ : weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b E Q)
    (hu : u.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) unit_of_not_dvd)
    (boolean_component_weight : v.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (unit_of_not_dvd + p * (a + b))) :
    (∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k)).IsWeightedHomogeneous
      (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (E + N * unit_of_not_dvd) := by
  refine sum_weighted_homogeneous _ _ fun k hk => ?_
  have transition_bound : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  by_cases hE : p * (a + b) * k ≤ E
  swap
  · exact zero_is_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 (by rw [(hQ k).2 (not_le.mp hE)]; simp) _
  refine weighted_homogeneous_congr
    (((hQ k).1.mul ((neg_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3 boolean_component_weight).pow k)).mul (hu.pow (N - k))) ?_
  simp only [smul_eq_mul]
  have h1 : k * unit_of_not_dvd ≤ N * unit_of_not_dvd := Nat.mul_le_mul_right unit_of_not_dvd transition_bound
  zify [hE, transition_bound, h1]
  ring
private theorem iterated_partial_derivative_preserves_weighted_homogeneity {w : Fin 2 → ℕ} (n : ℕ) :
    ∀ {φ : mv_poly_ring_weighted_homogeneity_frobenius_approximation p} {e : ℕ}, φ.IsWeightedHomogeneous w e →
      ∃ e', ((⇑(pderiv 0 : Derivation (base_ring_p p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p)))^[n] φ).IsWeightedHomogeneous w e' := by
  induction n with
  | zero => exact fun h => ⟨_, h⟩
  | succ n ih =>
    intro φ e h
    rw [Function.iterate_succ_apply]
    exact ih (pderiv_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_4 h 0)
private theorem iterated_derivative_of_power_times_poly (h : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) : ∀ (m : ℕ) (F : mv_poly_ring_weighted_homogeneity_frobenius_approximation p),
    h ∣ (⇑(pderiv 0 : Derivation (base_ring_p p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p)))^[m] (h ^ m * F) -
      (m.factorial : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * pderiv 0 h ^ m * F
  | 0, F => by simp
  | m + 1, F => by
    have key : pderiv 0 (h ^ (m + 1) * F) =
        h ^ m * (((m + 1 : ℕ) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * pderiv 0 h * F + h * pderiv 0 F) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
      ring
    rw [Function.iterate_succ_apply, key]
    have ih := iterated_derivative_of_power_times_poly h m (((m + 1 : ℕ) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * pderiv 0 h * F + h * pderiv 0 F)
    have e : (⇑(pderiv 0 : Derivation (base_ring_p p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p)))^[m]
          (h ^ m * (((m + 1 : ℕ) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * pderiv 0 h * F + h * pderiv 0 F)) -
        ((m + 1).factorial : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * pderiv 0 h ^ (m + 1) * F =
        ((⇑(pderiv 0 : Derivation (base_ring_p p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p)))^[m]
          (h ^ m * (((m + 1 : ℕ) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * pderiv 0 h * F + h * pderiv 0 F)) -
          (m.factorial : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * pderiv 0 h ^ m * (((m + 1 : ℕ) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * pderiv 0 h * F + h * pderiv 0 F)) +
        h * ((m.factorial : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * pderiv 0 h ^ m * pderiv 0 F) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [e]
    exact dvd_add ih (dvd_mul_right _ _)

private theorem frobenius_semilinear_map_C (b : ℕ) (f : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) : twisted_derivative_operator p b (Polynomial.C f) = Polynomial.C (pderiv 0 f) := by
  rw [twisted_derivative_operator, Polynomial.sum_C_index (by simp), Polynomial.derivative_C, mul_zero, sub_zero,
    Polynomial.monomial_zero_left]
private theorem iterated_operator_on_constant_polynomial (b n : ℕ) (f : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) :
    (twisted_derivative_operator p b)^[n] (Polynomial.C f) =
      Polynomial.C ((⇑(pderiv 0 : Derivation (base_ring_p p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p)))^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, frobenius_semilinear_map_C, ih]
private theorem iterated_operator_additive (h_lev_derivation : lev_and_derivation) (b n : ℕ) (f g : poly_over_mv_poly p) :
    (twisted_derivative_operator p b)^[n] (f + g) = (twisted_derivative_operator p b)^[n] f + (twisted_derivative_operator p b)^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      (h_lev_derivation p 0 b 0 f g).2.2.2, ih]
private theorem iterated_operator_reduces_h_power (h_lev_derivation : lev_and_derivation) (b m : ℕ) (h r : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (om : poly_over_mv_poly p)
    (hom : twisted_derivative_operator p b om = Polynomial.C (h ^ (p - 1) * r)) (hm : m + 1 ≤ p) (f : poly_over_mv_poly p)
    (hf : ∃ A B : poly_over_mv_poly p, f = Polynomial.C (h ^ (m + 1)) * A + om * B) :
    ∃ A B : poly_over_mv_poly p, twisted_derivative_operator p b f = Polynomial.C (h ^ m) * A + om * B := by
  obtain ⟨A, B, rfl⟩ := hf
  have hmul : ∀ f g : poly_over_mv_poly p, twisted_derivative_operator p b (f * g) = twisted_derivative_operator p b f * g + f * twisted_derivative_operator p b g :=
    fun f g => (h_lev_derivation p 0 b 0 f g).2.2.1
  have bound_add_diophantine_approximation_bounds_7 : ∀ f g : poly_over_mv_poly p, twisted_derivative_operator p b (f + g) = twisted_derivative_operator p b f + twisted_derivative_operator p b g :=
    fun f g => (h_lev_derivation p 0 b 0 f g).2.2.2
  obtain ⟨t, ht⟩ : ∃ t, p - 1 = m + t := ⟨p - 1 - m, by omega⟩
  refine ⟨Polynomial.C (((m + 1 : ℕ) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * pderiv 0 h) * A + Polynomial.C h * twisted_derivative_operator p b A +
      Polynomial.C (h ^ t * r) * B, twisted_derivative_operator p b B, ?_⟩
  rw [bound_add_diophantine_approximation_bounds_7, hmul, hmul, frobenius_semilinear_map_C, hom, ht, Derivation.leibniz_pow]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, map_mul, map_pow, map_natCast, pow_add]
  ring
private theorem iterated_operator_reduces_h_power_n_times (h_lev_derivation : lev_and_derivation) (b : ℕ) (h r : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (om : poly_over_mv_poly p)
    (hom : twisted_derivative_operator p b om = Polynomial.C (h ^ (p - 1) * r)) (n : ℕ) :
    ∀ (m : ℕ), m + n ≤ p → ∀ f : poly_over_mv_poly p, (∃ A B : poly_over_mv_poly p, f = Polynomial.C (h ^ (m + n)) * A + om * B) →
      ∃ A B : poly_over_mv_poly p, (twisted_derivative_operator p b)^[n] f = Polynomial.C (h ^ m) * A + om * B := by
  induction n with
  | zero => exact fun m _ f hf => hf
  | succ n ih =>
    intro m hmn f hf
    rw [Function.iterate_succ_apply]
    refine ih m (by omega) _ (iterated_operator_reduces_h_power h_lev_derivation b (m + n) h r om hom (by omega) f ?_)
    rwa [show m + n + 1 = m + (n + 1) by omega]
private theorem ring_hom_vanishes_on_decomposition (ε : poly_over_mv_poly p →+* base_ring_p p) (z : Fin 2 → base_ring_p p) (h : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (om : poly_over_mv_poly p)
    (h_eps_mul_le : ∀ f, ε (Polynomial.C f) = eval z f) (hh : eval z h = 0) (hom : ε om = 0) (m : ℕ) (f : poly_over_mv_poly p)
    (hf : ∃ A B : poly_over_mv_poly p, f = Polynomial.C (h ^ (m + 1)) * A + om * B) : ε f = 0 := by
  obtain ⟨A, B, rfl⟩ := hf
  rw [map_add, map_mul, map_mul, h_eps_mul_le, hom, map_pow, hh]
  simp
private theorem ring_hom_iterated_operator_factorization (h_lev_derivation : lev_and_derivation) (b : ℕ) (ε : poly_over_mv_poly p →+* base_ring_p p) (z : Fin 2 → base_ring_p p)
    (h_eps_mul_le : ∀ f, ε (Polynomial.C f) = eval z f) :
    ∀ (m : ℕ) (c : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (Q : poly_over_mv_poly p), (∀ j < m, ε ((twisted_derivative_operator p b)^[j] Q) = 0) →
      ε ((twisted_derivative_operator p b)^[m] (Polynomial.C c * Q)) = eval z c * ε ((twisted_derivative_operator p b)^[m] Q)
  | 0, c, Q, _ => by simp [h_eps_mul_le]
  | m + 1, c, Q, hQ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, (h_lev_derivation p 0 b 0 _ _).2.2.1, frobenius_semilinear_map_C,
      iterated_operator_additive h_lev_derivation, map_add,
      ring_hom_iterated_operator_factorization h_lev_derivation b ε z h_eps_mul_le m _ Q (fun j hj => hQ j (by omega)),
      ring_hom_iterated_operator_factorization h_lev_derivation b ε z h_eps_mul_le m c (twisted_derivative_operator p b Q)
        (fun j hj => by rw [← Function.iterate_succ_apply]; exact hQ (j + 1) (by omega)),
      hQ m (by omega), mul_zero, zero_add]

private theorem aeval_commutes_with_ring_homomorphism {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (g : Fin 2 → A)
    (Ψ : MvPolynomial (Fin 2) ℤ) : f (aeval g Ψ) = aeval (fun i => f (g i)) Ψ := by
  induction Ψ using MvPolynomial.induction_on
  · simp
  · simp_all
  · simp_all
private theorem int_eval_cast_to_aeval {B : Type*} [CommRing B] (x : Fin 2 → ℤ) (Ψ : MvPolynomial (Fin 2) ℤ) :
    ((eval x Ψ : ℤ) : B) = aeval (fun i => (x i : B)) Ψ := by
  induction Ψ using MvPolynomial.induction_on
  · simp
  · simp_all
  · simp_all
private theorem eval_coeff_witt_vector (x : Fin 2 → ℤ) (Ψ : MvPolynomial (Fin 2) ℤ) (j : ℕ) (hj : j < 2) :
    ev (base_ring_p p) uniform_degree_two (int_to_witt_vector p (base_ring_p p) x) ((eval_poly_as_witt_vector p Ψ).coeff j) =
      ((eval x Ψ : ℤ) : WittVector p (base_ring_p p)).coeff j := by
  have h1 : ev (base_ring_p p) uniform_degree_two (int_to_witt_vector p (base_ring_p p) x) ((eval_poly_as_witt_vector p Ψ).coeff j) =
      (WittVector.map (ev (base_ring_p p) uniform_degree_two (int_to_witt_vector p (base_ring_p p) x) : computable_with_exp_bound (base_ring_p p) uniform_degree_two →+* base_ring_p p) (eval_poly_as_witt_vector p Ψ)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  have h2 : WittVector.truncate 2
      (WittVector.map (ev (base_ring_p p) uniform_degree_two (int_to_witt_vector p (base_ring_p p) x) : computable_with_exp_bound (base_ring_p p) uniform_degree_two →+* base_ring_p p) (eval_poly_as_witt_vector p Ψ)) =
      WittVector.truncate 2 ((eval x Ψ : ℤ) : WittVector p (base_ring_p p)) := by
    rw [eval_poly_as_witt_vector, aeval_commutes_with_ring_homomorphism, int_eval_cast_to_aeval, aeval_commutes_with_ring_homomorphism, aeval_commutes_with_ring_homomorphism]
    congr 2
    funext i
    exact truncate_map_ev_teichmuller (K := base_ring_p p) (dep := uniform_degree_two) (int_to_witt_vector p (base_ring_p p) x) i
  rw [h1, ← WittVector.coeff_truncate _ (⟨j, hj⟩ : Fin 2), h2, WittVector.coeff_truncate]

end section_name_29

theorem opaque_main_theorem_six_hypotheses (eval_const_poly_weighted : eval_constant_polynomial_weighted_homogeneity_frobenius_approximation) (h_homog_coeff_id : weighted_homogeneous_coeff_identities) (const_coeff_cong : constant_coeff_congruence_weighted_homogeneity_frobenius_approximation) (h_lev_derivation : lev_and_derivation) (operator_identities_2 : operator_identities)
    (h_step_down : step_down_one) : nonzero_vanishing_step := by
  intro p _ a b E i x Q ha hb hab ab_lt_p hx hQ hip hind hnot
  have : CharP (base_ring_p p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (base_ring_p p)).injective p
  have hp : p.Prime := Fact.out
  have h_derivative_bound_4 : (b : base_ring_p p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (base_ring_p p) p]
    intro hdvd
    have h1 := Nat.le_of_dvd hb hdvd
    have h2 := Nat.le_mul_of_pos_left b ha
    omega
  have h_x_ne_zero_2 : ((x 0 : ℤ) : base_ring_p p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (base_ring_p p) p]
    exact fun h => hx (h.mul_right (x 1))
  have h_x1_ne_zero : ((x 1 : ℤ) : base_ring_p p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (base_ring_p p) p]
    exact fun h => hx (h.mul_left (x 0))
  have reduce_phi_mod_p_eq : reduce_phi_mod_p p (binomial_gap_polynomial a b x) =
      C (((x 1 : ℤ) : base_ring_p p) ^ a) * X 0 ^ b - C (((x 0 : ℤ) : base_ring_p p) ^ b) * X 1 ^ a := by
    simp [reduce_phi_mod_p, binomial_gap_polynomial]
  have hpd : pderiv 0 (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) = C ((b : base_ring_p p) * ((x 1 : ℤ) : base_ring_p p) ^ a) * X 0 ^ (b - 1) := by
    rw [reduce_phi_mod_p_eq, map_sub, pderiv_C_mul, pderiv_C_mul, Derivation.leibniz_pow, Derivation.leibniz_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [smul_zero, mul_zero, sub_zero, nsmul_eq_mul, smul_eq_mul, mul_one, map_mul, map_natCast]
    ring
  have hc : (b : base_ring_p p) * ((x 1 : ℤ) : base_ring_p p) ^ a ≠ 0 := mul_ne_zero h_derivative_bound_4 (pow_ne_zero _ h_x1_ne_zero)
  have hX : ¬ (X 0 : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) ∣ reduce_phi_mod_p p (binomial_gap_polynomial a b x) := by
    rintro ⟨e, he⟩
    have h := congrArg (eval (![0, 1] : Fin 2 → base_ring_p p)) he
    rw [reduce_phi_mod_p_eq] at h
    simp [zero_pow hb.ne', h_x_ne_zero_2] at h
  obtain ⟨z, hz⟩ : ∃ z : Fin 2 → base_ring_p p, z = fun j => ((x j : ℤ) : base_ring_p p) := ⟨_, rfl⟩
  have h_reduce_phi : reduce_phi_mod_p p (binomial_gap_polynomial a b x) = C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a := by
    rw [reduce_phi_mod_p_eq, hz]
  obtain ⟨ε, hε⟩ : ∃ ε : poly_over_mv_poly p →+* base_ring_p p, ∀ f, specialized_evaluation_weighted_homogeneity_frobenius_approximation p a b x f = ε f :=
    ⟨(ev (base_ring_p p) uniform_degree_two (int_to_witt_vector p (base_ring_p p) x) : computable_with_exp_bound (base_ring_p p) uniform_degree_two →+* base_ring_p p).comp (pair_shift p a b), fun _ => rfl⟩
  have h_eps_mul_le : ∀ f, ε (Polynomial.C f) = eval z f := fun f => by
    rw [← hε, hz]; exact eval_const_poly_weighted p a b x f
  have h_house_bound_2 : eval z (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) = 0 := by
    rw [h_reduce_phi]; simp only [map_sub, map_mul, map_pow, eval_C, eval_X]; ring
  have h_l_zero := specific_poly_weighted_homogeneous a b x
  have binomial_gap_root : eval x (binomial_gap_polynomial a b x) = 0 := by
    simp only [binomial_gap_polynomial, map_sub, map_mul, map_pow, eval_C, eval_X]; ring
  have aux_poly_eval_zero_2 : ε (auxiliary_poly_b p b (binomial_gap_polynomial a b x)) = 0 := by
    rw [← hε]
    show ev (base_ring_p p) uniform_degree_two (int_to_witt_vector p (base_ring_p p) x) (pair_shift p a b (auxiliary_poly_b p b (binomial_gap_polynomial a b x))) = 0
    rw [(h_homog_coeff_id p a b (a * b) (binomial_gap_polynomial a b x) h_l_zero).1]
    simp only [map_sub, map_mul, map_pow]
    rw [eval_coeff_witt_vector x _ 1 (by norm_num), eval_coeff_witt_vector x _ 0 (by norm_num), binomial_gap_root]
    simp [hp.ne_zero]
  have h_twisted_deriv_eq : twisted_derivative_operator p b (auxiliary_poly_b p b (binomial_gap_polynomial a b x)) = Polynomial.C (reduce_phi_mod_p p (binomial_gap_polynomial a b x) ^ (p - 1) *
      -(C (b : base_ring_p p) * X 1 ^ p * pderiv 0 (reduce_phi_mod_p p (binomial_gap_polynomial a b x)))) := by
    rw [(operator_identities_2 p a b 0 (binomial_gap_polynomial a b x)).1, ← map_neg]
    congr 1
    ring
  obtain ⟨s, w, n, c, hs, hrel, log_height_division_bound, heq⟩ := hind
  obtain ⟨g, hg⟩ := log_height_division_bound 0
  have hg' : c 0 = reduce_phi_mod_p p (binomial_gap_polynomial a b x) ^ i * g := by simpa using hg
  have hsplit : Polynomial.C s * Q = Polynomial.C (reduce_phi_mod_p p (binomial_gap_polynomial a b x) ^ i * g) +
      auxiliary_poly_b p b (binomial_gap_polynomial a b x) * ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) * auxiliary_poly_b p b (binomial_gap_polynomial a b x) ^ j := by
    rw [heq, Finset.sum_range_succ', hg', Finset.mul_sum, add_comm, pow_zero, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
  have log_height_upper_bound_height_bounds_and_monotonicity : eval z s ≠ 0 := by
    intro h0
    have hdvd : reduce_phi_mod_p p (binomial_gap_polynomial a b x) ∣ s := by
      rw [h_reduce_phi]
      exact weighted_homogeneous_divisibility_weighted_homogeneity_frobenius_approximation hb hab z (by rw [hz]; exact h_x_ne_zero_2) (by rw [hz]; exact h_x1_ne_zero) hs h0
    have hu := (hrel hdvd dvd_rfl).map (eval z)
    rw [h_house_bound_2] at hu
    exact not_isUnit_zero hu
  have h_homogeneous_in_set : ∀ m < i, ε ((twisted_derivative_operator p b)^[m] (Polynomial.C s * Q)) = 0 := by
    intro m hm
    obtain ⟨A, B', hAB⟩ := iterated_operator_reduces_h_power_n_times h_lev_derivation b (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) _ _ h_twisted_deriv_eq m (i - m)
      (by omega) (Polynomial.C s * Q)
      ⟨Polynomial.C g, _, by rw [hsplit, show i - m + m = i by omega, map_mul]⟩
    refine ring_hom_vanishes_on_decomposition ε z _ _ h_eps_mul_le h_house_bound_2 aux_poly_eval_zero_2 (i - m - 1) _ ⟨A, B', ?_⟩
    rw [hAB, show i - m - 1 + 1 = i - m by omega]
  have ideal_restriction_norm_bound : ∀ m < i, ε ((twisted_derivative_operator p b)^[m] Q) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m inductive_result =>
      intro hm
      have h1 := ring_hom_iterated_operator_factorization h_lev_derivation b ε z h_eps_mul_le m s Q (fun j hj => inductive_result j hj (by omega))
      rw [h_homogeneous_in_set m hm] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left log_height_upper_bound_height_bounds_and_monotonicity
  have complex_sign_to_zmod2 : ε ((twisted_derivative_operator p b)^[i] (Polynomial.C s * Q)) =
      eval z ((i.factorial : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * pderiv 0 (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) ^ i * g) := by
    rw [hsplit, iterated_operator_additive h_lev_derivation, map_add, iterated_operator_on_constant_polynomial, h_eps_mul_le]
    have hB0 : ε ((twisted_derivative_operator p b)^[i] (auxiliary_poly_b p b (binomial_gap_polynomial a b x) *
        ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) * auxiliary_poly_b p b (binomial_gap_polynomial a b x) ^ j)) = 0 := by
      obtain ⟨A, B', hAB⟩ := iterated_operator_reduces_h_power_n_times h_lev_derivation b (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) _ _ h_twisted_deriv_eq i
        (p - i - 1 + 1) (by omega)
        (auxiliary_poly_b p b (binomial_gap_polynomial a b x) * ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) * auxiliary_poly_b p b (binomial_gap_polynomial a b x) ^ j)
        ⟨0, _, by rw [mul_zero, zero_add]⟩
      exact ring_hom_vanishes_on_decomposition ε z _ _ h_eps_mul_le h_house_bound_2 aux_poly_eval_zero_2 _ _ ⟨A, B', hAB⟩
    rw [hB0, add_zero]
    obtain ⟨t, ht⟩ := iterated_derivative_of_power_times_poly (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) i g
    rw [eq_add_of_sub_eq ht, map_add, map_mul, h_house_bound_2, zero_mul, zero_add]
  have htop := ring_hom_iterated_operator_factorization h_lev_derivation b ε z h_eps_mul_le i s Q ideal_restriction_norm_bound
  rw [hε]
  intro h0
  rw [h0, mul_zero, complex_sign_to_zmod2] at htop
  obtain ⟨u, hu⟩ : ∃ u : mv_poly_ring_weighted_homogeneity_frobenius_approximation p, u = pderiv 0 (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) ^ p := ⟨_, rfl⟩
  obtain ⟨v, boolean_component_weight⟩ : ∃ v : mv_poly_ring_weighted_homogeneity_frobenius_approximation p, v = C (b : base_ring_p p) * X 1 ^ p * reduce_frobenius_defect p (binomial_gap_polynomial a b x) := ⟨_, rfl⟩
  have h_aux_poly_eq : auxiliary_poly_b p b (binomial_gap_polynomial a b x) = Polynomial.C u * Polynomial.X + Polynomial.C v := by
    rw [hu, boolean_component_weight]; rfl
  have hu0 : u ≠ 0 := by
    rw [hu, hpd]
    exact pow_ne_zero _ (mul_ne_zero (fun h0 => hc (C_eq_zero.1 h0)) (pow_ne_zero _ (X_ne_zero _)))
  have huw : u.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (p • ((b - 1) • bounded_height_framework.diophantine_approximation_bounds_2.wt a b 0)) := by
    rw [hu, hpd]
    exact (scalar_mul_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3
      ((isWeightedHomogeneous_X (base_ring_p p) (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) 0).pow (b - 1)) _).pow p
  have hvw : v.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (p • ((b - 1) • bounded_height_framework.diophantine_approximation_bounds_2.wt a b 0) + p * (a + b)) := by
    rw [boolean_component_weight]
    refine weighted_homogeneous_congr ((scalar_mul_weighted_homogeneous_weighted_homogeneity_frobenius_approximation_3
      ((isWeightedHomogeneous_X (base_ring_p p) (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) 1).pow p) _).mul
      (map_weighted_homogeneous _ (frobenius_weighted_homogeneous p h_l_zero))) ?_
    exact nat_degree_identity p a b hb
  obtain ⟨N, hN⟩ : ∃ N, N = (Polynomial.C s * Q).natDegree := ⟨_, rfl⟩
  have exp_nilpotent_intertiner := taylor_coefficient_identity u v hu0 (Polynomial.C s * Q) n c (by rw [heq, h_aux_poly_eq])
  rw [← hN] at exp_nilpotent_intertiner
  have hG : s * ∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k) =
      reduce_phi_mod_p p (binomial_gap_polynomial a b x) ^ i * (u ^ N * g) := by
    have e1 : s * ∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k) =
        ∑ k ∈ Finset.range (N + 1), (Polynomial.C s * Q).coeff k * (-v) ^ k * u ^ (N - k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_C_mul]; ring
    rw [e1, ← exp_nilpotent_intertiner, hg']
    ring
  have h_poly_weight_bounded := hs.mul (weighted_homogeneous_sum_preservation (N := N) hQ huw hvw)
  rw [hG] at h_poly_weight_bounded
  obtain ⟨e', h_nested_poly_bounded⟩ := iterated_partial_derivative_preserves_weighted_homogeneity i h_poly_weight_bounded
  obtain ⟨t, ht⟩ := iterated_derivative_of_power_times_poly (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) i (u ^ N * g)
  have h_normalized_ratio : eval z ((⇑(pderiv 0 : Derivation (base_ring_p p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p)))^[i]
      (reduce_phi_mod_p p (binomial_gap_polynomial a b x) ^ i * (u ^ N * g))) = 0 := by
    rw [eq_add_of_sub_eq ht, map_add, map_mul, h_house_bound_2, zero_mul, zero_add,
      show (i.factorial : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * pderiv 0 (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) ^ i * (u ^ N * g) =
        (i.factorial : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * pderiv 0 (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) ^ i * g * u ^ N by ring,
      map_mul, htop, zero_mul]
  have hF : reduce_phi_mod_p p (binomial_gap_polynomial a b x) ∣ (⇑(pderiv 0 : Derivation (base_ring_p p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p)))^[i]
      (reduce_phi_mod_p p (binomial_gap_polynomial a b x) ^ i * (u ^ N * g)) := by
    rw [h_reduce_phi]
    rw [h_reduce_phi] at h_normalized_ratio h_nested_poly_bounded
    exact weighted_homogeneous_divisibility_weighted_homogeneity_frobenius_approximation hb hab z (by rw [hz]; exact h_x_ne_zero_2) (by rw [hz]; exact h_x1_ne_zero) h_nested_poly_bounded h_normalized_ratio
  have log_bound : reduce_phi_mod_p p (binomial_gap_polynomial a b x) ∣ (i.factorial : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * pderiv 0 (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) ^ i * (u ^ N * g) := by
    have := dvd_sub hF ⟨t, ht⟩
    rwa [sub_sub_cancel] at this
  have h_degree_cond : (i.factorial : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * pderiv 0 (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) ^ i * (u ^ N * g) =
      X 0 ^ ((b - 1) * (i + p * N)) *
        (C ((i.factorial : base_ring_p p) * ((b : base_ring_p p) * ((x 1 : ℤ) : base_ring_p p) ^ a) ^ (i + p * N)) * g) := by
    obtain ⟨k, hk⟩ : ∃ k, k = i + p * N := ⟨_, rfl⟩
    have e1 : pderiv 0 (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) ^ i * u ^ N =
        (C ((b : base_ring_p p) * ((x 1 : ℤ) : base_ring_p p) ^ a) * X 0 ^ (b - 1)) ^ k := by
      rw [hu, hpd, ← pow_mul, ← pow_add, hk]
    have e2 : (C ((b : base_ring_p p) * ((x 1 : ℤ) : base_ring_p p) ^ a) * X 0 ^ (b - 1) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) ^ k =
        C (((b : base_ring_p p) * ((x 1 : ℤ) : base_ring_p p) ^ a) ^ k) * X 0 ^ ((b - 1) * k) := by
      rw [mul_pow, ← map_pow, ← pow_mul]
    rw [← hk, map_mul, map_natCast]
    calc (i.factorial : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * pderiv 0 (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) ^ i * (u ^ N * g)
        = (i.factorial : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * (pderiv 0 (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) ^ i * u ^ N) * g := by ring
      _ = (i.factorial : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) * (C (((b : base_ring_p p) * ((x 1 : ℤ) : base_ring_p p) ^ a) ^ k) * X 0 ^ ((b - 1) * k)) * g := by
        rw [e1, e2]
      _ = _ := by ring
  rw [h_degree_cond] at log_bound
  have hfac : (i.factorial : base_ring_p p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (base_ring_p p) p, hp.dvd_factorial]
    omega
  have h_g_ratio : reduce_phi_mod_p p (binomial_gap_polynomial a b x) ∣ g := by
    have h1 := cancel_X0_power_divisibility hX _ log_bound
    exact (IsUnit.dvd_mul_left ((Ne.isUnit (mul_ne_zero hfac (pow_ne_zero _ hc))).map C)).1 h1
  apply hnot
  refine ⟨s, w, n, c, hs, hrel, fun j => ?_, heq⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Nat.mul_zero, Nat.sub_zero, pow_succ, hg']
    exact mul_dvd_mul_left _ h_g_ratio
  · have hpj : p ≤ p * j := Nat.le_mul_of_pos_right p hj
    rw [show i + 1 - p * j = 0 by omega, pow_zero]
    exact one_dvd _

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
