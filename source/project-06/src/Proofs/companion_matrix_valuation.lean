module
public import Proofs.teichmuller_lift_construction
public import Proofs.fast_growing_iterate_bounds
public import Proofs.symmetric_poly_identity
public import Proofs.companion_matrix_content
public import Proofs.polynomial_l1_norm_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization

namespace companion_matrix_valuation
open scoped Matrix
open bounded_height_framework.V.algebraic_independence_bounding.size_bound_class.algebraic_sum_product_matrix (degree_add_height_degree_bounds_2 product_degree_bound_homogenization_degree_bounds_2 integrality_degree_monotone_polynomial_homogenization_lift zero_has_property one_has_property)

theorem vgt_sum_finite {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, main_estimates_and_descent g (f i)) :
    main_estimates_and_descent (g + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(MvPolynomial.totalDegree_finsetSum s f).trans (Finset.sup_le fun i hi => (hf i hi).1.trans
    (Nat.le_add_right _ _)), ?_⟩
  have h := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_l1_norm_finset_sum_le s f
  have h' : ∑ i ∈ s, bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs (f i) ≤ s.card * 2 ^ g := by
    have h₂ := Finset.sum_le_card_nsmul s (fun i => bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs (f i)) (2 ^ g) fun i hi => (hf i hi).2
    rwa [smul_eq_mul] at h₂
  have hc : s.card ≤ 2 ^ s.card := (Nat.lt_two_pow_self).le
  calc _ ≤ s.card * 2 ^ g := h.trans h'
    _ ≤ 2 ^ s.card * 2 ^ g := Nat.mul_le_mul_right _ hc
    _ = 2 ^ (g + s.card) := by rw [pow_add, mul_comm]

theorem valuation_nat_constant {σ : Type} (n : ℕ) : main_estimates_and_descent n (n : MvPolynomial σ ℤ) := by
  have h : (n : MvPolynomial σ ℤ) = ∑ _i ∈ Finset.range n, 1 := by simp
  rw [h]
  simpa using vgt_sum_finite (Finset.range n) (fun _ => (1 : MvPolynomial σ ℤ)) fun _ _ => one_has_property 0

theorem mvpoly_variable_satisfies {σ : Type} (i : σ) : main_estimates_and_descent 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [MvPolynomial.totalDegree_X], ?_⟩
  simp [MvPolynomial.support_X]

theorem degree_neg_height_degree_bounds_2 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) : main_estimates_and_descent g (-P) := by
  refine ⟨by rw [MvPolynomial.totalDegree_neg]; exact hP.1, ?_⟩
  have h := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_l1_norm_neg P
  unfold bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs at h
  rw [h]
  exact hP.2

theorem height_matrix_product {σ : Type} {N a b : ℕ} {A B : Matrix (Fin N) (Fin N) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, main_estimates_and_descent a (A i j)) (hB : ∀ i j, main_estimates_and_descent b (B i j)) (i k : Fin N) : main_estimates_and_descent (a + b + N) ((A * B) i k) := by
  rw [Matrix.mul_apply]
  simpa using vgt_sum_finite Finset.univ (fun j => A i j * B j k) fun j _ => product_degree_bound_homogenization_degree_bounds_2 (hA i j) (hB j k)

def variable_or_one (N k : ℕ) : MvPolynomial (Fin N) ℤ := if h : k < N then MvPolynomial.X ⟨k, h⟩ else 1

def companion_matrix_companion_matrix_valuation (N : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N) ℤ) :=
  fun i k => if (i : ℕ) + 1 = k then 1 else if (i : ℕ) + 1 = N then -MvPolynomial.X k else 0

def polynomial_matrix_sum (N : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N) ℤ) :=
  fun i j => ∑ k ∈ Finset.range (N + 1), (k * variable_or_one N k) * (companion_matrix_companion_matrix_valuation N ^ k) i j

def trace_power (N E : ℕ) : MvPolynomial (Fin N) ℤ := (polynomial_matrix_sum N ^ E).trace

theorem variable_or_one_valuation (N k : ℕ) : main_estimates_and_descent 1 (variable_or_one N k) := by
  unfold variable_or_one
  split_ifs
  · exact mvpoly_variable_satisfies _
  · exact one_has_property 1

theorem companion_matrix_valuation_2 (N : ℕ) (i k : Fin N) : main_estimates_and_descent 1 (companion_matrix_companion_matrix_valuation N i k) := by
  unfold companion_matrix_companion_matrix_valuation
  split_ifs
  · exact one_has_property 1
  · exact degree_neg_height_degree_bounds_2 (mvpoly_variable_satisfies k)
  · exact zero_has_property 1

theorem companion_power_valuation (N k : ℕ) (i j : Fin N) :
    main_estimates_and_descent (k * (N + 1)) ((companion_matrix_companion_matrix_valuation N ^ k) i j) := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact one_has_property _
    · exact zero_has_property _
  | succ k ih =>
    rw [pow_succ]
    have h := height_matrix_product (fun i j => ih i j) (companion_matrix_valuation_2 N) i j
    exact integrality_degree_monotone_polynomial_homogenization_lift (by ring_nf; omega) h

theorem polynomial_matrix_valuation (N : ℕ) (i j : Fin N) :
    main_estimates_and_descent ((N + 1) * (N + 1) + (N + 1)) (polynomial_matrix_sum N i j) := by
  unfold polynomial_matrix_sum
  have h := vgt_sum_finite (g := (N + 1) * (N + 1)) (Finset.range (N + 1))
    (fun k => ((k : MvPolynomial (Fin N) ℤ) * variable_or_one N k) * (companion_matrix_companion_matrix_valuation N ^ k) i j) fun k hk => by
      have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine integrality_degree_monotone_polynomial_homogenization_lift ?_ (product_degree_bound_homogenization_degree_bounds_2 (product_degree_bound_homogenization_degree_bounds_2 (valuation_nat_constant k) (variable_or_one_valuation N k))
        (companion_power_valuation N k i j))
      nlinarith
  simpa using h

theorem polynomial_matrix_power_valuation (N E : ℕ) (i j : Fin N) :
    main_estimates_and_descent (E * ((N + 1) * (N + 1) + (N + 1) + N)) ((polynomial_matrix_sum N ^ E) i j) := by
  induction E generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact one_has_property _
    · exact zero_has_property _
  | succ E ih =>
    rw [pow_succ]
    have h := height_matrix_product (fun i j => ih i j) (polynomial_matrix_valuation N) i j
    exact integrality_degree_monotone_polynomial_homogenization_lift (by ring_nf; omega) h

theorem trace_power_valuation (N E : ℕ) : main_estimates_and_descent (E * ((N + 1) * (N + 1) + (N + 1) + N) + N) (trace_power N E) := by
  unfold trace_power Matrix.trace
  simpa using vgt_sum_finite Finset.univ (fun i => (polynomial_matrix_sum N ^ E).diag i) fun i _ =>
    polynomial_matrix_power_valuation N E i i


theorem companion_matrix_eigenvalue {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (variable_or_one N k) * t ^ k = 0) :
    (companion_matrix_companion_matrix_valuation N).map φ *ᵥ (fun k : Fin N => t ^ (k : ℕ)) = t • fun k : Fin N => t ^ (k : ℕ) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hd : (i : ℕ) + 1 = N
  · have hk : ∀ k : Fin N, φ (companion_matrix_companion_matrix_valuation N i k) * t ^ (k : ℕ) = -(φ (MvPolynomial.X k) * t ^ (k : ℕ)) := by
      intro k
      have kernel_nonzero : (i : ℕ) + 1 ≠ k := by omega
      simp only [companion_matrix_companion_matrix_valuation, kernel_nonzero, eq_true hd, ↓reduceIte, map_neg, neg_mul]
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_neg_distrib]
    have hsum : ∑ k : Fin N, φ (MvPolynomial.X k) * t ^ (k : ℕ) =
        ∑ k ∈ Finset.range N, φ (variable_or_one N k) * t ^ k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => φ (variable_or_one N k) * t ^ k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [variable_or_one, k.isLt]
    have hN : variable_or_one N N = 1 := by simp [variable_or_one]
    rw [Finset.sum_range_succ, hN, map_one, one_mul] at ht
    rw [hsum, ← pow_succ', hd]
    linear_combination -ht
  · have hlt : (i : ℕ) + 1 < N := by omega
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
    · simp [companion_matrix_companion_matrix_valuation, pow_succ,        mul_comm]
    · intro k _ hk
      have kernel_nonzero : (i : ℕ) + 1 ≠ k := fun h => hk (Fin.ext h.symm)
      simp [companion_matrix_companion_matrix_valuation, kernel_nonzero, hd]
    · simp

theorem companion_matrix_power_eigenvalue {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (variable_or_one N k) * t ^ k = 0) (k : ℕ) :
    ((companion_matrix_companion_matrix_valuation N).map φ) ^ k *ᵥ (fun j : Fin N => t ^ (j : ℕ)) = t ^ k • fun j : Fin N => t ^ (j : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, companion_matrix_eigenvalue φ t ht, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

theorem derivative_companion_matrix_eigenvalue {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (variable_or_one N k) * t ^ k = 0) :
    (polynomial_matrix_sum N).map φ *ᵥ (fun j : Fin N => t ^ (j : ℕ)) =
      (∑ k ∈ Finset.range (N + 1), (k : S) * φ (variable_or_one N k) * t ^ k) • fun j : Fin N => t ^ (j : ℕ) := by
  funext i
  have h := fun k => congrFun (companion_matrix_power_eigenvalue φ t ht k) i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  simp only [polynomial_matrix_sum, map_sum, map_mul, map_natCast, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := h k
  rw [← Matrix.map_pow] at hk
  simp only [Matrix.map_apply] at hk
  simp only [mul_assoc, ← Finset.mul_sum, hk]

theorem derivative_companion_matrix_power_eigenvalue {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (variable_or_one N k) * t ^ k = 0) (E : ℕ) :
    ((polynomial_matrix_sum N).map φ) ^ E *ᵥ (fun j : Fin N => t ^ (j : ℕ)) =
      (∑ k ∈ Finset.range (N + 1), (k : S) * φ (variable_or_one N k) * t ^ k) ^ E • fun j : Fin N => t ^ (j : ℕ) := by
  induction E with
  | zero => simp
  | succ E ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, derivative_companion_matrix_eigenvalue φ t ht, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

theorem trace_from_eigenvectors {R : Type} [CommRing R] [IsDomain R] {N : ℕ} (x : Fin N → R)
    (hx : Function.Injective x) (M : Matrix (Fin N) (Fin N) R) (w : Fin N → R)
    (hM : ∀ i, M *ᵥ (fun k : Fin N => x i ^ (k : ℕ)) = w i • fun k : Fin N => x i ^ (k : ℕ)) :
    M.trace = ∑ i, w i := by
  set V : Matrix (Fin N) (Fin N) R := (Matrix.vandermonde x).transpose
  have hV : M * V = V * Matrix.diagonal w := by
    ext k i
    have h := congrFun (hM i) k
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [V, Matrix.transpose_apply, Matrix.vandermonde_apply, h]
    ring
  have det_bound_divisibility : V.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hx
  refine mul_left_cancel₀ det_bound_divisibility ?_
  calc V.det * M.trace = (M * (V * V.adjugate)).trace := by
        rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    _ = (V * (Matrix.diagonal w * V.adjugate)).trace := by rw [← Matrix.mul_assoc, hV, Matrix.mul_assoc]
    _ = (Matrix.diagonal w * (V.adjugate * V)).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = V.det * ∑ i, w i := by
        rw [Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_diagonal,
          smul_eq_mul]

theorem derivative_eval_times_t {R : Type} [CommRing R] (p : Polynomial R) {n : ℕ} (hp : p.natDegree ≤ n) (t : R) :
    (Polynomial.derivative p).eval t * t = ∑ k ∈ Finset.range (n + 1), (k : R) * p.coeff k * t ^ k := by
  rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ (fun k => by simp) (n + 1) (by omega),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    ring

theorem aeval_power_sum_identity (N E : ℕ) :
    MvPolynomial.aeval (fun j : Fin N => (∏ i, (Polynomial.X - Polynomial.C (MvPolynomial.X i :
      MvPolynomial (Fin N) ℤ))).coeff j) (trace_power N E) = ∑ i, action_2 (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ) i ^ E := by
  set g : Polynomial (MvPolynomial (Fin N) ℤ) := ∏ i, (Polynomial.X - Polynomial.C (MvPolynomial.X i))
  set ψ : MvPolynomial (Fin N) ℤ →+* MvPolynomial (Fin N) ℤ :=
    (MvPolynomial.aeval fun j : Fin N => g.coeff j).toRingHom
  have total_coeff_degree : g.natDegree = N := by
    have h := Polynomial.natDegree_finsetProd_X_sub_C_eq_card Finset.univ
      (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ)
    rwa [Finset.card_univ, Fintype.card_fin] at h
  have hmonic : g.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hcoeff : ∀ k ∈ Finset.range (N + 1), ψ (variable_or_one N k) = g.coeff k := by
    intro k hk
    unfold variable_or_one
    split_ifs with h
    · simp [ψ]
    · have transition_bound : k = N := by simp at hk; omega
      have h1 := hmonic.coeff_natDegree
      rw [total_coeff_degree] at h1
      rw [transition_bound, map_one, h1]
  have bounded_integral_power_and_root : ∀ i, ∑ k ∈ Finset.range (N + 1), ψ (variable_or_one N k) * MvPolynomial.X i ^ k = 0 := by
    intro i
    rw [Finset.sum_congr rfl fun k hk => by rw [hcoeff k hk], ← Polynomial.eval_eq_sum_range' (by omega)]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h_inv_weight_sq : ∀ i, ∑ k ∈ Finset.range (N + 1), (k : MvPolynomial (Fin N) ℤ) * ψ (variable_or_one N k) *
      MvPolynomial.X i ^ k = action_2 MvPolynomial.X i := by
    intro i
    rw [action_2, derivative_eval_times_t g total_coeff_degree.le]
    exact Finset.sum_congr rfl fun k hk => by rw [hcoeff k hk]
  have pred_trace : ψ (trace_power N E) = (((polynomial_matrix_sum N).map ψ) ^ E).trace := by
    rw [trace_power, ← Matrix.map_pow]
    simp [Matrix.trace, map_sum]
  change ψ (trace_power N E) = _
  rw [pred_trace]
  refine trace_from_eigenvectors _ MvPolynomial.X_injective _ _ fun i => ?_
  rw [derivative_companion_matrix_power_eigenvalue ψ _ (bounded_integral_power_and_root i), h_inv_weight_sq i]

theorem tau_represents_power_sum_via_trace (N E : ℕ) : tau_represents_power_sum E (trace_power N E) := by
  intro S _ ε
  set c : Fin N → MvPolynomial (Fin N) ℤ := fun j =>
    (∏ i, (Polynomial.X - Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin N) ℤ))).coeff j
  have h_coeff_eq_6 : (fun j : Fin N => (∏ i, (Polynomial.X - Polynomial.C (ε i))).coeff j) =
      fun j => MvPolynomial.aeval ε (c j) := by
    funext j
    have h := symmetric_polynomial_identity.ring_hom_coeff_product_X_minus_C (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom
      MvPolynomial.X j
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.symm
  rw [h_coeff_eq_6, ← MvPolynomial.comp_aeval, AlgHom.comp_apply, aeval_power_sum_identity]
  simp only [map_sum, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := symmetric_polynomial_identity.ring_hom_commutes_with_ring_hom_coefficient_identities (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom
    MvPolynomial.X i
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
  rw [h]

theorem lift_double_iterate_lower_bound (N E : ℕ) :
    E * ((N + 1) * (N + 1) + (N + 1) + N) + N ≤ (N + E + 2) ^ (N + E + 2) := by
  rcases Nat.eq_zero_or_pos (N + E) with h | h
  · have hN : N = 0 := by omega
    have hE : E = 0 := by omega
    simp [hN, hE]
  · have h1 : (N + 1) * (N + 1) + (N + 1) + N ≤ (N + E + 2) * (N + E + 2) := by nlinarith
    have h2 : E * ((N + 1) * (N + 1) + (N + 1) + N) ≤ (N + E) * ((N + E + 2) * (N + E + 2)) :=
      Nat.mul_le_mul (by omega) h1
    have h3 : E * ((N + 1) * (N + 1) + (N + 1) + N) + N ≤ (N + E + 2) ^ 3 := by
      have h4 : (N + E + 2) ^ 3 = (N + E) * ((N + E + 2) * (N + E + 2)) + 2 * ((N + E + 2) * (N + E + 2)) := by ring
      rw [h4]
      nlinarith
    exact h3.trans (Nat.pow_le_pow_right (by omega) (by omega))

end companion_matrix_valuation

open companion_matrix_valuation in
theorem base_case_level_relation_implies_poly_integer_teichmuller_lift_construction_3 : companion_matrix_valuation := by
  intro G G' hG N E
  refine ⟨trace_power N E, bounded_height_framework.V.algebraic_independence_bounding.size_bound_class.algebraic_sum_product_matrix.integrality_degree_monotone_polynomial_homogenization_lift ?_ (trace_power_valuation N E), tau_represents_power_sum_via_trace N E⟩
  calc E * ((N + 1) * (N + 1) + (N + 1) + N) + N ≤ (N + E + 2) ^ (N + E + 2) := lift_double_iterate_lower_bound N E
    _ ≤ G (N + E) := hG.1.2 (N + E)
    _ ≤ iterated_99_composition G (N + E) := good_function_structure_probabilistic_independence_bounds.G_le_f_omega hG.1 (N + E)
    _ ≤ G' (N + E) := by simpa using hG.2 (N + E)

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
