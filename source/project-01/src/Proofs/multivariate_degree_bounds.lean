import Mathlib
import Proofs.matrix_derivation_solution
import Proofs.derivation_explicit_vectors
import Proofs.polynomial_degree_bounds_8
import Proofs.pderiv_degree_bounds
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.M

namespace total_degree_bounds_2

open MvPolynomial elliptic_torsion_conjecture elliptic_torsion_conjecture.E

section filtered_ring_structure_witt_verschiebung_filtration

variable {σ τ R : Type*} [CommRing R]

theorem degree_bound_with_log_term {S : Type*} [CommRing S] (f : R →+* S) (p : MvPolynomial σ R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  classical
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f p)

theorem bind1_totalDegree_le (g : σ → MvPolynomial τ R) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (p : MvPolynomial σ R) : (bind₁ g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow (g i) (s i)).trans
    (Nat.mul_le_mul_left _ (hg i))) ?_
  simp only [mul_one]
  exact le_totalDegree hs

theorem add_totalDegree_le_max {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a + b).totalDegree ≤ max p q :=
  (totalDegree_add a b).trans (max_le_max ha hb)

theorem sub_totalDegree_le_max {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a - b).totalDegree ≤ max p q :=
  (totalDegree_sub a b).trans (max_le_max ha hb)

theorem mul_totalDegree_le_add {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a * b).totalDegree ≤ p + q :=
  (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

theorem neg_totalDegree_le {a : MvPolynomial σ R} {p : ℕ} (ha : a.totalDegree ≤ p) : (-a).totalDegree ≤ p := by
  rw [totalDegree_neg]; exact ha

theorem totalDegree_pow_le_mul {a : MvPolynomial σ R} {p : ℕ} (n : ℕ) (ha : a.totalDegree ≤ p) :
    (a ^ n).totalDegree ≤ n * p :=
  (totalDegree_pow a n).trans (Nat.mul_le_mul_left n ha)

theorem totalDegree_X_le_one (i : σ) : (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  classical
  refine (totalDegree_monomial_le _ _).trans ?_
  simp

theorem totalDegree_ofNat_le_zero (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [← map_ofNat C n, totalDegree_C]

theorem totalDegree_one_le_zero : (1 : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [totalDegree_one]

theorem root_factorization : (0 : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [totalDegree_zero]

end filtered_ring_structure_witt_verschiebung_filtration

theorem totalDegree_e_le_two (i : Fin 5) : (e ℤ (X i)).totalDegree ≤ 2 := by
  rw [explicit_xi_derivations.e_k_Xi_in_terms_of_X]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact root_factorization.trans (by norm_num)
  · exact root_factorization.trans (by norm_num)
  · exact (sub_totalDegree_le_max (totalDegree_pow_le_mul 2 (totalDegree_X_le_one _)) (totalDegree_X_le_one _)).trans (by norm_num)
  · exact (mul_totalDegree_le_add (totalDegree_ofNat_le_zero _) (sub_totalDegree_le_max (mul_totalDegree_le_add (totalDegree_X_le_one _) (totalDegree_X_le_one _)) (totalDegree_X_le_one _))).trans (by norm_num)
  · exact (mul_totalDegree_le_add (totalDegree_ofNat_le_zero _) (sub_totalDegree_le_max (mul_totalDegree_le_add (totalDegree_X_le_one _) (totalDegree_X_le_one _)) (totalDegree_pow_le_mul 2 (totalDegree_X_le_one _)))).trans (by norm_num)

theorem totalDegree_h_le_two (i : Fin 5) : (h ℤ (X i)).totalDegree ≤ 2 := by
  rw [explicit_xi_derivations.h_k_Xi_in_terms_of_X]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact root_factorization.trans (by norm_num)
  · exact root_factorization.trans (by norm_num)
  · exact (mul_totalDegree_le_add (totalDegree_ofNat_le_zero _) (totalDegree_X_le_one _)).trans (by norm_num)
  · exact (mul_totalDegree_le_add (totalDegree_ofNat_le_zero _) (totalDegree_X_le_one _)).trans (by norm_num)
  · exact (mul_totalDegree_le_add (totalDegree_ofNat_le_zero _) (totalDegree_X_le_one _)).trans (by norm_num)

theorem totalDegree_le_two_total_degree_bounds_4_2 (i : Fin 5) : (d_dx2 ℤ (X i)).totalDegree ≤ 2 := by
  rw [explicit_xi_derivations.k_Xi_in_terms_of_X]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact root_factorization.trans (by norm_num)
  · exact root_factorization.trans (by norm_num)
  · exact totalDegree_one_le_zero.trans (by norm_num)
  · exact root_factorization.trans (by norm_num)
  · exact root_factorization.trans (by norm_num)

theorem totalDegree_le_two_total_degree_bounds_4_3 (m i : Fin 3) : (derivation_matrix_on_polynomials ℤ m i).totalDegree ≤ 2 := by
  simp only [derivation_matrix_on_polynomials, Matrix.of_apply]
  fin_cases m
  · exact totalDegree_e_le_two _
  · exact totalDegree_h_le_two _
  · exact totalDegree_le_two_total_degree_bounds_4_2 _

theorem totalDegree_adjugate_3x3_le_double {σ R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) (MvPolynomial σ R)) (c : ℕ)
    (h : ∀ i j, (M i j).totalDegree ≤ c) (m i : Fin 3) : (M.adjugate m i).totalDegree ≤ c + c := by
  rw [Matrix.adjugate_fin_three]
  fin_cases m <;> fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one,
    Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact (sub_totalDegree_le_max (mul_totalDegree_le_add (h _ _) (h _ _)) (mul_totalDegree_le_add (h _ _) (h _ _))).trans (max_self _).le
  · exact (add_totalDegree_le_max (neg_totalDegree_le (mul_totalDegree_le_add (h _ _) (h _ _))) (mul_totalDegree_le_add (h _ _) (h _ _))).trans (max_self _).le
  · exact (sub_totalDegree_le_max (mul_totalDegree_le_add (h _ _) (h _ _)) (mul_totalDegree_le_add (h _ _) (h _ _))).trans (max_self _).le
  · exact (add_totalDegree_le_max (neg_totalDegree_le (mul_totalDegree_le_add (h _ _) (h _ _))) (mul_totalDegree_le_add (h _ _) (h _ _))).trans (max_self _).le
  · exact (sub_totalDegree_le_max (mul_totalDegree_le_add (h _ _) (h _ _)) (mul_totalDegree_le_add (h _ _) (h _ _))).trans (max_self _).le
  · exact (add_totalDegree_le_max (neg_totalDegree_le (mul_totalDegree_le_add (h _ _) (h _ _))) (mul_totalDegree_le_add (h _ _) (h _ _))).trans (max_self _).le
  · exact (sub_totalDegree_le_max (mul_totalDegree_le_add (h _ _) (h _ _)) (mul_totalDegree_le_add (h _ _) (h _ _))).trans (max_self _).le
  · exact (add_totalDegree_le_max (neg_totalDegree_le (mul_totalDegree_le_add (h _ _) (h _ _))) (mul_totalDegree_le_add (h _ _) (h _ _))).trans (max_self _).le
  · exact (sub_totalDegree_le_max (mul_totalDegree_le_add (h _ _) (h _ _)) (mul_totalDegree_le_add (h _ _) (h _ _))).trans (max_self _).le

theorem totalDegree_adjugate_le_four (m i : Fin 3) : ((derivation_matrix_on_polynomials ℤ).adjugate m i).totalDegree ≤ 4 :=
  totalDegree_adjugate_3x3_le_double (derivation_matrix_on_polynomials ℤ) 2 totalDegree_le_two_total_degree_bounds_4_3 m i

theorem totalDegree_D_le_three (i : Fin 5) : (D ℤ (X i : mv_poly_fin5 ℤ)).totalDegree ≤ 3 :=
  (elliptic_torsion_conjecture.G.polynomial_degree_and_norm_bounds.d_operator_degree_bound (X i)).trans (by have := totalDegree_X_le_one (R := ℤ) i; omega)

theorem totalDegree_le_three : (second_deriv_exists_at ℤ).totalDegree ≤ 3 :=
  (sub_totalDegree_le_max (totalDegree_pow_le_mul 3 (totalDegree_X_le_one (R := ℤ) (3 : Fin 5))) (totalDegree_pow_le_mul 2 (totalDegree_X_le_one (R := ℤ) (4 : Fin 5)))).trans (by norm_num)

theorem parametrized_family_existence {slash_automatic_continuation_factor : Type*} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor] (d : Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor) {n : ℕ}
    (η : Fin n → slash_automatic_continuation_factor) (P : MvPolynomial (Fin n) ℤ) :
    d (aeval η P) = ∑ j, aeval η (pderiv j P) * d (η j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X, map_add,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]

end total_degree_bounds_2

end elliptic_torsion_conjecture.M

namespace elliptic_torsion_conjecture.M

namespace total_degree_bounds_2

open MvPolynomial elliptic_torsion_conjecture elliptic_torsion_conjecture.E

theorem iff_matrix_eq {K : Type*} [Field K] [CharZero K] (d : Derivation ℚ K K) (y : Fin 5 → K) (n : Fin 3 → K) :
    derivation_evaluation_identity_matrix_derivation_solution d y n ↔ Matrix.vecMul n ((derivation_matrix_on_polynomials ℤ).map (aeval y)) =
      fun i => d (y (variable_index_map_matrix_derivation_solution i)) - d (y 0) * aeval y (D ℤ (X (variable_index_map_matrix_derivation_solution i))) := by
  simp only [derivation_evaluation_identity_matrix_derivation_solution, funext_iff, Matrix.vecMul, dotProduct, Matrix.map_apply, derivation_matrix_on_polynomials, Matrix.of_apply]
  constructor
  · intro h i
    rw [h i]
    ring
  · intro h i
    linear_combination -(h i)

theorem det_eq_24 (K : Type*) [Field K] (y : Fin 5 → K) :
    ((derivation_matrix_on_polynomials ℤ).map (aeval y)).det = 24 * aeval y (second_deriv_exists_at ℤ) := by
  have h := RingHom.map_det (aeval y).toRingHom (derivation_matrix_on_polynomials ℤ)
  rw [equivariant_matrix_construction_matrix_derivation_solution ℤ] at h
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_ofNat] at h
  rw [h]
  rfl

end total_degree_bounds_2

open MvPolynomial elliptic_torsion_conjecture elliptic_torsion_conjecture.E

theorem unique_solution_existence : unique_solution_existence_for_derivation_system := by
  intro K _ _ d y hy
  classical
  set A := (derivation_matrix_on_polynomials ℤ).map (aeval y) with hA
  have det_bound_divisibility : IsUnit A.det := by
    rw [hA, total_degree_bounds_2.det_eq_24]
    exact (mul_ne_zero (by norm_num) hy).isUnit
  set r : Fin 3 → K := fun i => d (y (variable_index_map_matrix_derivation_solution i)) - d (y 0) * aeval y (D ℤ (X (variable_index_map_matrix_derivation_solution i))) with hr
  refine ⟨Matrix.vecMul r A⁻¹, ?_, ?_⟩
  · show derivation_evaluation_identity_matrix_derivation_solution d y (Matrix.vecMul r A⁻¹)
    rw [total_degree_bounds_2.iff_matrix_eq, ← hA, ← hr, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ det_bound_divisibility,
      Matrix.vecMul_one]
  · intro n hn
    change derivation_evaluation_identity_matrix_derivation_solution d y n at hn
    rw [total_degree_bounds_2.iff_matrix_eq, ← hA, ← hr] at hn
    rw [← hn, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ det_bound_divisibility, Matrix.vecMul_one]

namespace total_degree_bounds_2

theorem index_type_constructor {slash_automatic_continuation_factor : Type*} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor] (d : Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor) (η : Fin 10 → slash_automatic_continuation_factor)
    (Δ : slash_automatic_continuation_factor) (hΔ : Δ ≠ 0) (G : Fin 10 → MvPolynomial (Fin 10) ℚ) (c : ℕ)
    (hG : ∀ j, (G j).totalDegree ≤ c) (d_hyp : ∀ j, Δ * d (η j) = aeval η (G j))
    (L : Fin 5 → MvPolynomial (Fin 10) ℤ) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (local_cont_diff_congruence : aeval (fun i => aeval η (L i)) (second_deriv_exists_at ℤ) ≠ 0) (n : Fin 3 → slash_automatic_continuation_factor)
    (hn : derivation_evaluation_identity_matrix_derivation_solution d (fun i => aeval η (L i)) n) (k : Fin 3) :
    ∃ N : MvPolynomial (Fin 10) ℚ, N.totalDegree ≤ c + 8 ∧
      n k = aeval η N / (Δ * aeval (fun i => aeval η (L i)) (second_deriv_exists_at ℤ)) := by
  classical
  set y : Fin 5 → slash_automatic_continuation_factor := fun i => aeval η (L i) with hy
  let HP : MvPolynomial (Fin 10) ℤ → MvPolynomial (Fin 10) ℚ :=
    fun P => ∑ j, map (algebraMap ℤ ℚ) (pderiv j P) * G j
  have h_sum_bound_25 : ∀ P, aeval η (HP P) = Δ * d (aeval η P) := by
    intro P
    simp only [HP, map_sum, map_mul, aeval_map_algebraMap, parametrized_family_existence, Finset.mul_sum, ← d_hyp]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have total_degree_bound_8 : ∀ P, (HP P).totalDegree ≤ P.totalDegree + c := by
    intro P
    refine totalDegree_finsetSum_le fun j _ => (mul_totalDegree_le_add ((degree_bound_with_log_term _ _).trans ?_) (hG j))
    exact (elliptic_torsion_conjecture.E.iterated_derivative_bounds.total_degree_pderiv_le j P).trans (Nat.sub_le _ _)
  have aeval_homogeneous_scaling_independence_valuation : ∀ Q : mv_poly_fin5 ℤ, aeval y Q = aeval η (map (algebraMap ℤ ℚ) (bind₁ L Q)) := by
    intro Q
    rw [aeval_map_algebraMap, aeval_bind₁]
  set A := (derivation_matrix_on_polynomials ℤ).map (aeval y) with hA
  have discrete_gaussian_lattice := (iff_matrix_eq d y n).1 hn
  rw [← hA] at discrete_gaussian_lattice
  have key : Matrix.vecMul (Matrix.vecMul n A) A.adjugate = A.det • n := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  rw [discrete_gaussian_lattice, hA, det_eq_24] at key
  have hadj : ((derivation_matrix_on_polynomials ℤ).map (aeval y)).adjugate = (derivation_matrix_on_polynomials ℤ).adjugate.map (aeval y) := by
    have := RingHom.map_adjugate (aeval y).toRingHom (derivation_matrix_on_polynomials ℤ)
    exact this.symm
  rw [hadj] at key
  have hk := congrFun key k
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hk
  refine ⟨C (1 / 24 : ℚ) * ∑ i : Fin 3, (HP (L (variable_index_map_matrix_derivation_solution i)) - HP (L 0) *
      map (algebraMap ℤ ℚ) (bind₁ L (D ℤ (X (variable_index_map_matrix_derivation_solution i))))) * map (algebraMap ℤ ℚ) (bind₁ L ((derivation_matrix_on_polynomials ℤ).adjugate i k)), ?_, ?_⟩
  · refine (mul_totalDegree_le_add (totalDegree_C _).le (?_ : _ ≤ c + 8)).trans (by omega)
    refine totalDegree_finsetSum_le fun i _ => ?_
    refine (mul_totalDegree_le_add (sub_totalDegree_le_max (total_degree_bound_8 _) (mul_totalDegree_le_add (total_degree_bound_8 _) ((degree_bound_with_log_term _ _).trans
      ((bind1_totalDegree_le L hL _).trans (totalDegree_D_le_three _))))) ((degree_bound_with_log_term _ _).trans
      ((bind1_totalDegree_le L hL _).trans (totalDegree_adjugate_le_four _ _)))).trans ?_
    have h1 := hL (variable_index_map_matrix_derivation_solution i)
    have h0 := hL 0
    omega
  · rw [eq_div_iff (mul_ne_zero hΔ local_cont_diff_congruence)]
    simp only [map_mul, map_sum, map_sub, aeval_C, h_sum_bound_25, ← aeval_homogeneous_scaling_independence_valuation]
    have hsum : ∑ x : Fin 3, (Δ * d (aeval η (L (variable_index_map_matrix_derivation_solution x))) - Δ * d (aeval η (L 0)) *
        aeval y (D ℤ (X (variable_index_map_matrix_derivation_solution x)))) * aeval y ((derivation_matrix_on_polynomials ℤ).adjugate x k) =
        Δ * (24 * aeval y (second_deriv_exists_at ℤ) * n k) := by
      rw [← hk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum]
    simp only [map_div₀, map_one, map_ofNat]
    field_simp

end total_degree_bounds_2

theorem derivation_represented_by_polynomial_implies_derivative_solution_membership (reduction_coordinate_height_dichotomy : elliptic_torsion_conjecture.E.derivation_represented_by_polynomial_field_extension_existence_3_2) : derivative_solution_membership_in_set := by
  intro F _ _ x z δ ξ lam mu m slash_automatic_continuation_factor _ _ η d i hδ hS hG hu hi hD
  have hs_component := hS.2.2.2.1
  have hLP := hS.2.1
  have hu' := hu
  simp only [psi_alpha] at hu'
  have hq := right_ne_zero_of_mul hu'
  have hy := right_ne_zero_of_mul (left_ne_zero_of_mul hu')
  have hΔ := left_ne_zero_of_mul (left_ne_zero_of_mul hu')
  have hE := reduction_coordinate_height_dichotomy F slash_automatic_continuation_factor z δ ξ m η d i (by omega) hs_component hG hΔ hi hD
  choose G h_log_height_bound_17 const_fn_bound using hE
  have h_total_degree_2 : ∀ L : Fin 5 → MvPolynomial (Fin 10) ℤ, (∀ i, (L i).totalDegree ≤ 1) →
      (map (algebraMap ℤ ℚ) (bind₁ L (second_deriv_exists_at ℤ))).totalDegree ≤ 3 := fun L hL =>
    (total_degree_bounds_2.degree_bound_with_log_term _ _).trans ((total_degree_bounds_2.bind1_totalDegree_le L hL _).trans total_degree_bounds_2.totalDegree_le_three)
  have hl_eq_weight_inv : ∀ i : Fin 5, (lam (Fin.castAdd 5 i)).totalDegree ≤ 1 :=
    fun i => ((hLP.1 _).1).totalDegree_le
  have h_l_exists_3 : ∀ i : Fin 5, (lam (Fin.natAdd 5 i)).totalDegree ≤ 1 :=
    fun i => ((hLP.1 _).1).totalDegree_le
  refine ⟨fun n hn k => ?_, fun n hn k => ?_⟩
  · obtain ⟨N, hN, h_cast_left⟩ := total_degree_bounds_2.index_type_constructor d η _ hΔ G (10 * δ) h_log_height_bound_17 const_fn_bound _ hl_eq_weight_inv hy n hn k
    refine ⟨N * map (algebraMap ℤ ℚ) (bind₁ (fun i => lam (Fin.natAdd 5 i)) (second_deriv_exists_at ℤ)), ?_, ?_⟩
    · exact (total_degree_bounds_2.mul_totalDegree_le_add hN (h_total_degree_2 _ h_l_exists_3)).trans (by omega)
    · have e1 : evaluate_lam_first_half lam η = fun i => aeval η (lam (Fin.castAdd 5 i)) := rfl
      have e2 : evaluate_lam_second_half lam η = fun i => aeval η (lam (Fin.natAdd 5 i)) := rfl
      rw [h_cast_left, pow_one, psi_alpha, map_mul, aeval_map_algebraMap, aeval_bind₁]
      rw [e1] at hy
      rw [e2] at hq
      rw [e1, e2]
      field_simp
  · obtain ⟨N, hN, h_cast_left⟩ := total_degree_bounds_2.index_type_constructor d η _ hΔ G (10 * δ) h_log_height_bound_17 const_fn_bound _ h_l_exists_3 hq n hn k
    refine ⟨N * map (algebraMap ℤ ℚ) (bind₁ (fun i => lam (Fin.castAdd 5 i)) (second_deriv_exists_at ℤ)), ?_, ?_⟩
    · exact (total_degree_bounds_2.mul_totalDegree_le_add hN (h_total_degree_2 _ hl_eq_weight_inv)).trans (by omega)
    · have e1 : evaluate_lam_first_half lam η = fun i => aeval η (lam (Fin.castAdd 5 i)) := rfl
      have e2 : evaluate_lam_second_half lam η = fun i => aeval η (lam (Fin.natAdd 5 i)) := rfl
      rw [h_cast_left, pow_one, psi_alpha, map_mul, aeval_map_algebraMap, aeval_bind₁]
      rw [e1] at hy
      rw [e2] at hq
      rw [e1, e2]
      field_simp

end elliptic_torsion_conjecture.M
