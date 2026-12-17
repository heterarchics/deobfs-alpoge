module
public import Proofs.sylvester_module_height
public import Proofs.resultant_ring_map
public import Proofs.linear_factor_splits

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace spectral_character_approximation.lattice_gl2_resultant
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations spectral_character_approximation.coprime_polynomial_existence

variable {K : Type} [Field K]

def binomial_substitution_map (D : ℕ) (a b : K[X]) : K[X] →ₗ[K] K[X] where
  toFun p := ∑ i ∈ Finset.range (D + 1), C (p.coeff i) * a ^ i * b ^ (D - i)
  map_add' p q := by simp only [coeff_add, C_add, add_mul, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [smul_eq_C_mul, coeff_C_mul, C_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem binomial_substitution_map_eval (D : ℕ) (a b p : K[X]) :
    binomial_substitution_map D a b p = ∑ i ∈ Finset.range (D + 1), C (p.coeff i) * a ^ i * b ^ (D - i) := rfl

theorem polynomial_coefficient_expansion {p : K[X]} {N : ℕ} (h : p.natDegree < N) :
    p = ∑ i ∈ Finset.range N, p.coeff i • (X : K[X]) ^ i := by
  conv_lhs => rw [p.as_sum_range' N h]
  simp only [← smul_X_eq_monomial]

theorem binomial_substitution_monomial {D k : ℕ} (a b : K[X]) (hk : k ≤ D) :
    binomial_substitution_map D a b (X ^ k) = a ^ k * b ^ (D - k) := by
  rw [binomial_substitution_map_eval, Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [coeff_X_pow, hi]
  · intro hk'
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) hk'

theorem binomial_substitution_multiplicative {D D' : ℕ} (a b : K[X]) {p q : K[X]} (hp : p.natDegree ≤ D)
    (hq : q.natDegree ≤ D') : binomial_substitution_map (D + D') a b (p * q) = binomial_substitution_map D a b p * binomial_substitution_map D' a b q := by
  have hL : ∀ i ∈ Finset.range (D + 1), ∀ j ∈ Finset.range (D' + 1),
      binomial_substitution_map (D + D') a b ((p.coeff i • X ^ i) * (q.coeff j • X ^ j)) =
        binomial_substitution_map D a b (p.coeff i • X ^ i) * binomial_substitution_map D' a b (q.coeff j • X ^ j) := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    rw [smul_mul_smul_comm, ← pow_add, map_smul, map_smul, map_smul, binomial_substitution_monomial _ _ (by omega),
      binomial_substitution_monomial _ _ (by omega), binomial_substitution_monomial _ _ (by omega), smul_mul_smul_comm]
    congr 1
    rw [show D + D' - (i + j) = (D - i) + (D' - j) by omega, pow_add, pow_add]
    ring
  rw [polynomial_coefficient_expansion (N := D + 1) (p := p) (by omega), polynomial_coefficient_expansion (N := D' + 1) (p := q) (by omega),
    Finset.sum_mul_sum]
  simp only [map_sum]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hL i hi j hj

theorem natDegree_bound_of_resultant_eval {D k : ℕ} {a b : K[X]} (ha : a.natDegree ≤ k) (hb : b.natDegree ≤ k)
    (p : K[X]) : (binomial_substitution_map D a b p).natDegree ≤ k * D := by
  rw [binomial_substitution_map_eval]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  calc (C (p.coeff i) * a ^ i * b ^ (D - i)).natDegree
      ≤ (C (p.coeff i) * a ^ i).natDegree + (b ^ (D - i)).natDegree := natDegree_mul_le
    _ ≤ (a ^ i).natDegree + (b ^ (D - i)).natDegree := by
        gcongr
        exact natDegree_C_mul_le _ _
    _ ≤ i * a.natDegree + (D - i) * b.natDegree := by
        gcongr <;> exact natDegree_pow_le
    _ ≤ i * k + (D - i) * k := by gcongr
    _ = k * D := by rw [← add_mul, Nat.add_sub_cancel' (by omega), mul_comm]

theorem resultant_eval_pow_commute {k : ℕ} (a b : K[X]) {P : K[X]} (hP : P.natDegree ≤ k) (i : ℕ) :
    binomial_substitution_map (k * i) a b (P ^ i) = binomial_substitution_map k a b P ^ i := by
  induction i with
  | zero => simp [binomial_substitution_map_eval]
  | succ i ih =>
    rw [pow_succ, pow_succ, Nat.mul_succ, binomial_substitution_multiplicative a b (natDegree_pow_le.trans (by rw [mul_comm]; gcongr)) hP, ih]

theorem resultant_eval_composition {D k : ℕ} (a b : K[X]) {P Q p : K[X]} (hP : P.natDegree ≤ k) (hQ : Q.natDegree ≤ k) :
    binomial_substitution_map (k * D) a b (binomial_substitution_map D P Q p) = binomial_substitution_map D (binomial_substitution_map k a b P) (binomial_substitution_map k a b Q) p := by
  rw [binomial_substitution_map_eval D P Q, binomial_substitution_map_eval D (binomial_substitution_map k a b P), map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [mul_assoc, C_mul', map_smul, show k * D = k * i + k * (D - i) by rw [← mul_add]; congr 1; omega,
    binomial_substitution_multiplicative a b (natDegree_pow_le.trans (by rw [mul_comm]; gcongr))
      (natDegree_pow_le.trans (by rw [mul_comm]; gcongr)), resultant_eval_pow_commute a b hP, resultant_eval_pow_commute a b hQ, mul_assoc, C_mul']


theorem matrix_row_poly_degree_bound (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (matrix_row_to_poly g i).natDegree ≤ 1 :=
  natDegree_linear_le

theorem resultant_eval_matrix_row_expansion (a b : K[X]) (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    binomial_substitution_map 1 a b (matrix_row_to_poly g i) = C (g i 0) * a + C (g i 1) * b := by
  simp [binomial_substitution_map_eval, Finset.sum_range_succ, matrix_row_to_poly]
  ring

theorem row_mul_decomposition (g' g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    matrix_row_to_poly (g' * g) i = C (g' i 0) * matrix_row_to_poly g 0 + C (g' i 1) * matrix_row_to_poly g 1 := by
  simp only [matrix_row_to_poly, Matrix.mul_apply, Fin.sum_univ_two, C_add, C_mul]
  ring

theorem resultant_eval_X_one_simp {D : ℕ} {u : K[X]} (hu : u.natDegree ≤ D) : binomial_substitution_map D X 1 u = u := by
  rw [binomial_substitution_map_eval]
  conv_rhs => rw [u.as_sum_range' (D + 1) (by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_pow, mul_one, C_mul_X_pow_eq_monomial]

theorem resultant_eval_gl_inverse_cancels (g : GL (Fin 2) K) {D : ℕ} {u : K[X]} (hu : u.natDegree ≤ D) :
    binomial_substitution_map D (matrix_row_to_poly (g : Matrix (Fin 2) (Fin 2) K) 0) (matrix_row_to_poly (g : Matrix (Fin 2) (Fin 2) K) 1)
      (binomial_substitution_map D (matrix_row_to_poly ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
        (matrix_row_to_poly ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1) u) = u := by
  have h := resultant_eval_composition (k := 1) (D := D) (matrix_row_to_poly (g : Matrix (Fin 2) (Fin 2) K) 0)
    (matrix_row_to_poly (g : Matrix (Fin 2) (Fin 2) K) 1) (p := u)
    (matrix_row_poly_degree_bound ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
    (matrix_row_poly_degree_bound ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1)
  rw [one_mul] at h
  rw [h, resultant_eval_matrix_row_expansion, resultant_eval_matrix_row_expansion, ← row_mul_decomposition, ← row_mul_decomposition, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h0 : matrix_row_to_poly (1 : Matrix (Fin 2) (Fin 2) K) 0 = X := by simp [matrix_row_to_poly]
  have h1 : matrix_row_to_poly (1 : Matrix (Fin 2) (Fin 2) K) 1 = 1 := by simp [matrix_row_to_poly]
  rw [h0, h1, resultant_eval_X_one_simp hu]

theorem resultant_eval_preserves_property (g : GL (Fin 2) K) {q : K[X]} {m : ℕ} (h : linear_product_factorization_valuations.poly_factorization_step_inductive q m) :
    linear_product_factorization_valuations.poly_factorization_step_inductive
      (binomial_substitution_map m (matrix_row_to_poly (g : Matrix (Fin 2) (Fin 2) K) 0) (matrix_row_to_poly (g : Matrix (Fin 2) (Fin 2) K) 1) q) m := by
  induction h with
  | one =>
    have : binomial_substitution_map 0 (matrix_row_to_poly (g : Matrix (Fin 2) (Fin 2) K) 0) (matrix_row_to_poly (g : Matrix (Fin 2) (Fin 2) K) 1) 1 = 1 := by
      simp [binomial_substitution_map_eval]
    rw [this]
    exact linear_product_factorization_valuations.poly_factorization_step_inductive.one
  | @cons α β hαβ q m hq ih =>
    have e1 : binomial_substitution_map (m + 1) (matrix_row_to_poly (g : Matrix (Fin 2) (Fin 2) K) 0) (matrix_row_to_poly (g : Matrix (Fin 2) (Fin 2) K) 1)
        ((C α * X + C β) * q) =
        binomial_substitution_map 1 (matrix_row_to_poly (g : Matrix (Fin 2) (Fin 2) K) 0) (matrix_row_to_poly (g : Matrix (Fin 2) (Fin 2) K) 1) (C α * X + C β) *
          binomial_substitution_map m (matrix_row_to_poly (g : Matrix (Fin 2) (Fin 2) K) 0) (matrix_row_to_poly (g : Matrix (Fin 2) (Fin 2) K) 1) q := by
      rw [show m + 1 = 1 + m by omega]
      exact binomial_substitution_multiplicative _ _ natDegree_linear_le hq.splits_as_degree_bound
    have e2 : binomial_substitution_map 1 (matrix_row_to_poly (g : Matrix (Fin 2) (Fin 2) K) 0) (matrix_row_to_poly (g : Matrix (Fin 2) (Fin 2) K) 1) (C α * X + C β) =
        C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) := by
      simp [binomial_substitution_map_eval, Finset.sum_range_succ, matrix_row_to_poly]
      ring
    rw [e1, e2]
    refine linear_product_factorization_valuations.poly_factorization_step_inductive.cons ?_ ih
    intro h0
    apply hαβ
    have h3 : binomial_substitution_map 1 (matrix_row_to_poly (g : Matrix (Fin 2) (Fin 2) K) 0) (matrix_row_to_poly (g : Matrix (Fin 2) (Fin 2) K) 1) (C α * X + C β) = 0 := by
      rw [e2]
      simp only [Prod.mk_eq_zero] at h0
      rw [h0.1, h0.2]
      simp
    have h4 := resultant_eval_gl_inverse_cancels g⁻¹ (D := 1) (u := C α * X + C β) natDegree_linear_le
    rw [inv_inv, h3, map_zero] at h4
    have ha := congrArg (fun p => Polynomial.coeff p 1) h4
    have hb := congrArg (fun p => Polynomial.coeff p 0) h4
    simp at ha hb
    simp [ha.symm, hb.symm]

def coeff_matrix_lattice_gl2_resultant {ι : Type} (f : ι → K[X]) (n : ℕ) : Matrix (Fin n) ι K := fun i j => (f j).coeff i

theorem coeff_matrix_mul_linear_map {n n' : ℕ} {ι : Type} (f : Fin n → K[X]) (T : K[X] →ₗ[K] K[X])
    (hf : ∀ k : Fin n, f k = T (X ^ (k : ℕ))) (h : ι → K[X]) (hh : ∀ j, (h j).natDegree < n) :
    coeff_matrix_lattice_gl2_resultant f n' * coeff_matrix_lattice_gl2_resultant h n = coeff_matrix_lattice_gl2_resultant (fun j => T (h j)) n' := by
  ext r j
  simp only [coeff_matrix_lattice_gl2_resultant, Matrix.mul_apply]
  conv_rhs => rw [polynomial_coefficient_expansion (hh j), map_sum, finsetSum_coeff]
  rw [← Fin.sum_univ_eq_sum_range (fun k => (T ((h j).coeff k • X ^ k)).coeff r) n]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, coeff_smul, smul_eq_mul, hf, mul_comm]

theorem as_coeff_matrix_lattice_gl2_resultant_2 (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) :
    matrix_from_poly_coeffs g e = coeff_matrix_lattice_gl2_resultant (fun j : Fin e => binomial_substitution_map (e - 1) (matrix_row_to_poly g 0) (matrix_row_to_poly g 1) (X ^ (j : ℕ))) e := by
  ext i j
  simp only [matrix_from_poly_coeffs, coeff_matrix_lattice_gl2_resultant]
  rw [binomial_substitution_monomial _ _ (by have := j.isLt; omega)]

theorem as_coeff_matrix_lattice_gl2_resultant_3 (q : K[X]) (e e' : ℕ) :
    poly_coeff_matrix_matrix_step_filtration_foundations q e e' = coeff_matrix_lattice_gl2_resultant (fun j : Fin e => LinearMap.mulLeft K q (X ^ (j : ℕ))) e' := rfl

theorem as_coeff_matrix_lattice_gl2_resultant_4 (F G : K[X]) (δ n : ℕ) :
    sylvester_matrix_def F G δ n = coeff_matrix_lattice_gl2_resultant (fun i : Fin n => binomial_substitution_map (n - 1) G F (X ^ (i : ℕ))) (δ * (n - 1) + 1) := by
  ext k i
  simp only [sylvester_matrix_def, coeff_matrix_lattice_gl2_resultant]
  rw [binomial_substitution_monomial _ _ (by have := i.isLt; omega)]

theorem matrix_poly_factorization (g : Matrix (Fin 2) (Fin 2) K) {u : K[X]} {m e : ℕ}
    (hu : u.natDegree + m ≤ e) :
    matrix_from_poly_coeffs g e * poly_coeff_matrix_matrix_step_filtration_foundations u m e = poly_coeff_matrix_matrix_step_filtration_foundations (binomial_substitution_map (e - m) (matrix_row_to_poly g 0) (matrix_row_to_poly g 1) u) m e * matrix_from_poly_coeffs g m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext _ j
    exact j.elim0
  rw [as_coeff_matrix_lattice_gl2_resultant_2, as_coeff_matrix_lattice_gl2_resultant_2, as_coeff_matrix_lattice_gl2_resultant_3, as_coeff_matrix_lattice_gl2_resultant_3,
    coeff_matrix_mul_linear_map _ (binomial_substitution_map (e - 1) (matrix_row_to_poly g 0) (matrix_row_to_poly g 1)) (fun _ => rfl),
    coeff_matrix_mul_linear_map _ (LinearMap.mulLeft K _) (fun _ => rfl)]
  · congr 1
    funext j
    have hj := j.isLt
    rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, show e - 1 = (e - m) + (m - 1) by omega,
      binomial_substitution_multiplicative _ _ (by omega) (by rw [natDegree_X_pow]; omega)]
  · intro j
    have hj := j.isLt
    have := natDegree_bound_of_resultant_eval (D := m - 1) (matrix_row_poly_degree_bound g 0) (matrix_row_poly_degree_bound g 1) (X ^ (j : ℕ))
    omega
  · intro j
    have hj := j.isLt
    rw [LinearMap.mulLeft_apply]
    have := natDegree_mul_le (p := u) (q := (X : K[X]) ^ (j : ℕ))
    rw [natDegree_X_pow] at this
    omega

theorem mul_commutation_lattice_gl2_resultant_3 (g : Matrix (Fin 2) (Fin 2) K) {F G : K[X]} {δ : ℕ}
    (hF : F.natDegree ≤ δ) (hG : G.natDegree ≤ δ) (n : ℕ) :
    matrix_from_poly_coeffs g (δ * (n - 1) + 1) * sylvester_matrix_def F G δ n =
      sylvester_matrix_def (binomial_substitution_map δ (matrix_row_to_poly g 0) (matrix_row_to_poly g 1) F) (binomial_substitution_map δ (matrix_row_to_poly g 0) (matrix_row_to_poly g 1) G) δ n := by
  rw [as_coeff_matrix_lattice_gl2_resultant_2, as_coeff_matrix_lattice_gl2_resultant_4, as_coeff_matrix_lattice_gl2_resultant_4, coeff_matrix_mul_linear_map _ _ (fun _ => rfl)]
  · congr 1
    funext i
    rw [Nat.add_sub_cancel, resultant_eval_composition _ _ hG hF]
  · intro i
    have := natDegree_bound_of_resultant_eval (D := n - 1) hG hF (X ^ (i : ℕ))
    omega

theorem resultant_matrix_transform (γ : Matrix (Fin 2) (Fin 2) K) (F G : K[X]) (δ n : ℕ) :
    sylvester_matrix_def F G δ n * matrix_from_poly_coeffs γ n =
      sylvester_matrix_def (C (γ 1 0) * G + C (γ 1 1) * F) (C (γ 0 0) * G + C (γ 0 1) * F) δ n := by
  rw [as_coeff_matrix_lattice_gl2_resultant_4, as_coeff_matrix_lattice_gl2_resultant_4, as_coeff_matrix_lattice_gl2_resultant_2, coeff_matrix_mul_linear_map _ _ (fun _ => rfl)]
  · congr 1
    funext j
    have h := resultant_eval_composition (k := 1) (D := n - 1) G F (p := X ^ (j : ℕ)) (matrix_row_poly_degree_bound γ 0)
      (matrix_row_poly_degree_bound γ 1)
    rw [one_mul] at h
    rw [h, resultant_eval_matrix_row_expansion, resultant_eval_matrix_row_expansion]
  · intro j
    have hj := j.isLt
    have := natDegree_bound_of_resultant_eval (D := n - 1) (matrix_row_poly_degree_bound γ 0) (matrix_row_poly_degree_bound γ 1) (X ^ (j : ℕ))
    omega

theorem resultant_gl2_compatibility (α β : GL (Fin 2) K) {F G : K[X]} {δ : ℕ} (hF : F.natDegree ≤ δ)
    (hG : G.natDegree ≤ δ) {n e : ℕ} {u : K[X]} (hu : u.natDegree + (δ * (n - 1) + 1) ≤ e) :
    matrix_from_poly_coeffs (β : Matrix (Fin 2) (Fin 2) K) e * (poly_coeff_matrix_matrix_step_filtration_foundations u (δ * (n - 1) + 1) e * sylvester_matrix_def F G δ n) =
      poly_coeff_matrix_matrix_step_filtration_foundations (binomial_substitution_map (e - (δ * (n - 1) + 1)) (matrix_row_to_poly (β : Matrix (Fin 2) (Fin 2) K) 0)
          (matrix_row_to_poly (β : Matrix (Fin 2) (Fin 2) K) 1) u) (δ * (n - 1) + 1) e *
        (sylvester_matrix_def
            (C ((α⁻¹ : GL (Fin 2) K) 1 0) * binomial_substitution_map δ (matrix_row_to_poly (β : Matrix (Fin 2) (Fin 2) K) 0)
                (matrix_row_to_poly (β : Matrix (Fin 2) (Fin 2) K) 1) G +
              C ((α⁻¹ : GL (Fin 2) K) 1 1) * binomial_substitution_map δ (matrix_row_to_poly (β : Matrix (Fin 2) (Fin 2) K) 0)
                (matrix_row_to_poly (β : Matrix (Fin 2) (Fin 2) K) 1) F)
            (C ((α⁻¹ : GL (Fin 2) K) 0 0) * binomial_substitution_map δ (matrix_row_to_poly (β : Matrix (Fin 2) (Fin 2) K) 0)
                (matrix_row_to_poly (β : Matrix (Fin 2) (Fin 2) K) 1) G +
              C ((α⁻¹ : GL (Fin 2) K) 0 1) * binomial_substitution_map δ (matrix_row_to_poly (β : Matrix (Fin 2) (Fin 2) K) 0)
                (matrix_row_to_poly (β : Matrix (Fin 2) (Fin 2) K) 1) F) δ n *
          matrix_from_poly_coeffs (α : Matrix (Fin 2) (Fin 2) K) n) := by
  rw [← Matrix.mul_assoc, matrix_poly_factorization _ hu, Matrix.mul_assoc, mul_commutation_lattice_gl2_resultant_3 _ hF hG,
    ← resultant_matrix_transform, Matrix.mul_assoc, ← mul_anti, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    matrix_fn_identity, Matrix.mul_one]

end spectral_character_approximation.lattice_gl2_resultant
