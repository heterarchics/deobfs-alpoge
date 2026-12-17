module
public import Proofs.bounded_degree_witness
public import Proofs.partial_deriv_decomposition
public import Proofs.weighted_poly_decomposition
public import Proofs.bordered_matrix_determinant
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration
namespace coefficient_bound_arithmetic
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.coefficientwise_boundedness bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.diophantine_approximation_main_3
open Fintype (card)

section lifting_structure_weighted_triple_approximation
variable {τ : Type} {w : ℕ}

def coeff_bounded_by_pow_coefficient_bound_arithmetic_2 (w e : ℕ) (F : Polynomial (MvPolynomial τ ℤ)) : Prop := has_bound_predicate (w ^ e) (w ^ e) F

private theorem four_pow_le_succ_pow (hw : 4 ≤ w) (e : ℕ) : 4 * w ^ e ≤ w ^ (e + 1) := by
  rw [pow_succ, mul_comm 4]
  exact Nat.mul_le_mul_left _ hw

private theorem pow_ge_one (hw : 4 ≤ w) (e : ℕ) : 1 ≤ w ^ e := Nat.one_le_pow _ _ (by omega)

theorem coeff_bounded_monotone_exp (hw : 4 ≤ w) {e e' : ℕ} (h : e ≤ e') {F : Polynomial (MvPolynomial τ ℤ)}
    (hF : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w e F) : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w e' F :=
  poly_degree_coeff_bound_monotone hF (Nat.pow_le_pow_right (by omega) h) (Nat.pow_le_pow_right (by omega) h)

theorem coeff_bounded_from_decomposition_conditions {e d b : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (hF : has_bound_predicate d b F)
    (hd : d ≤ w ^ e) (hb : b ≤ w ^ e) : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w e F :=
  poly_degree_coeff_bound_monotone hF hd hb

theorem coeff_bounded_add (hw : 4 ≤ w) {e : ℕ} {F G : Polynomial (MvPolynomial τ ℤ)} (hF : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w e F)
    (hG : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w e G) : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w (e + 1) (F + G) := by
  have h4 := four_pow_le_succ_pow hw e
  have h1 := pow_ge_one hw e
  exact poly_degree_coeff_bound_monotone (poly_degree_coeff_bound_add hF hG) (by omega) (by omega)

theorem coeff_bounded_mul (hw : 4 ≤ w) {e : ℕ} {F G : Polynomial (MvPolynomial τ ℤ)} (hF : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w e F)
    (hG : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w e G) : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w (e + 1) (F * G) := by
  have h4 := four_pow_le_succ_pow hw e
  have h1 := pow_ge_one hw e
  exact poly_degree_coeff_bound_monotone (poly_degree_coeff_bound_mul hF hG) (by omega) (by omega)

theorem coeff_bounded_scalar_mul_increases_exponent (hw : 4 ≤ w) {e k : ℕ} {F : Polynomial (MvPolynomial τ ℤ)}
    (hF : n_fibering_set (w ^ e) (w ^ e) k F) (hk : k ≤ w) : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w (e + 3) F := by
  have h1 := pow_ge_one hw e
  have g_inverse_lipschitz : w ^ (e + 3) = w * (w * (w * w ^ e)) := by ring
  have h_mul_le_mul_21 := Nat.mul_le_mul_right (w ^ e) hk
  have h_w_ne_zero := Nat.mul_le_mul_right (w * w ^ e) hw
  have hA : w ^ e ≤ w * w ^ e := Nat.le_mul_of_pos_left _ (by omega)
  have hB : w * w ^ e ≤ w * (w * w ^ e) := Nat.le_mul_of_pos_left _ (by omega)
  refine poly_degree_coeff_bound_monotone hF ?_ ?_
  · rw [g_inverse_lipschitz]
    exact h_mul_le_mul_21.trans (hB.trans (Nat.le_mul_of_pos_left _ (by omega)))
  · rw [g_inverse_lipschitz]
    refine Nat.mul_le_mul hk ?_
    nlinarith

theorem coeff_bounded_pow (hw : 4 ≤ w) {e k : ℕ} {F : Polynomial (MvPolynomial τ ℤ)} (hF : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w e F)
    (hk : k ≤ w) : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w (e + 3) (F ^ k) := by
  have h := poly_degree_pow_mul (poly_degree_one_base_case (τ := τ) (w ^ e) (w ^ e)) hF k
  rw [zero_add, one_mul] at h
  exact coeff_bounded_scalar_mul_increases_exponent hw h hk

theorem coeff_bounded_finset_sum {ι : Type} (hw : 4 ≤ w) {e : ℕ} (he : 2 ≤ e) (u : Finset ι)
    (f : ι → Polynomial (MvPolynomial τ ℤ)) (hu : u.card ≤ 2 ^ (w ^ 2)) (hf : ∀ i ∈ u, coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w e (f i)) :
    coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w (e + 1) (∑ i ∈ u, f i) := by
  have h := poly_linear_combination_degree u (fun _ => (1 : ℤ)) (e := w ^ 2) (by simpa using hu) f hf
  simp only [one_smul] at h
  have h2 : w ^ 2 ≤ w ^ e := Nat.pow_le_pow_right (by omega) he
  have h4 := four_pow_le_succ_pow hw e
  exact poly_degree_coeff_bound_monotone h (by omega) (by omega)

private theorem factorial_le_two_pow_w_sq (hw : 4 ≤ w) {k : ℕ} (hk : k ≤ w) : k.factorial ≤ 2 ^ (w ^ 2) :=
  calc k.factorial ≤ k ^ k := Nat.factorial_le_pow k
    _ ≤ w ^ w := (Nat.pow_le_pow_left hk k).trans (Nat.pow_le_pow_right (by omega) hk)
    _ ≤ (2 ^ w) ^ w := Nat.pow_le_pow_left Nat.lt_two_pow_self.le w
    _ = 2 ^ (w ^ 2) := by rw [← pow_mul, sq]

theorem matrix_det_degree_bound_coefficient_bound_arithmetic_2 {κ : Type} [Fintype κ] [DecidableEq κ] (hw : 4 ≤ w) {e : ℕ} (he : 2 ≤ e) (hκ : card κ ≤ w)
    (M : Matrix κ κ (Polynomial (MvPolynomial τ ℤ))) (hM : ∀ i j, coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w e (M i j)) :
    coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w (e + 4) M.det := by
  rw [Matrix.det_apply]
  have log_height_bound_2 : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm κ)), has_bound_predicate (w ^ (e + 3)) (w ^ (e + 3)) (∏ i, M (p i) i) := by
    intro p _
    have h := poly_degree_finite_product (fun i => M (p i) i) (fun i => hM (p i) i) (fun _ => 1) Finset.univ
    simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
    exact coeff_bounded_scalar_mul_increases_exponent hw h hκ
  have hc : ∑ p ∈ (Finset.univ : Finset (Equiv.Perm κ)), ((Equiv.Perm.sign p : ℤˣ) : ℤ).natAbs ≤ 2 ^ (w ^ 2) := by
    simp only [Int.isUnit_iff_natAbs_eq.mp (Units.isUnit _), Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_perm]
    exact factorial_le_two_pow_w_sq hw hκ
  have h := poly_linear_combination_degree Finset.univ (fun p => ((Equiv.Perm.sign p : ℤˣ) : ℤ)) hc _ log_height_bound_2
  simp only [Units.smul_def]
  have h2 : w ^ 2 ≤ w ^ (e + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 := four_pow_le_succ_pow hw (e + 3)
  rw [show e + 3 + 1 = e + 4 by ring] at h3
  exact poly_degree_coeff_bound_monotone h (Nat.pow_le_pow_right (by omega) (by omega)) (by omega)

end lifting_structure_weighted_triple_approximation

section factorization_exists
variable {γ σ ι : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r))

def coefficient_def (l : σ ⊕ Fin r) : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  ∏ l' ∈ Finset.univ.erase l, partial_derivative_expansion.lift Sum.inl (𝒮.A l')

def index_one_index_type_constructors_3 : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  partial_derivative_expansion.lift Sum.inl (Polynomial.derivative 𝒮.W) * partial_derivative_expansion.lift Sum.inl 𝒮.B * ∏ l, partial_derivative_expansion.lift Sum.inl (𝒮.A l)

def eval_term_with_cofactor (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  partial_derivative_expansion.wronskian_style_cross_term 𝒮 Sum.inl Z l * coefficient_def 𝒮 l

def basis_vector_single (j : Fin s) : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ := Sum.elim 0 (Pi.single j 1)

def jacobian_matrix_coefficient_bound_arithmetic_2 (I : Fin s → σ ⊕ Fin r) : Matrix (Fin s) (Fin s) (Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) :=
  Matrix.of fun j i => eval_term_with_cofactor 𝒮 (basis_vector_single j) (I i)

def augmented_determinant (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) :=
  (matrix_border_surjectivity.matrix_border_extension (jacobian_matrix_coefficient_bound_arithmetic_2 𝒮 I) (fun i => eval_term_with_cofactor 𝒮 Z (I i)) (fun j => eval_term_with_cofactor 𝒮 (basis_vector_single j) l)
    (eval_term_with_cofactor 𝒮 Z l)).det

variable {K : Type} [Field K] (p : γ ⊕ ι → K) (t : Fin s → K) (θ : K)

omit [Fintype γ] in
private theorem eval_eq_eval2_ring_hom (F : Polynomial (MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ)) :
    poly_eval_via_split_hom p t θ F = Polynomial.eval₂RingHom (eval_at_derivation p t) θ F := rfl

omit [Fintype γ] [DecidableEq σ] in
theorem eval_discriminant_product : poly_eval_via_split_hom p t θ (index_one_index_type_constructors_3 (ι := ι) 𝒮) = poly_eval_via_split_hom (p ∘ Sum.inl) t θ (Polynomial.derivative 𝒮.W) *
    poly_eval_via_split_hom (p ∘ Sum.inl) t θ 𝒮.B * ∏ l, poly_eval_via_split_hom (p ∘ Sum.inl) t θ (𝒮.A l) := by
  simp only [index_one_index_type_constructors_3, eval_eq_eval2_ring_hom, map_mul, map_prod]
  simp only [← eval_eq_eval2_ring_hom, partial_derivative_expansion.lift_commutes_with_evaluation]

theorem eval_term_factorization (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (l : σ ⊕ Fin r)
    (h : poly_eval_via_split_hom p t θ (index_one_index_type_constructors_3 (ι := ι) 𝒮) ≠ 0) :
    poly_eval_via_split_hom p t θ (eval_term_with_cofactor 𝒮 Z l) =
      𝒮.partial_derivative_log_ratio (p ∘ Sum.inl) t θ (fun k => eval_at_derivation p t (Z k)) l * poly_eval_via_split_hom p t θ (index_one_index_type_constructors_3 (ι := ι) 𝒮) := by
  rw [eval_discriminant_product] at h ⊢
  have hW := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hB := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hA : ∀ l, poly_eval_via_split_hom (p ∘ Sum.inl) t θ (𝒮.A l) ≠ 0 := fun l =>
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) l (Finset.mem_univ l)
  have hc : poly_eval_via_split_hom p t θ (coefficient_def (ι := ι) 𝒮 l) =
      ∏ l' ∈ Finset.univ.erase l, poly_eval_via_split_hom (p ∘ Sum.inl) t θ (𝒮.A l') := by
    simp only [coefficient_def, eval_eq_eval2_ring_hom, map_prod]
    simp only [← eval_eq_eval2_ring_hom, partial_derivative_expansion.lift_commutes_with_evaluation]
  rw [eval_term_with_cofactor, eval_eq_eval2_ring_hom, map_mul, ← eval_eq_eval2_ring_hom, ← eval_eq_eval2_ring_hom, hc,
    partial_derivative_expansion.cross_term_evaluation_product_formula 𝒮 Sum.inl p t θ Z l hW (hA l) hB,
    ← Finset.mul_prod_erase Finset.univ (fun l => poly_eval_via_split_hom (p ∘ Sum.inl) t θ (𝒮.A l)) (Finset.mem_univ l)]
  ring

omit [Fintype γ] in
theorem basis_vector_eval_compat (j : Fin s) : (fun k => eval_at_derivation p t (basis_vector_single (ι := ι) j k)) = Sum.elim (0 : γ → K) (Pi.single j 1) := by
  funext k
  rcases k with k | k
  · simp [basis_vector_single]
  · by_cases h : k = j
    · subst h; simp [basis_vector_single]
    · simp [basis_vector_single, h]

theorem augmented_det_scalar_mul {R : Type} [CommRing R] {m : ℕ} (x : R) (M : Matrix (Fin m) (Fin m) R) (a c : Fin m → R) (α : R) :
    matrix_border_surjectivity.matrix_border_extension (x • M) (x • a) (x • c) (x * α) = x • matrix_border_surjectivity.matrix_border_extension M a c α := by
  ext (i | i) (j | j) <;> simp [matrix_border_surjectivity.matrix_border_extension]

theorem jacobian_det_factorization (I : Fin s → σ ⊕ Fin r) (h : poly_eval_via_split_hom p t θ (index_one_index_type_constructors_3 (ι := ι) 𝒮) ≠ 0) :
    poly_eval_via_split_hom p t θ (jacobian_matrix_coefficient_bound_arithmetic_2 (ι := ι) 𝒮 I).det = poly_eval_via_split_hom p t θ (index_one_index_type_constructors_3 (ι := ι) 𝒮) ^ s * 𝒮.next_lead_determinant (p ∘ Sum.inl) t θ I := by
  rw [eval_eq_eval2_ring_hom, RingHom.map_det]
  have hM : (Polynomial.eval₂RingHom (eval_at_derivation p t) θ).mapMatrix (jacobian_matrix_coefficient_bound_arithmetic_2 (ι := ι) 𝒮 I) =
      poly_eval_via_split_hom p t θ (index_one_index_type_constructors_3 (ι := ι) 𝒮) •
        Matrix.of fun j i => 𝒮.partial_derivative_log_ratio (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i) := by
    ext j i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, jacobian_matrix_coefficient_bound_arithmetic_2, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      ← eval_eq_eval2_ring_hom, eval_term_factorization 𝒮 p t θ _ _ h, basis_vector_eval_compat]
    ring
  rw [hM, Matrix.det_smul, Fintype.card_fin]
  rfl

theorem augmented_det_full_factorization (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (I : Fin s → σ ⊕ Fin r)
    (l : σ ⊕ Fin r) (h : poly_eval_via_split_hom p t θ (index_one_index_type_constructors_3 (ι := ι) 𝒮) ≠ 0) :
    poly_eval_via_split_hom p t θ (augmented_determinant 𝒮 Z I l) = poly_eval_via_split_hom p t θ (index_one_index_type_constructors_3 (ι := ι) 𝒮) ^ (s + 1) *
      (matrix_border_surjectivity.matrix_border_extension (Matrix.of fun j i => 𝒮.partial_derivative_log_ratio (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i))
        (fun i => 𝒮.partial_derivative_log_ratio (p ∘ Sum.inl) t θ (fun k => eval_at_derivation p t (Z k)) (I i))
        (fun j => 𝒮.partial_derivative_log_ratio (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) l)
        (𝒮.partial_derivative_log_ratio (p ∘ Sum.inl) t θ (fun k => eval_at_derivation p t (Z k)) l)).det := by
  rw [augmented_determinant, eval_eq_eval2_ring_hom, matrix_border_surjectivity.border_extension_det_preserved_under_map]
  set x := poly_eval_via_split_hom p t θ (index_one_index_type_constructors_3 (ι := ι) 𝒮)
  have e : matrix_border_surjectivity.matrix_border_extension ((jacobian_matrix_coefficient_bound_arithmetic_2 (ι := ι) 𝒮 I).map (Polynomial.eval₂RingHom (eval_at_derivation p t) θ))
      ((Polynomial.eval₂RingHom (eval_at_derivation p t) θ) ∘ fun i => eval_term_with_cofactor 𝒮 Z (I i))
      ((Polynomial.eval₂RingHom (eval_at_derivation p t) θ) ∘ fun j => eval_term_with_cofactor 𝒮 (basis_vector_single j) l)
      ((Polynomial.eval₂RingHom (eval_at_derivation p t) θ) (eval_term_with_cofactor 𝒮 Z l)) =
      matrix_border_surjectivity.matrix_border_extension (x • Matrix.of fun j i => 𝒮.partial_derivative_log_ratio (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) (I i))
        (x • fun i => 𝒮.partial_derivative_log_ratio (p ∘ Sum.inl) t θ (fun k => eval_at_derivation p t (Z k)) (I i))
        (x • fun j => 𝒮.partial_derivative_log_ratio (p ∘ Sum.inl) t θ (Sum.elim 0 (Pi.single j 1)) l)
        (x * 𝒮.partial_derivative_log_ratio (p ∘ Sum.inl) t θ (fun k => eval_at_derivation p t (Z k)) l) := by
    congr 1
    · ext j i
      simp only [Matrix.map_apply, jacobian_matrix_coefficient_bound_arithmetic_2, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← eval_eq_eval2_ring_hom,
        eval_term_factorization 𝒮 p t θ _ _ h, basis_vector_eval_compat, x]
      ring
    · funext i
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, ← eval_eq_eval2_ring_hom,
        eval_term_factorization 𝒮 p t θ _ _ h, x]
      ring
    · funext j
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, ← eval_eq_eval2_ring_hom,
        eval_term_factorization 𝒮 p t θ _ _ h, basis_vector_eval_compat, x]
      ring
    · rw [← eval_eq_eval2_ring_hom, eval_term_factorization 𝒮 p t θ _ _ h]
      ring
  rw [e, augmented_det_scalar_mul, Matrix.det_smul]
  simp

omit [Fintype γ] [DecidableEq σ] in
theorem nondegeneracy_iff (c : γ → K) (l : σ ⊕ Fin r) (hW : poly_eval_via_split_hom c t θ 𝒮.W = 0) :
    𝒮.place_good_condition c t θ ↔ poly_eval_via_split_hom c t θ (Polynomial.derivative 𝒮.W) * poly_eval_via_split_hom c t θ 𝒮.B *
      ∏ l, poly_eval_via_split_hom c t θ (𝒮.A l) ≠ 0 := by
  simp only [structure_quotient_projection_lift.place_good_condition, structure_quotient_projection_lift.submodule_finite_support_basis, hW, true_and, ne_eq, div_eq_zero_iff, not_or, mul_eq_zero,
    Finset.prod_eq_zero_iff, Finset.mem_univ, not_exists]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, (h2 l).2⟩, fun l => (h2 l).1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun l => ⟨h3 l, h2⟩⟩

end factorization_exists

section Values
variable {S S' V : Type} [Field S] [Field S'] [Algebra S S'] [Fintype V] [DecidableEq V]

theorem aeval_monomial_expansion_coefficient_bound_arithmetic_2 {n : ℕ} (Y : (V → Fin (n + 1)) → S) (x : V → S') (m : S') (hm : m ≠ 0) :
    m ^ n * aeval (fun v => x v / m) (∑ μ ∈ Finset.univ.filter (fun μ : V → Fin (n + 1) => ∑ i, (μ i : ℕ) ≤ n),
      monomial (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)) (Y μ)) =
    ∑ μ ∈ Finset.univ.filter (fun μ : V → Fin (n + 1) => ∑ i, (μ i : ℕ) ≤ n),
      algebraMap S S' (Y μ) * ((∏ v, x v ^ (μ v : ℕ)) * m ^ (n - ∑ v, (μ v : ℕ))) := by
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hμ' : ∑ v, (μ v : ℕ) ≤ n := (Finset.mem_filter.mp hμ).2
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Finsupp.coe_equivFunOnFinite_symm, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [pow_sub₀ _ hm hμ']
  field_simp

end Values

theorem field_sum_factorization {K : Type} [Field K] {n : ℕ} (N d m : K) (hd : d ≠ 0) (q : Fin n → K) :
    N ^ n * m ^ n + ∑ k : Fin n, m ^ n * q k * N ^ (k : ℕ) * d ^ (n - k) =
      d ^ n * m ^ n * ((N / d) ^ n + ∑ k : Fin n, q k * (N / d) ^ (k : ℕ)) := by
  rw [mul_add, Finset.mul_sum]
  congr 1
  · rw [div_pow]
    field_simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    have e : d ^ n = d ^ (k : ℕ) * d ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' k.2.le]
    rw [e, div_pow]
    field_simp

section Main
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r))

def variable_selector_coefficient_bound_arithmetic_2 (n : ℕ) (b : Fin (card σ)) : γ ⊕ Fin s → MvPolynomial ((γ ⊕ variable_index_type_bounded_solvability_iteration γ σ s r n) ⊕ Fin s) ℤ :=
  Sum.elim (fun k => X (Sum.inl (Sum.inr (Sum.inl (b, k))))) 0

def coefficient_polynomial_def {n : ℕ} (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n) :
    Polynomial (MvPolynomial ((γ ⊕ variable_index_type_bounded_solvability_iteration γ σ s r n) ⊕ Fin s) ℤ) :=
  ∑ m ∈ Finset.univ.filter (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    Polynomial.C (X (Sum.inl (Sum.inr (Sum.inr (Sum.inl (b, I, l, k, m)))))) *
      ((∏ I', (jacobian_matrix_coefficient_bound_arithmetic_2 𝒮 I').det ^ (m I' : ℕ)) * (jacobian_matrix_coefficient_bound_arithmetic_2 𝒮 I).det ^ (n - ∑ I', (m I' : ℕ)))

def disc_times_det (n : ℕ) (I : Fin s → σ ⊕ Fin r) : Polynomial (MvPolynomial ((γ ⊕ variable_index_type_bounded_solvability_iteration γ σ s r n) ⊕ Fin s) ℤ) :=
  index_one_index_type_constructors_3 𝒮 * (jacobian_matrix_coefficient_bound_arithmetic_2 𝒮 I).det

def main_polynomial_identity_coefficient_bound_arithmetic_2 (n : ℕ) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Polynomial (MvPolynomial ((γ ⊕ variable_index_type_bounded_solvability_iteration γ σ s r n) ⊕ Fin s) ℤ) :=
  augmented_determinant 𝒮 (variable_selector_coefficient_bound_arithmetic_2 n b) I l ^ n * (jacobian_matrix_coefficient_bound_arithmetic_2 𝒮 I).det ^ n +
    ∑ k : Fin n, coefficient_polynomial_def 𝒮 b I l k * augmented_determinant 𝒮 (variable_selector_coefficient_bound_arithmetic_2 n b) I l ^ (k : ℕ) * disc_times_det 𝒮 n I ^ (n - k)

variable {n : ℕ} {S S' : Type} [Field S] [Field S'] [Algebra S S'] (c : γ → S) (u : variable_index_type_bounded_solvability_iteration γ σ s r n → S)
  (t : Fin s → S') (ϑ : S')

theorem evaluation_of_main_polynomial (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r)
    (hΔ : poly_eval_via_split_hom (algebraMap S S' ∘ Sum.elim c u) t ϑ (index_one_index_type_constructors_3 (ι := variable_index_type_bounded_solvability_iteration γ σ s r n) 𝒮) ≠ 0)
    (exists_orthogonal_nilpotent_element : 𝒮.next_lead_determinant (algebraMap S S' ∘ c) t ϑ I ≠ 0) (y : Fin s → S')
    (hy : ∀ j, 𝒮.partial_derivative_log_ratio (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ base_variable_extraction u b) y) (I j) = 0) :
    poly_eval_via_split_hom (algebraMap S S' ∘ Sum.elim c u) t ϑ (main_polynomial_identity_coefficient_bound_arithmetic_2 𝒮 n b I l) =
      poly_eval_via_split_hom (algebraMap S S' ∘ Sum.elim c u) t ϑ (disc_times_det 𝒮 n I) ^ n *
        poly_eval_via_split_hom (algebraMap S S' ∘ Sum.elim c u) t ϑ (jacobian_matrix_coefficient_bound_arithmetic_2 (ι := variable_index_type_bounded_solvability_iteration γ σ s r n) 𝒮 I).det ^ n *
      (𝒮.partial_derivative_log_ratio (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ base_variable_extraction u b) y) l ^ n +
        ∑ k, aeval (fun I' => 𝒮.next_lead_determinant (algebraMap S S' ∘ c) t ϑ I' / 𝒮.next_lead_determinant (algebraMap S S' ∘ c) t ϑ I)
          (polynomial_family_construction u b I l k) * 𝒮.partial_derivative_log_ratio (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ base_variable_extraction u b) y) l ^ (k : ℕ)) := by
  set p := algebraMap S S' ∘ Sum.elim c u with hp
  have hpc : p ∘ Sum.inl = algebraMap S S' ∘ c := rfl
  set Δ := poly_eval_via_split_hom p t ϑ (index_one_index_type_constructors_3 (ι := variable_index_type_bounded_solvability_iteration γ σ s r n) 𝒮) with delta_def
  have hmm : ∀ I', poly_eval_via_split_hom p t ϑ (jacobian_matrix_coefficient_bound_arithmetic_2 (ι := variable_index_type_bounded_solvability_iteration γ σ s r n) 𝒮 I').det =
      Δ ^ s * 𝒮.next_lead_determinant (algebraMap S S' ∘ c) t ϑ I' := fun I' => jacobian_det_factorization 𝒮 p t ϑ I' hΔ
  set mem_span_singleton_iff_dvd := poly_eval_via_split_hom p t ϑ (jacobian_matrix_coefficient_bound_arithmetic_2 (ι := variable_index_type_bounded_solvability_iteration γ σ s r n) 𝒮 I).det with mem_span_singleton_4
  have h_def_5 : mem_span_singleton_iff_dvd ≠ 0 := by rw [mem_span_singleton_4, hmm]; exact mul_ne_zero (pow_ne_zero _ hΔ) exists_orthogonal_nilpotent_element
  have hdir : (fun k => eval_at_derivation p t (variable_selector_coefficient_bound_arithmetic_2 (s := s) (r := r) n b k)) = Sum.elim (algebraMap S S' ∘ base_variable_extraction u b) 0 := by
    funext k
    rcases k with k | k <;> simp [variable_selector_coefficient_bound_arithmetic_2, eval_at_derivation, p, base_variable_extraction]
  have hN := augmented_det_full_factorization 𝒮 p t ϑ (variable_selector_coefficient_bound_arithmetic_2 n b) I l hΔ
  rw [hdir, hpc] at hN
  have hy' : ∀ j, 𝒮.partial_derivative_log_ratio (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ base_variable_extraction u b) 0) (I j) +
      ∑ j', y j' * 𝒮.partial_derivative_log_ratio (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j' 1)) (I j) = 0 := fun j => by
    rw [← partial_derivative_expansion.S_sum_elim_decomposition]
    exact hy j
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := matrix_border_surjectivity.bordered_matrix_det_formula (Matrix.of fun j i =>
    𝒮.partial_derivative_log_ratio (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)) exists_orthogonal_nilpotent_element
    (fun i => 𝒮.partial_derivative_log_ratio (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ base_variable_extraction u b) 0) (I i))
    (fun j => 𝒮.partial_derivative_log_ratio (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) l)
    (𝒮.partial_derivative_log_ratio (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ base_variable_extraction u b) 0) l) y hy'
  have hx : poly_eval_via_split_hom p t ϑ (augmented_determinant 𝒮 (variable_selector_coefficient_bound_arithmetic_2 n b) I l) / (Δ * mem_span_singleton_iff_dvd) =
      𝒮.partial_derivative_log_ratio (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ base_variable_extraction u b) y) l := by
    rw [hN, ← homogeneous_poly_eval_bound_galois_valuation_analytic_structure, mem_span_singleton_4, hmm, partial_derivative_expansion.S_sum_elim_decomposition 𝒮 (algebraMap S S' ∘ c) t ϑ (algebraMap S S' ∘ base_variable_extraction u b) y l]
    have hm' : (Matrix.of fun j i =>
        𝒮.partial_derivative_log_ratio (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det ≠ 0 := exists_orthogonal_nilpotent_element
    field_simp
    simp only [structure_quotient_projection_lift.next_lead_determinant, ← delta_def]
    ring
  have hD : poly_eval_via_split_hom p t ϑ (disc_times_det 𝒮 n I) = Δ * mem_span_singleton_iff_dvd := Polynomial.eval₂_mul _ _
  have hH : ∀ k : Fin n, poly_eval_via_split_hom p t ϑ (coefficient_polynomial_def 𝒮 b I l k) =
      mem_span_singleton_iff_dvd ^ n * aeval (fun I' => 𝒮.next_lead_determinant (algebraMap S S' ∘ c) t ϑ I' / 𝒮.next_lead_determinant (algebraMap S S' ∘ c) t ϑ I)
        (polynomial_family_construction u b I l k) := by
    intro k
    have h_ratio_in_oval : (fun I' => 𝒮.next_lead_determinant (algebraMap S S' ∘ c) t ϑ I' / 𝒮.next_lead_determinant (algebraMap S S' ∘ c) t ϑ I) =
        fun I' => poly_eval_via_split_hom p t ϑ (jacobian_matrix_coefficient_bound_arithmetic_2 (ι := variable_index_type_bounded_solvability_iteration γ σ s r n) 𝒮 I').det / mem_span_singleton_iff_dvd := by
      funext I'
      rw [mem_span_singleton_4, hmm, hmm, mul_div_mul_left _ _ (pow_ne_zero _ hΔ)]
    rw [h_ratio_in_oval, show polynomial_family_construction u b I l k = ∑ m ∈ Finset.univ.filter
      (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
        monomial (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) (u (.inr (.inl (b, I, l, k, m)))) from rfl,
      aeval_monomial_expansion_coefficient_bound_arithmetic_2 (fun m => u (.inr (.inl (b, I, l, k, m))))
        (fun I' => poly_eval_via_split_hom p t ϑ (jacobian_matrix_coefficient_bound_arithmetic_2 (ι := variable_index_type_bounded_solvability_iteration γ σ s r n) 𝒮 I').det) mem_span_singleton_iff_dvd h_def_5]
    simp only [coefficient_polynomial_def, eval_eq_eval2_ring_hom, map_sum, map_mul, map_prod, map_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    simp [eval_at_derivation, p]
  rw [eval_eq_eval2_ring_hom, main_polynomial_identity_coefficient_bound_arithmetic_2]
  simp only [map_add, map_mul, map_pow, map_sum, ← eval_eq_eval2_ring_hom, hH, hD]
  rw [field_sum_factorization _ _ _ (mul_ne_zero hΔ h_def_5), hx]

end Main

section Bounds
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) {w g : ℕ}

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem lift_degree_bound_coefficient_bound_arithmetic_2 {ι : Type} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : has_bound_predicate g (g + g) h)
    (hg : g + g ≤ w ^ 2) : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w 2 (partial_derivative_expansion.lift (π := γ ⊕ ι) (s := s) Sum.inl h) :=
  coeff_bounded_from_decomposition_conditions (partial_derivative_expansion.lift_preserves_height_bound_partial_deriv_sum_properties Sum.inl_injective hh) (by omega) hg

omit [Fintype γ] in
theorem matrix_entry_degree_bound_coefficient_bound_arithmetic_2 {ι : Type} (hw : 4 ≤ w) (hA : ∀ l, has_bound_predicate g g (𝒮.A l)) (hg : g + g ≤ w ^ 2)
    (hι : card (σ ⊕ Fin r) ≤ w) (l : σ ⊕ Fin r) : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w 5 (coefficient_def (ι := ι) 𝒮 l) := by
  have h := poly_degree_finite_product (fun l' => partial_derivative_expansion.lift (π := γ ⊕ ι) (s := s) Sum.inl (𝒮.A l'))
    (fun l' => lift_degree_bound_coefficient_bound_arithmetic_2 (poly_degree_coeff_bound_monotone (hA l') le_rfl (by omega)) hg) (fun _ => 1) (Finset.univ.erase l)
  simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one] at h
  exact coeff_bounded_scalar_mul_increases_exponent hw h ((Finset.card_erase_le).trans (by rw [Finset.card_univ]; exact hι))

omit [Fintype γ] [DecidableEq σ] in
theorem discriminant_degree_bound_coefficient_bound_arithmetic_2 {ι : Type} (hw : 4 ≤ w) (hW : has_bound_predicate g g 𝒮.W) (hB : has_bound_predicate g g 𝒮.B)
    (hA : ∀ l, has_bound_predicate g g (𝒮.A l)) (hg : g + g ≤ w ^ 2) (hι : card (σ ⊕ Fin r) ≤ w) :
    coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w 6 (index_one_index_type_constructors_3 (ι := ι) 𝒮) := by
  have hW' := lift_degree_bound_coefficient_bound_arithmetic_2 (ι := ι) (derivative_bound_preservation hW) hg
  have hB' := lift_degree_bound_coefficient_bound_arithmetic_2 (ι := ι) (poly_degree_coeff_bound_monotone hB le_rfl (by omega)) hg
  have h := poly_degree_finite_product (fun l => partial_derivative_expansion.lift (π := γ ⊕ ι) (s := s) Sum.inl (𝒮.A l))
    (fun l => lift_degree_bound_coefficient_bound_arithmetic_2 (poly_degree_coeff_bound_monotone (hA l) le_rfl (by omega)) hg) (fun _ => 1) Finset.univ
  simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
  exact coeff_bounded_mul hw (coeff_bounded_monotone_exp hw (by norm_num) (coeff_bounded_mul hw hW' hB')) (coeff_bounded_scalar_mul_increases_exponent hw h hι)

theorem substituted_discriminant_degree_bound {ι : Type} (hw : 4 ≤ w) (hW : has_bound_predicate g g 𝒮.W) (hB : has_bound_predicate g g 𝒮.B)
    (hA : ∀ l, has_bound_predicate g g (𝒮.A l)) (hg : 9 * (g + 1) + 5 + (card γ + s) ≤ w ^ 2) (hι : card (σ ⊕ Fin r) ≤ w)
    (Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ ι) ⊕ Fin s) ℤ) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ k, main_estimates_and_descent (g + 1) (Z k)) (l : σ ⊕ Fin r) :
    coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w 6 (eval_term_with_cofactor 𝒮 Z l) := by
  have h := partial_derivative_expansion.cross_term_height_bound 𝒮 Sum.inl_injective one_point_weighted_sum_probabilistic_independence_bounds (poly_degree_coeff_bound_monotone hW (by omega) (by omega))
    (poly_degree_coeff_bound_monotone hB (by omega) (by omega)) l (poly_degree_coeff_bound_monotone (hA l) (by omega) (by omega))
  have h2 : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w 2 (partial_derivative_expansion.wronskian_style_cross_term 𝒮 Sum.inl Z l) := coeff_bounded_from_decomposition_conditions h (by omega) hg
  exact coeff_bounded_mul hw (coeff_bounded_monotone_exp hw (by norm_num) h2) (matrix_entry_degree_bound_coefficient_bound_arithmetic_2 𝒮 hw hA (by omega) hι l)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem matrix_operation_degree_bound {τ : Type} {m e : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial (MvPolynomial τ ℤ)))
    (a c : Fin m → Polynomial (MvPolynomial τ ℤ)) (α : Polynomial (MvPolynomial τ ℤ))
    (hM : ∀ i j, coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w e (M i j)) (ha : ∀ i, coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w e (a i)) (hc : ∀ j, coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w e (c j))
    (hα : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w e α) : ∀ i j, coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w e (matrix_border_surjectivity.matrix_border_extension M a c α i j) := by
  rintro (i | i) (j | j)
  · exact hM i j
  · exact hc i
  · exact ha j
  · exact hα

omit [Fintype γ] in
theorem substitution_degree_bound_j {ι : Type} (j : Fin s) (k : γ ⊕ Fin s) :
    main_estimates_and_descent (g + 1) (basis_vector_single (γ := γ) (ι := ι) j k) := by
  rcases k with k | k
  · exact coeff_bound_monotone_coefficientwise_boundedness (polynomial_l1_norm_height.zero_has_property 0) (Nat.zero_le _)
  · by_cases h : k = j
    · subst h
      simpa [basis_vector_single] using coeff_bound_monotone_coefficientwise_boundedness (bounded_height_framework.elliptic_curve_height_bounds_2.uniform_filtration_lift_structure.has_bound_predicate.prod_predicate_from_mul.one_has_property) (Nat.zero_le (g + 1))
    · simpa [basis_vector_single, h] using polynomial_l1_norm_height.zero_has_property (σ := (γ ⊕ ι) ⊕ Fin s) (g + 1)

omit [Fintype γ] [DecidableEq σ] in
theorem variable_selector_degree_bound {n : ℕ} (b : Fin (card σ)) (k : γ ⊕ Fin s) :
    main_estimates_and_descent (g + 1) (variable_selector_coefficient_bound_arithmetic_2 (s := s) (r := r) n b k) := by
  rcases k with k | k
  · exact coeff_bound_monotone_coefficientwise_boundedness (polynomial_l1_norm_height.degree_X_is_one _) (by omega)
  · exact polynomial_l1_norm_height.zero_has_property _

theorem coefficient_polynomial_degree_bound {n : ℕ} (hw : 4 ≤ w)
    (differentiability_of_matrix_determinant : ∀ I', coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w 10 (jacobian_matrix_coefficient_bound_arithmetic_2 (ι := variable_index_type_bounded_solvability_iteration γ σ s r n) 𝒮 I').det) (hn : n ≤ w)
    (hcard : card ((Fin s → σ ⊕ Fin r) → Fin (n + 1)) ≤ 2 ^ (w ^ 2)) (b : Fin (card σ))
    (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n) : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w 15 (coefficient_polynomial_def 𝒮 b I l k) := by
  refine coeff_bounded_finset_sum hw (by norm_num) _ _
    ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]; exact hcard)) fun m hm => ?_
  have hm' := (Finset.mem_filter.mp hm).2
  have h := poly_degree_pow_mul (poly_degree_finite_product (fun I' => (jacobian_matrix_coefficient_bound_arithmetic_2 (ι := variable_index_type_bounded_solvability_iteration γ σ s r n) 𝒮 I').det) differentiability_of_matrix_determinant
    (fun I' => (m I' : ℕ)) Finset.univ) (differentiability_of_matrix_determinant I) (n - ∑ I', (m I' : ℕ))
  rw [Nat.add_sub_cancel' hm'] at h
  have hC : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w 13 (Polynomial.C (X (Sum.inl (Sum.inr (Sum.inr (Sum.inl (b, I, l, k, m))))) :
      MvPolynomial ((γ ⊕ variable_index_type_bounded_solvability_iteration γ σ s r n) ⊕ Fin s) ℤ)) :=
    coeff_bounded_from_decomposition_conditions (coeff_bound_const_poly (polynomial_l1_norm_height.degree_X_is_one _)) (Nat.zero_le _) (pow_ge_one hw 13)
  exact coeff_bounded_mul hw hC (coeff_bounded_scalar_mul_increases_exponent hw h hn)

theorem main_polynomial_degree_bound {n : ℕ} (hw : 4 ≤ w) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r)
    (hN : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w 10 (augmented_determinant 𝒮 (variable_selector_coefficient_bound_arithmetic_2 (s := s) (r := r) n b) I l))
    (hm : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w 10 (jacobian_matrix_coefficient_bound_arithmetic_2 (ι := variable_index_type_bounded_solvability_iteration γ σ s r n) 𝒮 I).det)
    (hH : ∀ k : Fin n, coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w 15 (coefficient_polynomial_def 𝒮 b I l k)) (hD : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w 11 (disc_times_det 𝒮 n I)) (hn : n ≤ w) :
    coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w 19 (main_polynomial_identity_coefficient_bound_arithmetic_2 𝒮 n b I l) := by
  unfold main_polynomial_identity_coefficient_bound_arithmetic_2
  have h1 := coeff_bounded_mul hw (coeff_bounded_pow hw hN hn) (coeff_bounded_pow hw hm hn)
  have h2 : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w 17 (coefficient_polynomial_def 𝒮 b I l k * augmented_determinant 𝒮 (variable_selector_coefficient_bound_arithmetic_2 n b) I l ^ (k : ℕ) * disc_times_det 𝒮 n I ^ (n - k)) := by
    intro k _
    exact coeff_bounded_mul hw (coeff_bounded_mul hw (hH k)
      (coeff_bounded_monotone_exp hw (by norm_num) (coeff_bounded_pow hw hN (k.2.le.trans hn))))
      (coeff_bounded_monotone_exp hw (by norm_num) (coeff_bounded_pow hw hD ((Nat.sub_le _ _).trans hn)))
  have hcard : (Finset.univ : Finset (Fin n)).card ≤ 2 ^ (w ^ 2) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hn.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) w)))
  exact coeff_bounded_add hw (coeff_bounded_monotone_exp hw (by norm_num) h1) (coeff_bounded_finset_sum hw (by norm_num) _ _ hcard h2)

end Bounds

end coefficient_bound_arithmetic

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.coefficientwise_boundedness coefficient_bound_arithmetic
open Fintype (card)

theorem final_conclusion_bounded_solvability_iteration : evaluation_condition_witness := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS b I l
  set w := a + g + 4 with h_w_def_2
  have hw : 4 ≤ w := by omega
  have hσ : 0 < card σ := Fin.pos b
  have hN : card σ + r + 1 ≤ a := (Nat.le_self_pow (by omega) _).trans ha
  have hι : card (σ ⊕ Fin r) ≤ w := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have theta_series_eq : s ≤ w := by omega
  have norm_sq_bound_5 : n ≤ w := by omega
  have hγ : card γ ≤ g := hS.1
  have hg2 : 9 * (g + 1) + 5 + (card γ + s) ≤ w ^ 2 := by nlinarith
  have hV : card (Fin s → σ ⊕ Fin r) ≤ w := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    calc (card σ + r) ^ s ≤ (card σ + r + 1) ^ (card σ + 1) :=
          (Nat.pow_le_pow_left (Nat.le_succ _) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ w := by omega
  have hcard : card ((Fin s → σ ⊕ Fin r) → Fin (n + 1)) ≤ 2 ^ (w ^ 2) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    calc (n + 1) ^ card (Fin s → σ ⊕ Fin r) ≤ (2 ^ w) ^ w :=
          (Nat.pow_le_pow_left ((by omega : n + 1 ≤ w).trans Nat.lt_two_pow_self.le) _).trans
            (Nat.pow_le_pow_right (Nat.one_le_two_pow) hV)
      _ = 2 ^ (w ^ 2) := by rw [← pow_mul, sq]
  have hfin : w ^ 19 ≤ G g := by
    have hf := hG.2 g
    unfold tower_growth_function_number_field_approximation_and_witt_vectors at hf
    calc w ^ 19 ≤ ((a + g + 2) ^ 2) ^ 19 := Nat.pow_le_pow_left (by nlinarith) 19
      _ = (a + g + 2) ^ 38 := by rw [← pow_mul]
      _ ≤ (a + g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ ≤ G g := hf
  have hW : has_bound_predicate g g 𝒮.W := hS.2.1
  have hB : has_bound_predicate g g 𝒮.B := hS.2.2.1
  have hA : ∀ l, has_bound_predicate g g (𝒮.A l) := hS.2.2.2.1
  have h_deg_le_s := discriminant_degree_bound_coefficient_bound_arithmetic_2 (ι := variable_index_type_bounded_solvability_iteration γ σ s r n) 𝒮 hw hW hB hA (by omega) hι
  have hT : ∀ j l', coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w 6 (eval_term_with_cofactor 𝒮 (basis_vector_single (ι := variable_index_type_bounded_solvability_iteration γ σ s r n) j) l') := fun j l' =>
    substituted_discriminant_degree_bound 𝒮 hw hW hB hA hg2 hι _ (fun k => substitution_degree_bound_j j k) l'
  have hL : ∀ l', coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w 6 (eval_term_with_cofactor 𝒮 (variable_selector_coefficient_bound_arithmetic_2 (s := s) (r := r) n b) l') := fun l' =>
    substituted_discriminant_degree_bound 𝒮 hw hW hB hA hg2 hι _ (fun k => variable_selector_degree_bound (r := r) b k) l'
  have differentiability_of_matrix_determinant : ∀ I', coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w 10 (jacobian_matrix_coefficient_bound_arithmetic_2 (ι := variable_index_type_bounded_solvability_iteration γ σ s r n) 𝒮 I').det := fun I' =>
    matrix_det_degree_bound_coefficient_bound_arithmetic_2 hw (by norm_num) (by rw [Fintype.card_fin]; exact theta_series_eq) _ fun j i => hT j (I' i)
  have h_sc_reaches : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w 10 (augmented_determinant 𝒮 (variable_selector_coefficient_bound_arithmetic_2 (s := s) (r := r) n b) I l) :=
    matrix_det_degree_bound_coefficient_bound_arithmetic_2 hw (by norm_num) (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique]; omega) _
      (matrix_operation_degree_bound _ _ _ _ (fun j i => hT j (I i)) (fun i => hL (I i)) (fun j => hT j l) (hL l))
  have hDs : coeff_bounded_by_pow_coefficient_bound_arithmetic_2 w 11 (disc_times_det 𝒮 n I) :=
    coeff_bounded_mul hw (coeff_bounded_monotone_exp hw (by norm_num) h_deg_le_s) (differentiability_of_matrix_determinant I)
  have hPs := main_polynomial_degree_bound 𝒮 hw b I l h_sc_reaches (differentiability_of_matrix_determinant I) (coefficient_polynomial_degree_bound 𝒮 hw differentiability_of_matrix_determinant norm_sq_bound_5 hcard b I l) hDs norm_sq_bound_5
  refine ⟨disc_times_det 𝒮 n I, main_polynomial_identity_coefficient_bound_arithmetic_2 𝒮 n b I l, ?_, ?_, ?_⟩
  · have hd_one_one : w ^ 11 ≤ w ^ 19 := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact poly_degree_coeff_bound_monotone hDs (hd_one_one.trans hfin) (hd_one_one.trans hfin)
  · exact poly_degree_coeff_bound_monotone hPs hfin hfin
  intro S _ S' _ _ c u t ϑ
  dsimp only
  have hpc : (algebraMap S S' ∘ Sum.elim c u) ∘ Sum.inl = algebraMap S S' ∘ c := rfl
  have h_place_good_iff : poly_eval_via_split_hom (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → (𝒮.place_good_condition (algebraMap S S' ∘ c) t ϑ ↔
      poly_eval_via_split_hom (algebraMap S S' ∘ Sum.elim c u) t ϑ (index_one_index_type_constructors_3 (ι := variable_index_type_bounded_solvability_iteration γ σ s r n) 𝒮) ≠ 0) := fun h_w_nonneg => by
    rw [eval_discriminant_product, hpc]
    exact nondegeneracy_iff 𝒮 t ϑ _ l h_w_nonneg
  have h_etale_chart : poly_eval_via_split_hom (algebraMap S S' ∘ Sum.elim c u) t ϑ (disc_times_det 𝒮 n I) =
      poly_eval_via_split_hom (algebraMap S S' ∘ Sum.elim c u) t ϑ (index_one_index_type_constructors_3 (ι := variable_index_type_bounded_solvability_iteration γ σ s r n) 𝒮) *
        poly_eval_via_split_hom (algebraMap S S' ∘ Sum.elim c u) t ϑ (jacobian_matrix_coefficient_bound_arithmetic_2 (ι := variable_index_type_bounded_solvability_iteration γ σ s r n) 𝒮 I).det :=
    Polynomial.eval₂_mul _ _
  constructor
  · intro h_intro_112 h_w_nonneg hD
    rw [h_etale_chart] at hD
    have hΔ := left_ne_zero_of_mul hD
    have h_def_5 := right_ne_zero_of_mul hD
    rw [jacobian_det_factorization 𝒮 _ t ϑ I hΔ] at h_def_5
    have exists_orthogonal_nilpotent_element : 𝒮.next_lead_determinant (algebraMap S S' ∘ c) t ϑ I ≠ 0 := right_ne_zero_of_mul h_def_5
    have hreg := (h_place_good_iff h_w_nonneg).mpr hΔ
    obtain ⟨y, hy⟩ := matrix_border_surjectivity.exists_solution_of_nonzero (Matrix.of fun j i =>
      𝒮.partial_derivative_log_ratio (algebraMap S S' ∘ c) t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)) exists_orthogonal_nilpotent_element
      (fun i => 𝒮.partial_derivative_log_ratio (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ base_variable_extraction u b) 0) (I i))
    have boolean_component_weight : ∀ j, 𝒮.partial_derivative_log_ratio (algebraMap S S' ∘ c) t ϑ (Sum.elim (algebraMap S S' ∘ base_variable_extraction u b) y) (I j) = 0 :=
      fun j => by rw [partial_derivative_expansion.S_sum_elim_decomposition]; exact hy j
    rw [evaluation_of_main_polynomial 𝒮 c u t ϑ b I l hΔ exists_orthogonal_nilpotent_element y boolean_component_weight, h_intro_112 hreg y exists_orthogonal_nilpotent_element boolean_component_weight, mul_zero]
  · intro h_reg hreg y exists_orthogonal_nilpotent_element boolean_component_weight
    have hΔ := (h_place_good_iff hreg.1).mp hreg
    have hm0 : poly_eval_via_split_hom (algebraMap S S' ∘ Sum.elim c u) t ϑ (jacobian_matrix_coefficient_bound_arithmetic_2 (ι := variable_index_type_bounded_solvability_iteration γ σ s r n) 𝒮 I).det ≠ 0 := by
      rw [jacobian_det_factorization 𝒮 _ t ϑ I hΔ]
      exact mul_ne_zero (pow_ne_zero _ hΔ) exists_orthogonal_nilpotent_element
    have hP := h_reg hreg.1 (by rw [h_etale_chart]; exact mul_ne_zero hΔ hm0)
    rw [evaluation_of_main_polynomial 𝒮 c u t ϑ b I l hΔ exists_orthogonal_nilpotent_element y boolean_component_weight] at hP
    refine (mul_eq_zero.mp hP).resolve_left ?_
    rw [h_etale_chart]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hΔ hm0)) (pow_ne_zero _ hm0)

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration
