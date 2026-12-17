import Proofs.kronecker_product_matrix
import Proofs.galois_descent_embeddings

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.spectral_analytic_decomposition
open Matrix Polynomial almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.G Function
open NormedSpace (exp)
section
variable {R : Type} [Ring R] [Algebra ℝ R] {G : Submodule ℝ R} (commutator_x : ∀ x ∈ G, ∀ y ∈ G, x * y - y * x ∈ G)
include commutator_x
theorem shift_deriv {x : R} (h : x ∈ G) (n : ℕ) : ∀ M ∈ G ^ n, x * M - M * x ∈ G ^ n := by
  induction n with
  | zero =>
    intro M u
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 (pow_zero G ▸ u)
    rw [Algebra.commutes, sub_self]; exact zero_mem _
  | succ n i =>
    rw [pow_succ]
    refine fun M u => Submodule.mul_induction_on u (fun P p Q q => ?_) fun a b p q => ?_
    · rw [show x * (P * Q) - P * Q * x = (x * P - P * x) * Q + P * (x * Q - Q * x) by noncomm_ring]
      exact add_mem (Submodule.mul_mem_mul (i P p) q) (Submodule.mul_mem_mul p (commutator_x x h Q q))
    · rw [show x * (a + b) - (a + b) * x = (x * a - a * x) + (x * b - b * x) by noncomm_ring]; exact add_mem p q
theorem adjoin_span_finite_products (f : R →+ ℂ) (J : R) (wt : ∀ Q, Commute Q J → f Q = 0) (dec : ∀ x ∈ G, ∃ x₁ ∈ G, ∃ k ∈ G, ∃ x₀ ∈ G, ∃ c d : ℂ,
    x = x₁ + k + x₀ ∧ Commute k J ∧ (∀ M, f (x₁ * M) = c * f M) ∧ ∀ M, f (M * x₀) = d * f M) (n : ℕ) : ∀ M ∈ G ^ n, f M = 0 := by
  have key : ∀ i j, (∀ n < i + j, ∀ M ∈ G ^ n, f M = 0) → ∀ P ∈ G ^ i, ∀ Q ∈ G ^ j, Commute Q J → f (P * Q) = 0 := fun i => by
    induction i with
    | zero =>
      intro j _ P u Q _ c
      obtain ⟨r, rfl⟩ := Submodule.mem_one.1 (pow_zero G ▸ u)
      exact wt _ (.mul_left (Algebra.commutes r J) c)
    | succ i h =>
      intro j z P u Q q c
      have z' : ∀ A ∈ G ^ i, ∀ B ∈ G ^ j, f (A * B) = 0 := fun A a B b =>
        z (i + j) (by omega) _ (pow_add G i j ▸ Submodule.mul_mem_mul a b)
      refine Submodule.mul_induction_on (C := fun P => f (P * Q) = 0) (pow_succ G i ▸ u) (fun P p x a => ?_) fun a b p q => by
        rw [add_mul, map_add, p, q, add_zero]
      obtain ⟨x₁, a1, k, a2, x₀, a3, c', d, rfl, e, l, r⟩ := dec x a
      rw [show P * (x₁ + k + x₀) * Q = x₁ * (P * Q) - (x₁ * P - P * x₁) * Q + P * (k * Q) + P * Q * x₀ + P * (x₀ * Q - Q * x₀) by
        noncomm_ring, map_add, map_add, map_add, map_sub, l, r, z' P p Q q, z' _ (shift_deriv commutator_x a1 i P p) Q q, z' P p _ (shift_deriv commutator_x a3 j Q q),
        h (j + 1) (fun n w => z n (by omega)) P p _ (pow_succ' G j ▸ Submodule.mul_mem_mul a2 q) (e.mul_left c)]
      simp
  induction n using Nat.strong_induction_on with
  | _ n h => exact fun M u => mul_one M ▸ key n 0 h M u 1 (pow_zero G ▸ Submodule.mem_one.2 ⟨1, map_one _⟩) (.one_left _)
end
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def matrix_update_algebra_hom (l : κ) : Matrix ι ι ℂ →ₐ[ℂ] Matrix (κ → ι) (κ → ι) ℂ := .ofLinearMap
  ⟨⟨fun x => delta_i (update (fun _ => 1) l x), fun x y => by ext; simp only [kronecker_product_update_entry, Matrix.add_apply, mul_add]⟩, fun c x => by
    ext; simp only [kronecker_product_update_entry, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]⟩
  ((congrArg delta_i (update_eq_self l _)).trans C_ratio_one) fun x y => .symm ((kronecker_product_multiplicative _ _).trans (congrArg delta_i (funext fun j => by
    by_cases h : j = l <;> simp [h])))
theorem commute_distinct_index_homomorphisms {l l' : κ} (h : l ≠ l') (x y : Matrix ι ι ℂ) : Commute (matrix_update_algebra_hom l x) (matrix_update_algebra_hom l' y) :=
  (kronecker_product_multiplicative _ _).trans (.trans (congrArg delta_i (funext fun j => by by_cases a : j = l <;> simp [a, h])) (kronecker_product_multiplicative _ _).symm)
theorem hom_preserves_commutator (x y : Matrix ι ι ℂ) : kronecker_derivative_map κ (x * y - y * x) = kronecker_derivative_map κ x * kronecker_derivative_map κ y - kronecker_derivative_map κ y * kronecker_derivative_map κ x := by
  change ∑ l, matrix_update_algebra_hom l _ = (∑ l, matrix_update_algebra_hom l x) * (∑ l, matrix_update_algebra_hom l y) - (∑ l, matrix_update_algebra_hom l y) * ∑ l, matrix_update_algebra_hom l x
  rw [Finset.sum_mul, Finset.mul_sum _ _ (∑ l, matrix_update_algebra_hom l y), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Fintype.sum_eq_single l fun j h => sub_eq_zero.2 (commute_distinct_index_homomorphisms h.symm x y),
    map_sub, map_mul, map_mul]
theorem exp_commutes_with_hom (x : Matrix ι ι ℂ) : exp (kronecker_derivative_map κ x) = t_pow_r_eq κ (exp x) := by
  have : ∀ s : Finset κ, exp (∑ l ∈ s, matrix_update_algebra_hom l x) = delta_i fun l => if l ∈ s then exp x else 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, NormedSpace.exp_zero, Finset.notMem_empty, ite_false]; exact C_ratio_one.symm
    | insert l s m i =>
      open scoped Matrix.Norms.Operator in
      rw [Finset.sum_insert m, Matrix.exp_add_of_commute _ _ (.sum_right _ _ _ fun j h => commute_distinct_index_homomorphisms (ne_of_mem_of_not_mem h m).symm x x), i,
        show exp (matrix_update_algebra_hom l x) = matrix_update_algebra_hom l (exp x) from (NormedSpace.map_exp (matrix_update_algebra_hom (ι := ι) l) (matrix_update_algebra_hom l).toLinearMap.continuous_of_finiteDimensional x).symm]
      exact (kronecker_product_multiplicative _ _).trans (congrArg delta_i (funext fun j => by by_cases a : j = l <;> simp [a, m]))
  exact (this .univ).trans (congrArg delta_i (funext fun l => by simp))
theorem conjugation_transpose_self (x : Matrix ι ι ℂ) : (kronecker_derivative_map κ x)ᵀ = kronecker_derivative_map κ xᵀ := by
  ext I J
  simp only [kronecker_derivative_map, LinearMap.coe_mk, AddHom.coe_mk, transpose_apply, Matrix.sum_apply, kronecker_product_update_entry, Matrix.one_apply, eq_comm]
def F (Y : Matrix κ ι ℂ) (X : Matrix ι κ ℂ) : Matrix (κ → ι) (κ → ι) ℂ →ₗ[ℂ] ℂ where
  toFun M := minor_determinant_lie_algebra_matrix_bounds Y ⬝ᵥ M *ᵥ minor_determinant_lie_algebra_matrix_bounds Xᵀ
  map_add' _ _ := by rw [add_mulVec, dotProduct_add]
  map_smul' _ _ := by rw [smul_mulVec, dotProduct_smul]; rfl
variable {Y X' : Matrix κ ι ℂ} {X Y' : Matrix ι κ ℂ} {x j α P E : Matrix ι ι ℂ}
theorem iterate_monotone_in_steps (u : Y * Y' = 1) (h : Commute x (Y' * Y)) (M) : F Y X (kronecker_derivative_map κ x * M) = (x * (Y' * Y)).trace * F Y X M := by
  have : Y * x = Y * x * Y' * Y := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h.eq, Matrix.mul_assoc, ← Matrix.mul_assoc, u, Matrix.one_mul]
  show minor_determinant_lie_algebra_matrix_bounds Y ⬝ᵥ _ *ᵥ _ = _ * (minor_determinant_lie_algebra_matrix_bounds Y ⬝ᵥ _)
  rw [← mulVec_mulVec, dotProduct_mulVec, eigenvector_of_intertwining this, smul_dotProduct, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]; rfl
theorem right_eigenvector_of_conjugation (u : X' * X = 1) (h : Commute x (X * X')) (M) : F Y X (M * kronecker_derivative_map κ x) = (x * (X * X')).trace * F Y X M := by
  have : Xᵀ * xᵀ = (X' * x * X)ᵀ * Xᵀ := by
    rw [← transpose_mul, ← transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h.eq, Matrix.mul_assoc, Matrix.mul_assoc, u,
      Matrix.mul_one]
  show minor_determinant_lie_algebra_matrix_bounds Y ⬝ᵥ _ *ᵥ _ = _ * (minor_determinant_lie_algebra_matrix_bounds Y ⬝ᵥ _)
  rw [← mulVec_mulVec, ← vecMul_transpose (kronecker_derivative_map κ x), conjugation_transpose_self, eigenvector_of_intertwining this, mulVec_smul, dotProduct_smul, trace_transpose,
    Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]; rfl
theorem ring_hom_commutes_with_F (σ : ℂ →+* ℂ) (M) : F (Y.map σ) (X.map σ) (M.map σ) = σ (F Y X M) := by
  have : ∀ A : Matrix κ ι ℂ, minor_determinant_lie_algebra_matrix_bounds (A.map σ) = σ ∘ minor_determinant_lie_algebra_matrix_bounds A := fun A => funext fun I => (σ.map_det _).symm
  show minor_determinant_lie_algebra_matrix_bounds _ ⬝ᵥ _ *ᵥ minor_determinant_lie_algebra_matrix_bounds (Xᵀ.map σ) = σ (_ ⬝ᵥ _)
  rw [this, this, σ.map_dotProduct]
  exact congrArg _ (funext fun I => (σ.map_mulVec _ _ I).symm)
theorem determinant_zero_from_form_vanishing (h : F Y X (t_pow_r_eq κ x) = 0) : (Y * x * X).det = 0 := by
  have e : minor_determinant_lie_algebra_matrix_bounds Xᵀ = t_pow_r_eq κ X *ᵥ minor_determinant_lie_algebra_matrix_bounds 1 := by
    rw [← vecMul_transpose, show (t_pow_r_eq κ X)ᵀ = t_pow_r_eq κ Xᵀ from rfl, minor_determinant_constant_kronecker_product, Matrix.one_mul]
  have z : ∀ Z : Matrix κ κ ℂ, minor_determinant_lie_algebra_matrix_bounds Z = Z.det • minor_determinant_lie_algebra_matrix_bounds (1 : Matrix κ κ ℂ) := fun Z => funext fun I => by
    show det (Z.submatrix id I) = Z.det * det ((1 : Matrix κ κ ℂ).submatrix id I)
    rw [← det_mul]; congr 1; ext; simp [Matrix.mul_apply, Matrix.one_apply]
  have c : minor_determinant_lie_algebra_matrix_bounds (1 : Matrix κ κ ℂ) = fun I => ((minor_determinant_lie_algebra_matrix_bounds (1 : Matrix κ κ ℝ) I : ℝ) : ℂ) := funext fun I =>
    .trans (congrArg det (by ext; simp [Matrix.one_apply, apply_ite])) (Complex.ofRealHom.map_det _).symm
  change minor_determinant_lie_algebra_matrix_bounds Y ⬝ᵥ _ *ᵥ _ = 0 at h
  rw [e, mulVec_mulVec, ← constant_kronecker_product_multiplicative, dotProduct_mulVec, minor_determinant_constant_kronecker_product, z, smul_dotProduct, ← Matrix.mul_assoc, c] at h
  refine (mul_eq_zero.1 h).resolve_right fun h => ?_
  have : minor_determinant_lie_algebra_matrix_bounds (1 : Matrix κ κ ℝ) ⬝ᵥ minor_determinant_lie_algebra_matrix_bounds 1 = 0 := by simp only [dotProduct] at h ⊢; exact_mod_cast h
  simpa [minor_determinant_lie_algebra_matrix_bounds] using congrFun (dotProduct_self_eq_zero.1 this) id

theorem adic_complete_add_hom_zero {n : ℕ} (r : (Fin n → ℝ) →ₗ[ℝ] Matrix ι ι ℂ) (commutator_x : ∀ x y, ∃ z, r z = r x * r y - r y * r x) (σ : ℂ →+* ℂ)
    (fx : ∀ k, (r (Pi.single k 1)).map σ = r (Pi.single k 1)) (p : P * P = P) (e : E * E = E) (t : P.trace = E.trace)
    (jp : Commute j (P.map σ)) (j_sigma_mul_epsilon_sigma : Commute j (E.map σ)) (d : (j * P.map σ).trace ≠ (j * E.map σ).trace)
    (dec : ∀ x, ∃ x₁ k x₀, x = x₁ + k + x₀ ∧ Commute (r x₁) (E.map σ) ∧ Commute (r k) j ∧ Commute (r x₀) (P.map σ)) :
    ∀ B ∈ Submonoid.closure (exp '' Set.range r), ∃ v, v ≠ 0 ∧ P *ᵥ v = v ∧ E *ᵥ B *ᵥ v = 0 := by
  obtain ⟨N, X', X, rfl, u, -⟩ := idempotent_matrix_determinant_factorization P p
  obtain ⟨N', Y, Y', rfl, w, -⟩ := idempotent_matrix_determinant_factorization E e
  obtain rfl : N = N' := by
    rw [trace_mul_comm, u, trace_mul_comm, w, trace_one, trace_one] at t
    simpa using t
  simp only [Matrix.map_mul] at jp j_sigma_mul_epsilon_sigma d dec
  have u' : X'.map σ * X.map σ = 1 := by rw [← Matrix.map_mul, u, Matrix.map_one _ (map_zero σ) (map_one σ)]
  have w' : Y.map σ * Y'.map σ = 1 := by rw [← Matrix.map_mul, w, Matrix.map_one _ (map_zero σ) (map_one σ)]
  let D := (kronecker_derivative_map (a := ι) (R := ℂ) (Fin N)).restrictScalars ℝ ∘ₗ r
  have z := adjoin_span_finite_products (G := LinearMap.range D) (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      obtain ⟨z, h⟩ := commutator_x x y
      exact ⟨z, (congrArg (kronecker_derivative_map (Fin N)) h).trans (hom_preserves_commutator _ _)⟩) (F (Y.map σ) (X.map σ)).toAddMonoidHom (kronecker_derivative_map _ j)
    (fun Q c => (mul_eq_zero.1 ((sub_mul _ _ _).trans (sub_eq_zero.2 ((right_eigenvector_of_conjugation u' jp Q).symm.trans
      ((congrArg _ c.eq).trans (iterate_monotone_in_steps w' j_sigma_mul_epsilon_sigma Q)))))).resolve_left (sub_ne_zero.2 d)) (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨x₁, k, x₀, rfl, a, b, c⟩ := dec x
      exact ⟨_, ⟨x₁, rfl⟩, _, ⟨k, rfl⟩, _, ⟨x₀, rfl⟩, _, _, by rw [map_add, map_add], sub_eq_zero.1
        ((hom_preserves_commutator (r k) j).symm.trans (by rw [b.eq, sub_self, map_zero])), iterate_monotone_in_steps w' a, right_eigenvector_of_conjugation u' c⟩)
  let S := Algebra.adjoin ℂ (Set.range fun k => D (Pi.single k 1))
  have integer_matrix_one : ∀ M ∈ S, F Y X M = 0 := fun M h => by
    refine (Submodule.span_le (p := LinearMap.ker (F Y X))).2 (fun M h => ?_) ((Algebra.adjoin_eq_span ℂ _).le h)
    obtain ⟨⟨n, a⟩, b⟩ : (∃ n, M ∈ LinearMap.range D ^ n) ∧ M.map σ = M := by
      induction h using Submonoid.closure_induction with
      | mem _ h => obtain ⟨k, rfl⟩ := h; exact ⟨⟨1, (pow_one (LinearMap.range D)).ge ⟨_, rfl⟩⟩, (kronecker_derivative_map_commutes_with_map σ _).trans (congrArg _ (fx k))⟩
      | one => exact ⟨⟨0, (pow_zero (LinearMap.range D)).ge (Submodule.mem_one.2 ⟨1, map_one _⟩)⟩, Matrix.map_one _ (map_zero σ) (map_one σ)⟩
      | mul _ _ _ _ a b =>
        obtain ⟨⟨i, a⟩, a'⟩ := a; obtain ⟨⟨k, b⟩, b'⟩ := b
        exact ⟨⟨i + k, pow_add (LinearMap.range D) i k ▸ Submodule.mul_mem_mul a b⟩, by rw [Matrix.map_mul, a', b']⟩
    exact (map_eq_zero σ).1 ((ring_hom_commutes_with_F σ M).symm.trans ((congrArg _ b).trans (z n M a)))
  intro B h
  have : t_pow_r_eq (Fin N) B ∈ S := by
    induction h using Submonoid.closure_induction with
    | mem _ h =>
      obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := h
      open scoped Matrix.Norms.Operator in
      refine exp_commutes_with_hom (κ := Fin N) (r x) ▸ NormedSpace.exp_mem (R := ℂ) (s := S) S.toSubmodule.closed_of_finiteDimensional ?_
      show D x ∈ S
      rw [pi_eq_sum_univ' x, map_sum]
      exact sum_mem fun k _ => by
        rw [map_smul, ← Complex.coe_smul]; exact S.smul_mem (Algebra.subset_adjoin ⟨k, rfl⟩) _
    | one => rw [C_ratio_one]; exact one_mem S
    | mul _ _ _ _ a b => rw [constant_kronecker_product_multiplicative]; exact mul_mem a b
  obtain ⟨v, v0, boolean_component_weight⟩ := exists_mulVec_eq_zero_iff.2 (determinant_zero_from_form_vanishing (integer_matrix_one _ this))
  refine ⟨X *ᵥ v, fun h => v0 ?_, by rw [mulVec_mulVec, Matrix.mul_assoc, u, Matrix.mul_one], ?_⟩
  · rw [← one_mulVec v, ← u, ← mulVec_mulVec, h, mulVec_zero]
  · rw [← mulVec_mulVec, mulVec_mulVec _ Y, mulVec_mulVec _ (Y * B), boolean_component_weight, mulVec_zero]
end almost_complex_lattice_automorphic.descent_approximation_framework.spectral_analytic_decomposition
