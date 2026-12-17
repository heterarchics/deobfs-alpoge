module
public import Proofs.projective_nullstellensatz

@[expose] public section

noncomputable section

namespace bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition

open MvPolynomial

section subalgebra_extension_existence

variable {F : Type} [Field F] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) F}

def eval_sigma_entry (s : auxiliary_polynomial_data_height_bound_growth_functions ρ) {n : ℕ} (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (b : Fin (r + 1))
    (a : Fin s.N) : MvPolynomial (Fin n) F :=
  aeval (Sum.elim (fun l => C (z l)) fun l => ∑ j, C (y j l) * X j) (s.σ a b)

def product_max_coeff_bound (s : auxiliary_polynomial_data_height_bound_growth_functions ρ) (v : AbsoluteValue F ℝ) : ℝ :=
  ∏ a, ∏ b, ∏ μ ∈ (s.σ a b).support, max 1 (v ((s.σ a b).coeff μ))

abbrev variable_index_type_sigma_ideal_homogeneous_decomposition (r n : ℕ) : Type := Fin (r + 1) ⊕ (Fin n × Fin (r + 1)) ⊕ Fin n

def constant_variable (n : ℕ) (l : Fin (r + 1)) : MvPolynomial (variable_index_type_sigma_ideal_homogeneous_decomposition r n) F := X (Sum.inl l)

def linear_variable {n : ℕ} (j : Fin n) (l : Fin (r + 1)) : MvPolynomial (variable_index_type_sigma_ideal_homogeneous_decomposition r n) F := X (Sum.inr (Sum.inl (j, l)))

def quadratic_variable (r : ℕ) {n : ℕ} (j : Fin n) : MvPolynomial (variable_index_type_sigma_ideal_homogeneous_decomposition r n) F := X (Sum.inr (Sum.inr j))

def sigma_ideal (s : auxiliary_polynomial_data_height_bound_growth_functions ρ) (n : ℕ) (b : Fin (r + 1)) : Ideal (MvPolynomial (variable_index_type_sigma_ideal_homogeneous_decomposition r n) F) :=
  Ideal.span (Set.range (fun i => rename Sum.inl (ρ i)) ∪
    Set.range (fun p : ι × Fin n => ∑ l, linear_variable p.2 l * rename Sum.inl (pderiv l (ρ p.1))) ∪
    Set.range (fun a => aeval (Sum.elim (constant_variable (F := F) n) fun l =>
      ∑ j, quadratic_variable (F := F) r j * linear_variable j l) (s.σ a b)))

end subalgebra_extension_existence

section Algebra

variable {K : Type} [CommRing K] {n : ℕ}

def cross_difference_polynomial {κ : Type} (z : κ → K) (y : Fin n → κ → K) (p : κ × κ) : MvPolynomial (Fin n) K :=
  C (z p.1) * ∑ j, C (y j p.2) * X j - C (z p.2) * ∑ j, C (y j p.1) * X j

def product_of_evaluations_sigma_ideal_homogeneous_decomposition {α π : Type} {a N₀ : ℕ} (ω : α → MvPolynomial (Fin n) K) (l : π → MvPolynomial (Fin n) K)
    (A : Fin a → α) (B : Fin N₀ → π) : MvPolynomial (Fin n) K :=
  (∏ i, ω (A i)) * ∏ j, l (B j)

def subst (G : Matrix (Fin n) (Fin n) K) (q : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  aeval (fun i => ∑ j, C (G i j) * X j) q

def evaluation_matrix_sigma_ideal_homogeneous_decomposition {D : ℕ} (τ : Fin D → Fin n → ℤ) (e : Fin D → MvPolynomial (Fin n) K) :
    Matrix (Fin D) (Fin D) K :=
  Matrix.of fun k k' => eval (fun i => (τ k i : K)) (e k')

end Algebra

def separation_property_sigma_ideal_homogeneous_decomposition (K : Type) [Field K] {n D : ℕ} (τ : Fin D → Fin n → ℤ) (N : ℕ) : Prop :=
  (∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous N → (∀ k, eval (fun i => (τ k i : K)) q = 0) → q = 0) ∧
    ∀ c : Fin D → K, ∃ q : MvPolynomial (Fin n) K, q.IsHomogeneous N ∧ ∀ k, eval (fun i => (τ k i : K)) q = c k

theorem subst_preserves_homogeneous_degree {K : Type} [Field K] {n : ℕ} (G : Matrix (Fin n) (Fin n) K) {N : ℕ}
    {q : MvPolynomial (Fin n) K} (hq : q ∈ homogeneousSubmodule (Fin n) K N) :
    subst G q ∈ homogeneousSubmodule (Fin n) K N := by
  rw [mem_homogeneousSubmodule] at hq ⊢
  have h := hq.aeval (fun i => ∑ j, C (G i j) * X j)
    (fun i => IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (G i j) j)
  rwa [one_mul] at h

def subst_linear_map {K : Type} [Field K] {n : ℕ} (G : Matrix (Fin n) (Fin n) K) (N : ℕ) :
    homogeneousSubmodule (Fin n) K N →ₗ[K] homogeneousSubmodule (Fin n) K N where
  toFun q := ⟨subst G q, subst_preserves_homogeneous_degree G q.2⟩
  map_add' p q := Subtype.ext (map_add (aeval fun i => ∑ j, C (G i j) * X j) _ _)
  map_smul' c q := Subtype.ext (by simp [subst])

end bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition
