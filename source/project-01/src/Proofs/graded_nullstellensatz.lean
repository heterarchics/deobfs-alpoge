module
public import Proofs.bounded_twist_complex
public import Proofs.bounded_integral_presentation

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure

open MvPolynomial Matrix bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.bounded_integral_presentation hahn_series_homogeneous
open scoped Nat

section h_section_30

variable {c ι B : Type} [CommRing B]

def eval_poly_ring_hom (c : Type) (w : ι → B) : MvPolynomial (c ⊕ ι) ℤ →+* MvPolynomial c B :=
  eval₂Hom (Int.castRingHom _) (Sum.elim X fun i => C (w i))

def is_integral_over_image (N : ℕ) (w : ι → B) : Prop :=
  ∀ b : B, ∃ (k : ℕ) (P : MvPolynomial ι ℤ), (N : B) ^ k * b = aeval w P

def shifted_homogeneous_components {κ : Type} (t : κ → ℤ) (d : ℤ) (v : κ → MvPolynomial c B) :
    κ → MvPolynomial c B :=
  fun l => if t l ≤ d then homogeneousComponent (d - t l).toNat (v l) else 0

def matrix_is_weight_homogeneous {μ κ : Type} (ta : μ → ℤ) (tb : κ → ℤ)
    (D : Matrix μ κ (MvPolynomial c B)) : Prop :=
  ∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n

structure small_factorization_with_grading [Fintype c] [Fintype ι] (w : ι → B) (g : ℕ) {a b : ℕ} (ta : Fin a → ℤ)
    (tb : Fin b → ℤ) (D : Matrix (Fin a) (Fin b) (MvPolynomial c B)) : Prop where
  exists_small : ∃ A : Matrix (Fin a) (Fin b) (MvPolynomial (c ⊕ ι) ℤ),
    choice_admissibility g A ∧ A.map (eval_poly_ring_hom c w) = D
  homogeneous : matrix_is_weight_homogeneous ta tb D
  monomial_times_homogeneous_coeff_in_ideal : ∀ k, 0 ≤ ta k ∧ ta k ≤ g
  tb_bounds : ∀ l, 0 ≤ tb l ∧ tb l ≤ g

end h_section_30

theorem trivial_factorization_example (B : Type) [CommRing B] :
    small_factorization_with_grading (c := Unit) (ι := Empty) (B := B) Empty.elim 3 (a := 1) (b := 1) (fun _ => 0)
      (fun _ => 1) (Matrix.of fun _ _ => X ()) where
  exists_small := by
    refine ⟨Matrix.of fun _ _ => X (.inl ()), ⟨by simp, fun _ _ => ⟨by simp, ?_⟩⟩, ?_⟩
    · simp [support_X]
    · ext : 2
      simp [eval_poly_ring_hom]
  homogeneous _ _ _ := ⟨1, by simp, isHomogeneous_X _ _⟩
  monomial_times_homogeneous_coeff_in_ideal _ := by simp
  tb_bounds _ := by simp

def effective_nullstellensatz_condition_graded_kernel_cone (G : ℕ → ℕ) : Prop :=
  ∀ (E : alg_indep_data_algebraic_independence_bounding) (s : ℕ) (ι c : Type) [Fintype ι] [Fintype c] [LinearOrder c] (w : ι → E.K)
    (y : c → E.K) (N : ℕ), E.smooth_nonvanishing_theta_structure s w → E.smooth_nonvanishing_theta_structure s y → N ≠ 0 → (G s)! ∣ N →
    let 𝔞 := RingHom.ker (aeval (R := ring_closure_with_inverse N w) y)
    (∀ F ∈ 𝔞, ∀ m, homogeneousComponent m F ∈ 𝔞) →
    (∀ a, Module.Flat (ring_closure_with_inverse N w) (Localization.Away (Ideal.Quotient.mk 𝔞 (X a)))) →
    ∀ (B' ν : Type) [CommRing B'] [Algebra (ring_closure_with_inverse N w) B'] (q m : ℕ), G s ≤ m →
      coeff_in_support_range (mult_by_variable_endomorphism 𝔞 (ν →₀ B')) (homogeneous_component_submodule_tensor 𝔞 (ν →₀ B')) q m

def polynomial_torsion_lifting_graded_kernel_cone_3 : Prop :=
  ∀ (c ι B : Type) [CommRing B] (N : ℕ) (w : ι → B), is_integral_over_image N w →
    ∀ F : MvPolynomial c B, ∃ (k : ℕ) (P : MvPolynomial (c ⊕ ι) ℤ),
      (N : MvPolynomial c B) ^ k * F = eval_poly_ring_hom c w P

def kernel_factors_through_rename : Prop :=
  ∀ (c ι B : Type) [CommRing B] (w : ι → B), RingHom.ker (eval_poly_ring_hom c w) =
    (RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] B)).map
      (rename Sum.inr : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial (c ⊕ ι) ℤ)

def weighted_homogeneous_component_preservation_graded_kernel_cone_3 : Prop :=
  ∀ (c ι B : Type) [CommRing B] (w : ι → B) (n : ℕ) (P : MvPolynomial (c ⊕ ι) ℤ),
    eval_poly_ring_hom c w (weightedHomogeneousComponent (Sum.elim (fun _ => 1) fun _ => 0) n P) =
      homogeneousComponent n (eval_poly_ring_hom c w P) ∧
    (eval_poly_ring_hom c w P).totalDegree ≤ P.totalDegree ∧
    ∀ g, bounded_height_number_field_conditions g P →
      bounded_height_number_field_conditions g (weightedHomogeneousComponent (Sum.elim (fun _ => 1) fun _ => 0) n P)

def kernel_matrix_factorization : Prop :=
  ∀ G : ℕ → ℕ, matrix_ideal_membership_lifting G → ∀ (c ι κ B : Type) [Fintype c] [Fintype ι] [Fintype κ]
    [CommRing B] (N n g a b : ℕ) (w : ι → B) (h : κ → MvPolynomial ι ℤ)
    (A : Matrix (Fin a) (Fin b) (MvPolynomial (c ⊕ ι) ℤ)), is_integral_over_image N w → IsUnit (N : B) →
    IsUnit (n : B) → IsUnit ((G g)! : B) → Fintype.card κ ≤ g →
    (∀ j, aeval w (h j) = 0 ∧ bounded_height_number_field_conditions g (h j)) →
    (∀ F : MvPolynomial ι ℤ, aeval w F = 0 → ∃ e : ℕ, n ^ e • F ∈ Ideal.span (Set.range h)) →
    choice_admissibility g A → ∃ (m : ℕ) (A' : Matrix (Fin b) (Fin m) (MvPolynomial (c ⊕ ι) ℤ)),
      choice_admissibility (G g) A' ∧
        ∀ v, A.map (eval_poly_ring_hom c w) *ᵥ v = 0 ↔ ∃ z, A'.map (eval_poly_ring_hom c w) *ᵥ z = v

def main_theorem_implication_graded_kernel_cone : Prop := polynomial_torsion_lifting_graded_kernel_cone_3 → kernel_factors_through_rename → kernel_matrix_factorization

def ideal_kernel_generation : Prop :=
  ∀ (c ι κ B K : Type) [CommRing B] [CommRing K] [Algebra B K] (N n : ℕ) (w : ι → B) (y : c → K)
    (f : κ → MvPolynomial (c ⊕ ι) ℤ), is_integral_over_image N w → IsUnit (N : B) → IsUnit (n : B) →
    (∀ j, aeval (Sum.elim y fun i => algebraMap B K (w i)) (f j) = 0) →
    (∀ F : MvPolynomial (c ⊕ ι) ℤ, aeval (Sum.elim y fun i => algebraMap B K (w i)) F = 0 →
      ∃ e : ℕ, n ^ e • F ∈ Ideal.span (Set.range f)) →
    RingHom.ker (aeval (R := B) y) = Ideal.span (Set.range fun j => eval_poly_ring_hom c w (f j))

def ideal_generation_implication : Prop := polynomial_torsion_lifting_graded_kernel_cone_3 → ideal_kernel_generation

def graded_kernel_stability : Prop :=
  ∀ (c B μ κ : Type) [CommRing B] [Fintype κ] (ta : μ → ℤ) (tb : κ → ℤ)
    (D : Matrix μ κ (MvPolynomial c B)), matrix_is_weight_homogeneous ta tb D →
    ∀ v, D *ᵥ v = 0 → ∀ d, D *ᵥ shifted_homogeneous_components tb d v = 0

def submodule_factorization_bound : Prop :=
  ∀ (c ι B : Type) [Fintype c] [Fintype ι] [CommRing B] (w : ι → B) (g b m : ℕ) (tb : Fin b → ℤ)
    (U : Submodule (MvPolynomial c B) (Fin b → MvPolynomial c B))
    (A : Matrix (Fin b) (Fin m) (MvPolynomial (c ⊕ ι) ℤ)), (∀ l, 0 ≤ tb l ∧ tb l ≤ g) →
    (∀ v ∈ U, ∀ d, shifted_homogeneous_components tb d v ∈ U) → choice_admissibility g A →
    (∀ v, v ∈ U ↔ ∃ z, A.map (eval_poly_ring_hom c w) *ᵥ z = v) →
    ∃ (n : ℕ) (matrix_product_identity_with_ratios : Fin n → ℤ) (D : Matrix (Fin b) (Fin n) (MvPolynomial c B)),
      small_factorization_with_grading w (2 * g * (g + 1)) tb matrix_product_identity_with_ratios D ∧ ∀ v, v ∈ U ↔ ∃ z, D *ᵥ z = v

def implication_of_opaque_propositions : Prop := weighted_homogeneous_component_preservation_graded_kernel_cone_3 → submodule_factorization_bound

def matrix_chain_existence : Prop :=
  ∀ (c B : Type) [CommRing B] (r : ℕ) (P : ℕ → ∀ a b : ℕ, (Fin a → ℤ) → (Fin b → ℤ) →
      Matrix (Fin a) (Fin b) (MvPolynomial c B) → Prop),
    (∀ j a b ta tb D, P j a b ta tb D → matrix_is_weight_homogeneous ta tb D) →
    (∀ j < r, ∀ a b ta tb D, P j a b ta tb D → ∃ n matrix_product_identity_with_ratios D', P (j + 1) b n tb matrix_product_identity_with_ratios D' ∧
      ∀ v, D *ᵥ v = 0 ↔ ∃ z, D' *ᵥ z = v) →
    ∀ a b ta tb D, P 0 a b ta tb D →
      ∃ (C : graded_complex c B) (h₀ : C.rank 0 = a) (h₁ : C.rank 1 = b),
        (∀ k, C.twist 0 k = ta (Fin.cast h₀ k)) ∧
        (∀ k l, C.diff 0 k l = D (Fin.cast h₀ k) (Fin.cast h₁ l)) ∧
        (∀ j < r, ∀ v, C.diff j *ᵥ v = 0 → ∃ z, C.diff (j + 1) *ᵥ z = v) ∧
        ∀ j ≤ r, P j (C.rank j) (C.rank (j + 1)) (C.twist j) (C.twist (j + 1)) (C.diff j)

end bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure
