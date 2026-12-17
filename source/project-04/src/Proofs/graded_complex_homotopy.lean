module
public import Proofs.add_monoid_algebra_resultant
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

noncomputable section

universe u

namespace bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous

open MvPolynomial TensorProduct graded_complex

def boundary_map_squares_to_zero_graded_flatness_complex_3 : Prop :=
  ∀ (ι : Type u) [LinearOrder ι] (M : Type u) [AddCommGroup M] (c : Finset ι → M),
    alternating_sum_over_subsets (alternating_sum_over_subsets c) = 0

def boundary_preserves_degree_and_weight : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → add_monoid_algebra_int_indexed ι B),
    (uniform_card_and_degree n c → uniform_card_and_degree (n + 1) (alternating_sum_over_subsets c)) ∧
    (degree_shifted_by_twist μ c → degree_shifted_by_twist μ (alternating_sum_over_subsets c))

def complex_boundary_preserves_degree_weight_graded_flatness_complex_2 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : graded_complex ι B)
    (j n : ℕ) (m : ℤ) (c : Finset ι → Fin (C.rank (j + 1)) → add_monoid_algebra_int_indexed ι B),
    (uniform_card_and_degree n c → uniform_card_and_degree n (C.apply_diff_matrix j c)) ∧
    (degree_shifted_by_twist (C.twist_shift (j + 1) m) c →
      degree_shifted_by_twist (C.twist_shift j m) (C.apply_diff_matrix j c))

def complex_boundary_is_chain_map_graded_flatness_complex_2 : Prop :=
  ∀ (ι B : Type u) [LinearOrder ι] [CommRing B] (C : graded_complex ι B) (j : ℕ),
    (∀ c : Finset ι → Fin (C.rank (j + 1)) → add_monoid_algebra_int_indexed ι B,
      C.apply_diff_matrix j (alternating_sum_over_subsets c) = alternating_sum_over_subsets (C.apply_diff_matrix j c)) ∧
    (∀ c : Finset ι → Fin (C.rank (j + 2)) → add_monoid_algebra_int_indexed ι B, C.apply_diff_matrix j (C.apply_diff_matrix (j + 1) c) = 0) ∧
    (∀ c c' : Finset ι → Fin (C.rank (j + 1)) → add_monoid_algebra_int_indexed ι B,
      C.apply_diff_matrix j (c + c') = C.apply_diff_matrix j c + C.apply_diff_matrix j c')

def homotopy_formula : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (vertex : (ι → ℤ) → ι)
    (c : Finset ι → κ → add_monoid_algebra_int_indexed ι B),
    alternating_sum_over_subsets (boundary_operator vertex c) + boundary_operator vertex (alternating_sum_over_subsets c) = c

def reduction_step_preserves_properties : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (i₀ : ι) (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → add_monoid_algebra_int_indexed ι B),
    uniform_card_and_degree n c → degree_shifted_by_twist μ c →
    (∀ J l, ∀ a ∈ (c J l).coeff.support, ∃ i, 0 ≤ a i) →
    uniform_card_and_degree (n - 1) (boundary_operator (select_vertex i₀) c) ∧
      degree_shifted_by_twist μ (boundary_operator (select_vertex i₀) c)

def acyclic_in_degree : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B] (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → add_monoid_algebra_int_indexed ι B),
    uniform_card_and_degree n c → degree_shifted_by_twist μ c → alternating_sum_over_subsets c = 0 →
    (n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) →
    ∃ b, uniform_card_and_degree (n - 1) b ∧ degree_shifted_by_twist μ b ∧ alternating_sum_over_subsets b = c

def combined_homotopy_axioms : Prop :=
  homotopy_formula.{u} → reduction_step_preserves_properties.{u} → acyclic_in_degree.{u}

def lifting_with_support_and_weight_graded_flatness_complex_2 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : graded_complex ι B) (j : ℕ)
    (J : Finset ι) (m : ℤ) (u : Fin (C.rank (j + 1)) → add_monoid_algebra_int_indexed ι B),
    (∀ l, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (u l)) →
    (∀ k, coeff_support_sum_eq (C.twist_shift j m k) (((C.diff j).map (mv_polynomial_to_add_monoid_algebra_hom ι B)).mulVec u k)) →
    ∃ u' : Fin (C.rank (j + 1)) → add_monoid_algebra_int_indexed ι B, (∀ l, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (u' l)) ∧
      (∀ l, coeff_support_sum_eq (C.twist_shift (j + 1) m l) (u' l)) ∧
      ((C.diff j).map (mv_polynomial_to_add_monoid_algebra_hom ι B)).mulVec u' = ((C.diff j).map (mv_polynomial_to_add_monoid_algebra_hom ι B)).mulVec u

def kernel_lifting_lemma_graded_flatness_complex_2 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : graded_complex ι B) (j : ℕ) (d₀ : ℤ),
    C.exactness_above_degree j d₀ → ∀ (J : Finset ι), J.Nonempty → ∀ (m : ℤ)
    (w : Fin (C.rank (j + 1)) → add_monoid_algebra_int_indexed ι B), (∀ l, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (w l)) →
    (∀ l, coeff_support_sum_eq (C.twist_shift (j + 1) m l) (w l)) →
    ((C.diff j).map (mv_polynomial_to_add_monoid_algebra_hom ι B)).mulVec w = 0 →
    ∃ u : Fin (C.rank (j + 2)) → add_monoid_algebra_int_indexed ι B, (∀ l, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (u l)) ∧
      ((C.diff (j + 1)).map (mv_polynomial_to_add_monoid_algebra_hom ι B)).mulVec u = w

def step_extension_property : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : graded_complex ι B)
    (j n : ℕ) (m : ℤ) (e : Finset ι → Fin (C.rank (j + 1)) → add_monoid_algebra_int_indexed ι B),
    uniform_card_and_degree n e → degree_shifted_by_twist (C.twist_shift j m) (C.apply_diff_matrix j e) →
    ∃ e', uniform_card_and_degree n e' ∧ degree_shifted_by_twist (C.twist_shift (j + 1) m) e' ∧
      C.apply_diff_matrix j e' = C.apply_diff_matrix j e

def base_implies_step_extension_graded_flatness_complex_3 : Prop := lifting_with_support_and_weight_graded_flatness_complex_2.{u} → step_extension_property.{u}

def double_step_extension_property : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : graded_complex ι B)
    (j : ℕ) (d₀ : ℤ), C.exactness_above_degree j d₀ → ∀ (n : ℕ) (m : ℤ)
    (w : Finset ι → Fin (C.rank (j + 1)) → add_monoid_algebra_int_indexed ι B), 1 ≤ n → uniform_card_and_degree n w →
    degree_shifted_by_twist (C.twist_shift (j + 1) m) w → C.apply_diff_matrix j w = 0 →
    ∃ u, uniform_card_and_degree n u ∧ degree_shifted_by_twist (C.twist_shift (j + 2) m) u ∧ C.apply_diff_matrix (j + 1) u = w

def base_implies_double_step : Prop :=
  kernel_lifting_lemma_graded_flatness_complex_2.{u} → lifting_with_support_and_weight_graded_flatness_complex_2.{u} → double_step_extension_property.{u}

def backward_descent_property_graded_flatness_complex_2 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : graded_complex ι B) (q n : ℕ) (m d₀ : ℤ), n + 1 ≤ Fintype.card ι →
    (n + 2 ≤ Fintype.card ι → C.exactness_above_degree q d₀) →
    C.decomposition_property_graded_complex_exactness (q + 1) (n + 1) m → C.decomposition_property_graded_complex_exactness q n m

def main_inductive_hypotheses : Prop :=
  boundary_map_squares_to_zero_graded_flatness_complex_3.{u} → boundary_preserves_degree_and_weight.{u} → complex_boundary_preserves_degree_weight_graded_flatness_complex_2.{u} → complex_boundary_is_chain_map_graded_flatness_complex_2.{u} →
    step_extension_property.{u} → double_step_extension_property.{u} → acyclic_in_degree.{u} → backward_descent_property_graded_flatness_complex_2.{u}

def uniform_bound_property_graded_flatness_complex_2 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : graded_complex ι B) (n : ℕ) (m d₀ : ℤ), n ≤ Fintype.card ι →
    (∀ j, j + n + 2 ≤ Fintype.card ι → C.exactness_above_degree j d₀) →
    (∀ l, C.twist (Fintype.card ι - n) l < m + Fintype.card ι) →
    C.decomposition_property_graded_complex_exactness 0 n m

def eventual_vanishing_property_graded_flatness_complex_2 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : graded_complex ι B) (d₀ : ℤ),
    (∀ j, j + 2 ≤ Fintype.card ι → C.exactness_above_degree j d₀) →
    ∃ n₀ : ℤ, ∀ m, n₀ ≤ m → ∀ n ≤ Fintype.card ι, C.decomposition_property_graded_complex_exactness 0 n m

def base_change_eventual_vanishing_graded_flatness_complex_2 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : graded_complex ι B), ∃ n₀ : ℤ, ∀ (B' : Type u) [CommRing B'] (φ : B →+* B') (d₀ : ℤ),
    (∀ j, j + 2 ≤ Fintype.card ι → (C.map_graded_complex φ).exactness_above_degree j d₀) →
    ∀ m, n₀ ≤ m → ∀ n ≤ Fintype.card ι, (C.map_graded_complex φ).decomposition_property_graded_complex_exactness 0 n m

def module_free_finite_property_graded_flatness_complex_2 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : graded_complex ι B) (j : ℕ) (d : ℤ),
    Module.Free B (C.span_power j d) ∧ Module.Finite B (C.span_power j d)

def base_change_module_iso : Prop :=
  ∀ (ι B B' : Type u) [CommRing B] [CommRing B'] [Algebra B B'] (C : graded_complex ι B)
    (j : ℕ) (d : ℤ), ∃ e : B' ⊗[B] C.span_power j d ≃ₗ[B'] (C.map_graded_complex (algebraMap B B')).span_power j d,
    ∀ (x : C.span_power j d) (l : Fin (C.rank j)),
      (e (1 ⊗ₜ x)).1 l = MvPolynomial.map (algebraMap B B') (x.1 l)

def differential_exactness_property : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : graded_complex ι B) (j : ℕ),
    (∀ d, ∀ v ∈ C.span_power (j + 1) d, (C.diff j).mulVec v ∈ C.span_power j d) ∧
    ∀ d₀, C.exactness_above_degree j d₀ ↔ ∀ d, d₀ ≤ d → ∀ v ∈ C.span_power (j + 1) d, (C.diff j).mulVec v = 0 →
      ∃ u ∈ C.span_power (j + 2) d, (C.diff (j + 1)).mulVec u = v

def flat_base_change_exactness : Prop :=
  ∀ (B P Q R : Type u) [CommRing B] [AddCommGroup P] [Module B P] [AddCommGroup Q] [Module B Q]
    [AddCommGroup R] [Module B R] (f : P →ₗ[B] Q) (g : Q →ₗ[B] R),
    LinearMap.range f = LinearMap.ker g → Module.Flat B Q → Module.Flat B R →
    Module.Flat B (R ⧸ LinearMap.range g) →
    Module.Flat B (Q ⧸ LinearMap.range f) ∧
      ∀ (B' : Type u) [CommRing B'] [Algebra B B'],
        LinearMap.range (f.baseChange B') = LinearMap.ker (g.baseChange B')

def flat_base_change_vanishing_graded_flatness_complex_2 : Prop :=
  ∀ (ι B B' : Type u) [Fintype ι] [CommRing B] [CommRing B'] [Algebra B B']
    (C : graded_complex ι B) (d₀ : ℤ) (k : ℕ), (∀ j < k, C.exactness_above_degree j d₀) →
    (∀ d, d₀ ≤ d → Module.Flat B (C.cohomology_at_zero d)) →
    ∀ j < k, (C.map_graded_complex (algebraMap B B')).exactness_above_degree j d₀

def flat_hypotheses_conjunction : Prop :=
  module_free_finite_property_graded_flatness_complex_2.{u} → base_change_module_iso.{u} → differential_exactness_property.{u} → flat_base_change_exactness.{u} →
    flat_base_change_vanishing_graded_flatness_complex_2.{u}

def flat_base_change_vanishing_transfer : Prop :=
  ∀ (ι B B' : Type u) [Fintype ι] [CommRing B] [CommRing B'] [Algebra B B'] [Module.Flat B B']
    (C : graded_complex ι B) (j : ℕ) (d₀ : ℤ), C.exactness_above_degree j d₀ →
    (C.map_graded_complex (algebraMap B B')).exactness_above_degree j d₀

def conjecture_base_change_vanishing_transfer : Prop :=
  base_change_module_iso.{u} → differential_exactness_property.{u} → flat_base_change_vanishing_transfer.{u}

def nonzero_divisor_preserves_condition : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : graded_complex ι B) (x : B) (d₀ : ℤ) (k : ℕ),
    x ∈ nonZeroDivisors B → (∀ d, d₀ ≤ d → ∀ y : C.cohomology_at_zero d, x • y = 0 → y = 0) →
    (∀ j < k, C.exactness_above_degree j d₀) →
    ∀ j < k, (C.map_graded_complex (Ideal.Quotient.mk (Ideal.span {x}))).exactness_above_degree j d₀

def base_change_preserves_degree : Prop :=
  ∀ (ι B B' : Type u) [CommRing B] [CommRing B'] [Algebra B B'] (C : graded_complex ι B)
    (d : ℤ), Nonempty ((C.map_graded_complex (algebraMap B B')).cohomology_at_zero d ≃ₗ[B'] B' ⊗[B] C.cohomology_at_zero d)

def conjecture_base_change_preserves_degree : Prop :=
  base_change_module_iso.{u} → differential_exactness_property.{u} → base_change_preserves_degree.{u}

def flat_implies_projective_finite_graded_flatness_complex_2 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (C : graded_complex ι B)
    (d : ℤ), Module.Flat B (C.cohomology_at_zero d) →
    Module.Projective B (C.cohomology_at_zero d) ∧ Module.Finite B (C.cohomology_at_zero d)

def module_free_finite_implies_flat_implies_projective : Prop := module_free_finite_property_graded_flatness_complex_2.{u} → flat_implies_projective_finite_graded_flatness_complex_2.{u}

def graded_matrix_kernel_factorization : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (a b : ℕ)
    (D : Matrix (Fin a) (Fin b) (MvPolynomial ι B)) (ta : Fin a → ℤ) (tb : Fin b → ℤ),
    (∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n) →
    ∃ (c : ℕ) (matrix_product_identity_implication : Fin c → ℤ) (D' : Matrix (Fin b) (Fin c) (MvPolynomial ι B)),
      (∀ k l, D' k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = matrix_product_identity_implication l - tb k ∧ (D' k l).IsHomogeneous n) ∧
      D * D' = 0 ∧ ∀ v, D.mulVec v = 0 → ∃ u, D'.mulVec u = v

def graded_matrix_extends_to_complex : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (a b : ℕ)
    (D : Matrix (Fin a) (Fin b) (MvPolynomial ι B)) (ta : Fin a → ℤ) (tb : Fin b → ℤ),
    (∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n) →
    ∃ (C : graded_complex ι B) (h₀ : C.rank 0 = a) (h₁ : C.rank 1 = b),
      (∀ k, C.twist 0 k = ta (Fin.cast h₀ k)) ∧ (∀ l, C.twist 1 l = tb (Fin.cast h₁ l)) ∧
      (∀ k l, C.diff 0 k l = D (Fin.cast h₀ k) (Fin.cast h₁ l)) ∧ ∀ j d₀, C.exactness_above_degree j d₀

def conjecture_kernel_to_complex : Prop := graded_matrix_kernel_factorization.{u} → graded_matrix_extends_to_complex.{u}

end bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous
