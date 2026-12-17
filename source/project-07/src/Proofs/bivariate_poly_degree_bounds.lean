module
public import Proofs.hilbert_irreducibility_bivariate
public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
open Polynomial

def has_nontrivial_univariate_representative {m : ℕ} (I : Set (MvPolynomial (Fin m) ℚ)) (x : Fin m → ℤ) : Prop :=
  ∃ p : Fin m → ℚ[X], (∃ i, 0 < (p i).natDegree) ∧ (∀ i, (p i).eval 0 = x i) ∧ ∀ F ∈ I, MvPolynomial.aeval p F = 0

def bounded_counting_function (V : ℕ → ℕ) : Prop := ∀ g m : ℕ, m ≤ g → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ g) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ has_nontrivial_univariate_representative I x) →
      (T.card : ℝ) ≤ V g * X ^ (1 / (g + 1) : ℝ)

def half_module_hom (G : ℚ[X][X]) : MvPolynomial (Fin 2) ℚ :=
  G.eval₂ (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

def aeval_eval_composition : Prop := ∀ (S : Type) [CommRing S] [Algebra ℚ S] (G : ℚ[X][X]) (s t : S),
  MvPolynomial.aeval ![s, t] (half_module_hom G) = G.eval₂ (eval₂RingHom (algebraMap ℚ S) s) t

def bivariate_expansion : Prop := ∀ (G : ℚ[X][X]) (r : ℕ), bivariate_poly_degree_bound_bivariate_poly_degree_shift G r → (half_module_hom G).totalDegree ≤ r

def mv_encoding_krull_dim : Prop := ∀ G : ℚ[X][X], G ≠ 0 →
  ringKrullDim (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {half_module_hom G}) ≤ 1

def valuation_subrings_derivations : Prop := ∀ (G : ℚ[X][X]) (g : ℕ) (p q : ℚ[X]), bivariate_poly_irreducible_over_complex G → bivariate_poly_has_degree_g_point_on_field G g → 1 ≤ g →
  G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ[X]) p) q = 0 → p.natDegree = 0 ∧ q.natDegree = 0

def constant_factorization_degree_condition : Prop := ∀ (G : ℚ[X][X]) (r : ℕ) (p q : ℚ[X]), bivariate_poly_degree_bound_bivariate_poly_degree_shift G r →
  bivariate_poly_degree_r_nonvanishing G r → G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ[X]) p) q = 0 → p.natDegree = 0 ∧ q.natDegree = 0

def integer_point_counting_bound (V : ℕ → ℕ) : Prop := ∀ (r g : ℕ), r ≤ g → 2 ≤ g → ∀ (G : ℚ[X][X]) (a b : ℤ) (N : ℝ),
  bivariate_poly_irreducible_over_complex G → bivariate_poly_degree_bound_bivariate_poly_degree_shift G r → (∃ e, 1 ≤ e ∧ bivariate_poly_has_degree_g_point_on_field G e) → 1 ≤ N →
    ((shifted_box_integer_zeros_of_bivariate_poly G a b N).ncard : ℝ) ≤ V g * N ^ (1 / (g + 1) : ℝ)

def bounded_counting_property_bivariate_poly_degree_shift (V : ℕ → ℕ) : Prop := ∀ (r g : ℕ), r ≤ g → 2 ≤ g → ∀ (G : ℚ[X][X]) (X : ℝ), G ≠ 0 →
  bivariate_poly_degree_bound_bivariate_poly_degree_shift G r → bivariate_poly_degree_r_nonvanishing G r → 1 ≤ X → ((bounded_integer_zeros_of_bivariate_poly G X).ncard : ℝ) ≤ V g * X ^ (1 / (g + 1) : ℝ)

def shift_by_point_2 : Prop := ∀ V : ℕ → ℕ, bounded_counting_function V → shift_eval_identity_bivariate_poly_degree_shift → shift_preserves_degree_bound_bivariate_poly_degree_shift_3 → shift_ring_equiv →
  shift_invariance → aeval_eval_composition → bivariate_expansion → mv_encoding_krull_dim → valuation_subrings_derivations → integer_point_counting_bound V

def bounded_count_from_hypotheses : Prop := ∀ V : ℕ → ℕ, bounded_counting_function V → aeval_eval_composition → bivariate_expansion → mv_encoding_krull_dim →
  constant_factorization_degree_condition → bounded_counting_property_bivariate_poly_degree_shift V

def property_transfer_to_2 : Prop := ∀ V : ℕ → ℕ, integer_point_counting_bound V → subpolynomial_integer_zero_count

def property_transfer_to : Prop := ∀ V : ℕ → ℕ, bounded_counting_property_bivariate_poly_degree_shift V → teichmuller_eval_continuity

def subvariety_point_count_bound : Prop := ∀ m r : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ r) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ has_nontrivial_univariate_representative I x) →
      (T.card : ℝ) ≤ C * X ^ ε

def point_count_implies_counting_bound : Prop := ∀ V : ℕ → ℕ, bounded_counting_function V → subvariety_point_count_bound

end bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
