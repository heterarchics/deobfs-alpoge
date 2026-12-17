module
public import Proofs.bivariate_poly_integer_zeros

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
open Polynomial Matrix

def bivariate_degree_bounds_2 : Prop := ∀ (r : ℕ) (G H : ℚ[X][X]), Irreducible G → ¬ G ∣ H → bivariate_poly_degree_bound_bivariate_poly_degree_shift G r →
  bivariate_poly_degree_bound_bivariate_poly_degree_shift H r → {p : ℚ × ℚ | G.evalEval p.1 p.2 = 0 ∧ H.evalEval p.1 p.2 = 0}.encard ≤ (2 * r ^ 3 : ℕ)

def integer_nullspace_bound_bivariate_poly_degree_shift : Prop := ∀ (m N : ℕ) (M : Matrix (Fin m) (Fin N) ℤ) (A : ℝ), 1 ≤ A → (∀ i k, |(M i k : ℝ)| ≤ A) →
  (∃ v : Fin N → ℚ, v ≠ 0 ∧ (M.map (Int.cast : ℤ → ℚ)) *ᵥ v = 0) →
    ∃ w : Fin N → ℤ, w ≠ 0 ∧ M *ᵥ w = 0 ∧ ∀ k, |(w k : ℝ)| ≤ (N.factorial : ℝ) * A ^ N

def height_threshold_bivariate_poly_degree_shift (r : ℕ) : ℕ := 16 * r ^ 3 + ((r + 1) ^ 2).factorial + 2 * r * (r + 1) ^ 2

def resultant_degree_bounds_3 : Prop := ∀ (r : ℕ) (G : ℚ[X][X]) (X : ℝ), Irreducible G → bivariate_poly_degree_bound_bivariate_poly_degree_shift G r → 1 ≤ X →
  (height_threshold_bivariate_poly_degree_shift r : ℝ) < (bounded_integer_zeros_of_bivariate_poly G X).ncard → ∃ c : ℚ, c ≠ 0 ∧
    bivariate_poly_coeff_integer_bounded (C (C c) * G) (height_threshold_bivariate_poly_degree_shift r * (X + 1) ^ height_threshold_bivariate_poly_degree_shift r)

def adjoin_root_properties : Prop := ∀ G : ℚ[X][X], Irreducible G → 0 < G.natDegree →
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (t y : K), valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y

def algebraic_element_rationality : Prop := ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K),
  bivariate_poly_irreducible_over_complex G → valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y → ∀ x : K, IsAlgebraic ℚ x → ∃ c : ℚ, algebraMap ℚ K c = x

def rational_point_density : Prop := ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K),
  valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y → (∀ x : K, IsAlgebraic ℚ x → ∃ c : ℚ, algebraMap ℚ K c = x) →
    valuation_height_bounds_4.heights_valuations_kahler.transcendental_extension_with_trivial_residues_heights_valuations_kahler ℚ K

def unit_reflection : Prop := ∀ G : ℚ[X][X], bivariate_poly_irreducible_over_complex G → Irreducible G

def bounded_integer_zeros : Prop := ∀ r : ℕ, ∃ B : ℕ, ∀ G : ℚ[X][X], Irreducible G → bivariate_poly_degree_bound_bivariate_poly_degree_shift G r →
  (∃ g, 2 ≤ g ∧ bivariate_poly_has_degree_g_point_on_field G g) → {p : ℤ × ℤ | G.evalEval (p.1 : ℚ) (p.2 : ℚ) = 0}.encard ≤ B

def subexponential_real_zeros_zero : Prop := ∀ (r : ℕ) (A δ : ℝ), 0 < δ → ∃ J₀ : ℝ, ∀ J, J₀ ≤ J →
  ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K), bivariate_poly_degree_bound_bivariate_poly_degree_shift G r →
    bivariate_poly_coeff_integer_bounded G (Real.exp (A * J)) → valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y → valuation_height_bounds_4.heights_valuations_kahler.transcendental_extension_with_trivial_residues_heights_valuations_kahler ℚ K →
      valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank ℚ K = 0 → bivariate_poly_degree_r_nonvanishing G r → ((bounded_integer_zeros_of_bivariate_poly G (Real.exp J)).ncard : ℝ) ≤ Real.exp (δ * J)

def subexponential_real_zeros_one : Prop := ∀ (r : ℕ) (A δ : ℝ), 0 < δ → ∃ J₀ : ℝ, ∀ J, J₀ ≤ J →
  ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K), bivariate_poly_degree_bound_bivariate_poly_degree_shift G r →
    bivariate_poly_coeff_integer_bounded G (Real.exp (A * J)) → valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y → valuation_height_bounds_4.heights_valuations_kahler.transcendental_extension_with_trivial_residues_heights_valuations_kahler ℚ K →
      valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank ℚ K = 1 → ((bounded_integer_zeros_of_bivariate_poly G (Real.exp J)).ncard : ℝ) ≤ Real.exp (δ * J)

def shift_eval_identity_bivariate_poly_degree_shift : Prop := ∀ (G : ℚ[X][X]) (a b x y : ℚ), (shift G a b).evalEval x y = G.evalEval (x + a) (y + b)

def shift_preserves_degree_bound_bivariate_poly_degree_shift_3 : Prop := ∀ (G : ℚ[X][X]) (a b : ℚ) (r : ℕ), bivariate_poly_degree_bound_bivariate_poly_degree_shift G r → bivariate_poly_degree_bound_bivariate_poly_degree_shift (shift G a b) r

def shift_ring_equiv : Prop := ∀ (G : ℚ[X][X]) (a b : ℚ), bivariate_poly_irreducible_over_complex G → bivariate_poly_irreducible_over_complex (shift G a b)

def shift_invariance : Prop := ∀ (G : ℚ[X][X]) (a b : ℚ) (g : ℕ), bivariate_poly_has_degree_g_point_on_field G g → bivariate_poly_has_degree_g_point_on_field (shift G a b) g

def teichmuller_eval_continuity : Prop := ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ (G : ℚ[X][X]) (X : ℝ), bivariate_poly_irreducible_over_complex G →
  bivariate_poly_degree_bound_bivariate_poly_degree_shift G r → bivariate_poly_degree_r_nonvanishing G r → 1 ≤ X → ((bounded_integer_zeros_of_bivariate_poly G X).ncard : ℝ) ≤ C * X ^ ε

def subpolynomial_integer_zero_count : Prop := ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ (G : ℚ[X][X]) (a b : ℤ) (N : ℝ),
  bivariate_poly_irreducible_over_complex G → bivariate_poly_degree_bound_bivariate_poly_degree_shift G r → (∃ g, 1 ≤ g ∧ bivariate_poly_has_degree_g_point_on_field G g) → 1 ≤ N →
    ((shifted_box_integer_zeros_of_bivariate_poly G a b N).ncard : ℝ) ≤ C * N ^ ε

def existence_of_g_under_hypotheses : Prop :=
  unit_reflection → adjoin_root_properties → algebraic_element_rationality → rational_point_density →
    ∀ G : ℚ[X][X], bivariate_poly_irreducible_over_complex G → 0 < G.natDegree → ∃ g, bivariate_poly_has_degree_g_point_on_field G g

def hypothesis_chain : Prop := bivariate_degree_bounds_2 → integer_nullspace_bound_bivariate_poly_degree_shift → resultant_degree_bounds_3

def bounded_rational_points_implies_bounded_integer_zeros : Prop := valuation_height_bounds_4.heights_valuations_kahler.bounded_rational_points_on_curves → bounded_integer_zeros

def subpolynomial_from_main_hypotheses : Prop := unit_reflection → (∀ G : ℚ[X][X], bivariate_poly_irreducible_over_complex G → 0 < G.natDegree → ∃ g, bivariate_poly_has_degree_g_point_on_field G g) →
  resultant_degree_bounds_3 → bounded_integer_zeros → subexponential_real_zeros_zero → subexponential_real_zeros_one → teichmuller_eval_continuity

def subpolynomial_integer_from_shift_hypotheses : Prop := unit_reflection → shift_eval_identity_bivariate_poly_degree_shift → shift_preserves_degree_bound_bivariate_poly_degree_shift_3 → shift_ring_equiv → shift_invariance →
  resultant_degree_bounds_3 → bounded_integer_zeros → subexponential_real_zeros_one → subpolynomial_integer_zero_count

end bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
