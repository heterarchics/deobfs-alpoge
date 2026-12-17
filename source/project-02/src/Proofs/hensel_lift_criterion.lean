import Proofs.height_bound_polynomials
import Proofs.system_encoding_descent

noncomputable section

open NumberField MvPolynomial Matrix MeasureTheory
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
open integral_covering_and_lifting

variable {R : Type} [CommRing R]

abbrev quotient_etale_pderiv_vanishing (R : Type) [CommRing R] : Type := MvPolynomial (Fin 3) R

def genus_2 (δ : ℕ) : ℕ := (δ - 1).choose 2

def gen_element_of_index_schanuel_main_existence (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : quotient_etale_pderiv_vanishing R) : R := aeval (fun m => G.coeff m) Δ

def braid_vector {A : Type} [CommRing A] [Algebra R A] (G : quotient_etale_pderiv_vanishing R) (x : Fin 3 → A) (i : Fin 3) : A := aeval x (pderiv i G)

def delta_polynomial_smooth_singularity_equivalence (δ : ℕ) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) : Prop := Δ.IsHomogeneous (3 * (δ - 1) ^ 2) ∧
  ∑ m ∈ Δ.support, (Δ.coeff m).natAbs ≤ 2 ^ (3 * δ) ^ 5 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] (G : quotient_etale_pderiv_vanishing L),
    G.IsHomogeneous δ → (gen_element_of_index_schanuel_main_existence Δ G = 0 ↔ ∃ x ≠ (0 : Fin 3 → L), braid_vector G x = 0)

def derivation_formally_unramified (G : quotient_etale_pderiv_vanishing R) : Prop := ∀ (L : Type) [Field L] [Algebra R L] (x y : Fin 3 → L) (i : Fin 3), x i ≠ 0 → y i = 0 →
  aeval x G = 0 → braid_vector G x = 0 → (∀ j ≠ i, ∑ k, aeval x (pderiv k (pderiv j G)) * y k = 0) → y = 0

def hensel_lift_data (G : quotient_etale_pderiv_vanishing R) (x : Fin 3 → R) (X : Fin 3 → R⸨X⸩) (ρ : R⸨X⸩) : Prop := aeval X G = 0 ∧
  (∀ i, (X i).coeff 0 = x i ∧ ∀ n < 0, (X i).coeff n = 0) ∧ (∀ n < 0, ρ.coeff n = 0) ∧ IsUnit (ρ.coeff 0) ∧
    X ⨯₃ (fun i => LaurentSeries.derivative R (X i)) = ρ • braid_vector G X

def is_integral_over_adjoin (X : Fin 3 → R⸨X⸩) (y : R⸨X⸩) : Prop := ∀ l : Fin 3 → R, ∑ i, l i * (X i).coeff 0 = 0 →
  ∃ (n : ℕ) (H : quotient_etale_pderiv_vanishing R), H.IsHomogeneous n ∧ y * (∑ i, l i • X i) ^ n = aeval X H

def special_subalgebra (X : Fin 3 → R⸨X⸩) : Subalgebra R R⸨X⸩ := Algebra.adjoin R {y | is_integral_over_adjoin X y}

def normalized_hensel_setup (δ : ℕ) (G : quotient_etale_pderiv_vanishing R) (X : Fin 3 → R⸨X⸩) : Prop := G.IsHomogeneous δ ∧ nonzero_solution_implies_nonvanishing_jacobian G ∧
  G.coeff (Finsupp.single 2 δ) = 1 ∧ X 0 = HahnSeries.single 1 1 ∧ X 1 = 1 ∧ ∃ ρ, hensel_lift_data G ![0, 1, 0] X ρ

def bounded_integral_presentation : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L],
  (∀ (a b : ℕ) (G H : quotient_etale_pderiv_vanishing L), 0 < a → 0 < b → G.IsHomogeneous a → H.IsHomogeneous b →
    ∃ x ≠ (0 : Fin 3 → L), eval x G = 0 ∧ eval x H = 0) ∧
  ∀ (m : ℕ) (F q : Fin 3 → quotient_etale_pderiv_vanishing L), (∀ i, (F i).IsHomogeneous m) → (∀ x, (∀ i, eval x (F i) = 0) → x = 0) →
    (∀ i, (q i).totalDegree < m) → ∑ i, q i * F i = 0 → q = 0

def determinant_ideal_condition : Prop := ∀ (L : Type) [Field L] (A : Matrix (Fin 3) (Fin 3) (quotient_etale_pderiv_vanishing L)),
  (∀ A', A' *ᵥ X = A *ᵥ X → A'.det - A.det ∈ Ideal.span (Set.range (A *ᵥ X))) ∧
    ∀ e : ℕ, (∀ i, X i ^ e ∈ Ideal.span (Set.range (A *ᵥ X))) → A.det ∉ Ideal.span (Set.range (A *ᵥ X))

def homogeneous_polynomials : Prop := ∀ δ, 2 ≤ δ → ∃ Δ, delta_polynomial_smooth_singularity_equivalence δ Δ

def gradient_vanishing_mod_ideal : Prop := ∀ δ Δ, 3 ≤ δ → delta_polynomial_smooth_singularity_equivalence δ Δ → ∀ (R : Type) [CommRing R] (G : quotient_etale_pderiv_vanishing R) (x : Fin 3 → R) (i : Fin 3)
  (I : Ideal R), G.IsHomogeneous δ → x i = 1 → (∀ j, braid_vector G x j ∈ I) → (eval x G = 0 → gen_element_of_index_schanuel_main_existence Δ G ∈ I ^ 2) ∧
    ∀ (y : Fin 3 → R) (k : Fin 3), eval x G ∈ I → y i = 0 → y k = 1 →
      (∀ j ≠ i, ∑ k, eval x (pderiv k (pderiv j G)) * y k ∈ I) → gen_element_of_index_schanuel_main_existence Δ G ∈ I ^ 2

def simple_derivative_bound : Prop := ∀ δ Δ, 3 ≤ δ → delta_polynomial_smooth_singularity_equivalence δ Δ → ∀ (G : quotient_etale_pderiv_vanishing ℂ) (x : Fin 3 → ℂ), G.IsHomogeneous δ →
  (∀ m, ‖G.coeff m‖ ≤ 1) → ‖gen_element_of_index_schanuel_main_existence Δ G‖ ≤ 2 ^ (3 * δ) ^ 5 ∧
    (‖x‖ = 1 → eval x G = 0 → ‖gen_element_of_index_schanuel_main_existence Δ G‖ ≤ 2 ^ (3 * δ) ^ 7 * ‖braid_vector G x‖ ^ 2)

def counting_bound_axioms : Prop := ∀ δ Δ, 3 ≤ δ → delta_polynomial_smooth_singularity_equivalence δ Δ → ∀ (O : Type) [CommRing O] [IsLocalRing O]
  [Finite (IsLocalRing.ResidueField O)] (G : quotient_etale_pderiv_vanishing O), G.IsHomogeneous δ →
    gen_element_of_index_schanuel_main_existence Δ G ∉ IsLocalRing.maximalIdeal O ^ 2 → derivation_formally_unramified (map (IsLocalRing.residue O) G)

def integrality_resultants : Prop := ∀ δ Δ, 3 ≤ δ → delta_polynomial_smooth_singularity_equivalence δ Δ → ∀ (O E : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Field E] [Algebra O E] [IsFractionRing O E] (G : quotient_etale_pderiv_vanishing O) (x : Fin 3 → E)
  (X : Fin 3 → E⸨X⸩) (ρ c : E⸨X⸩) (i : Fin 3), G.IsHomogeneous δ → gen_element_of_index_schanuel_main_existence Δ G ≠ 0 → x ≠ 0 →
  hensel_lift_data (map (algebraMap O E) G) x X ρ → c ≠ 0 → (∀ j, bounded_support_step (algebraMap O E).range (c * X j)) →
    (x i ^ (δ - 3) * ρ.coeff 0) ^ 2 * algebraMap O E (gen_element_of_index_schanuel_main_existence Δ G) ∈ (algebraMap O E).range ∧
      (derivation_formally_unramified (map (IsLocalRing.residue O) G) → x i ^ (δ - 3) * ρ.coeff 0 ∈ (algebraMap O E).range)

def holomorphic_polynomial_eval : Prop := ∀ (δ : ℕ) (G : quotient_etale_pderiv_vanishing ℂ) (U : Set ℂ) (X : ℂ → Fin 3 → ℂ), 2 ≤ δ → G.IsHomogeneous δ → nonzero_solution_implies_nonvanishing_jacobian G →
  IsOpen U → DifferentiableOn ℂ X U → (∀ s ∈ U, eval (X s) G = 0 ∧ X s ≠ 0 ∧ ∀ s' ∈ U, X s ⨯₃ X s' = 0 → s = s') →
    ∫⁻ s in U, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) ≤ 100 * δ

def laurent_series_analysis : Prop := ∀ (δ a n : ℕ) (G H H' : quotient_etale_pderiv_vanishing ℂ) (x : Fin 3 → ℂ) (X : Fin 3 → ℂ⸨X⸩) (ρ c y z : ℂ⸨X⸩) (m : ℝ),
  3 ≤ δ → G.IsHomogeneous δ → nonzero_solution_implies_nonvanishing_jacobian G → x ≠ 0 → hensel_lift_data G x X ρ → leading_term_at_k a y → leading_term_at_k (a + 1) z →
  bounded_support_step {w | ‖w‖ ≤ 1} y → bounded_support_step {w | ‖w‖ ≤ 1} z → c ≠ 0 → (∀ j, c * X j ∈ Algebra.adjoin ℂ {y, z}) →
  H.IsHomogeneous n → H'.IsHomogeneous n → aeval X H' ≠ 0 → y * aeval X H' = z * aeval X H →
  (∀ w : Fin 3 → ℂ, ‖w‖ = 1 → eval w G = 0 → m ≤ ‖braid_vector G w‖) → ‖x‖ ^ (δ - 3) * ‖ρ.coeff 0‖ * m ≤ 10 ^ 4 * δ

def hensel_laurent_derivatives : Prop := ∀ (δ : ℕ) (R : Type) [CommRing R] (G : quotient_etale_pderiv_vanishing R), G.IsHomogeneous δ →
  (eval ![0, 1, 0] G = 0 → IsUnit (braid_vector G (![0, 1, 0] : Fin 3 → R) 2) →
    ∃ X ρ, X 0 = HahnSeries.single 1 1 ∧ X 1 = 1 ∧ hensel_lift_data G ![0, 1, 0] X ρ) ∧ ∀ x X ρ, hensel_lift_data G x X ρ →
  (∀ y, y ∈ special_subalgebra X ↔ is_integral_over_adjoin X y) ∧
  (∀ (R' : Type) [CommRing R'] (φ : R →+* R'), hensel_lift_data (map φ G) (φ ∘ x) (fun i => (X i).map φ) (ρ.map φ)) ∧
  (∀ μ Φ, graded_automorphism μ Φ → (special_subalgebra X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = special_subalgebra (Φ ∘ X) ∧
    ∃ ρ', hensel_lift_data G x (Φ ∘ X) ρ' ∧ ρ'.coeff 0 = μ * ρ.coeff 0) ∧
  (∀ (M : GL (Fin 3) R) (c : Rˣ) (G' : quotient_etale_pderiv_vanishing R), G = C (c : R) * aeval (M.1.map C *ᵥ MvPolynomial.X) G' →
    special_subalgebra (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = special_subalgebra X ∧
      ∃ ρ', hensel_lift_data G' (M.1 *ᵥ x) (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) ρ') ∧
  (IsField R → x ≠ 0 → braid_vector G x ≠ 0 → ∀ X' ρ', hensel_lift_data G x X' ρ' →
    ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), graded_automorphism μ Φ ∧ (special_subalgebra X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = special_subalgebra X')

def local_normalization : Prop := ∀ (δ : ℕ) (O : Type) [CommRing O] [IsLocalRing O] (G : quotient_etale_pderiv_vanishing O) (x : Fin 3 → O),
  G.IsHomogeneous δ → nonzero_solution_implies_nonvanishing_jacobian G → eval x G = 0 → (∃ i, IsUnit (x i)) → IsUnit ((δ + 2).factorial : O) →
    ∃ (M : GL (Fin 3) O) (c : Oˣ) (X : Fin 3 → O⸨X⸩), M.1 *ᵥ ![0, 1, 0] = x ∧
      normalized_hensel_setup δ (C (c : O) * aeval (M.1.map C *ᵥ MvPolynomial.X) G) X

def kernel_intersection_bound : Prop := ∀ (δ : ℕ) (R : Type) [CommRing R] [IsDomain R] (G : quotient_etale_pderiv_vanishing R) X, normalized_hensel_setup δ G X →
  ∀ n (H : quotient_etale_pderiv_vanishing R), H.IsHomogeneous n → aeval X H = 0 → G ∣ H

def hahn_series_homogeneous : Prop := ∀ (δ : ℕ) (R : Type) [CommRing R] (G : quotient_etale_pderiv_vanishing R) X, normalized_hensel_setup δ G X → ∃ θ : ℕ → Fin (genus_2 δ) → R,
  ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : R →+* R'),
    (∀ c : ℕ →₀ R', (c.sum fun n a => a • (φ ∘ θ n)) = 0 ↔
      ∃ y ∈ special_subalgebra fun i => (X i).map φ, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) ∧
    (∀ y ∈ special_subalgebra fun i => (X i).map φ, (∀ n ≤ 0, y.coeff n = 0) → y = 0) ∧
    (IsField R' → Submodule.span R' (Set.range fun n => φ ∘ θ n) = ⊤)

def height_bound_transcendence : Prop := ∀ (δ : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsLocalRing O] (G : quotient_etale_pderiv_vanishing O) X, normalized_hensel_setup δ G X →
  ∃ D : step_function_structure_matrix_step_filtration_foundations O (genus_2 δ), D.good_hypotheses ∧ ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : O →+* R'),
    (D.map φ).ring = special_subalgebra fun i => (X i).map φ

def integral_closure_and_clearing_denominators : Prop := ∀ (δ : ℕ) (L : Type) [Field L] (G : quotient_etale_pderiv_vanishing L) X, normalized_hensel_setup δ G X →
  (IsAlgClosed L → IsIntegrallyClosed (special_subalgebra X)) ∧ ∃ c ≠ (0 : L⸨X⸩), ∀ i, c * X i ∈ special_subalgebra X

def hahn_series_splitting : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (g : ℕ) (D : step_function_structure_matrix_step_filtration_foundations R g), 0 < g →
  IsUnit (small g : R) → D.good_hypotheses → D.discriminant_divisibility_discriminant_fiber_algebra (fun _ : Unit => 1) → Algebra.Smooth R D.ring

def main_statement_prop : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩) (w : FinitePlace F)
  (O : Subring F) (D : step_function_structure_matrix_step_filtration_foundations O g) (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), 0 < g → (∀ a, a ∈ O ↔ w a ≤ 1) → w (small g) = 1 → D.good_hypotheses →
  D.discriminant_divisibility_discriminant_fiber_algebra (fun _ : Unit => 1) → graded_automorphism μ Φ → A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (D.map O.subtype).ring → height_bounds_product_formula g A w.1

def extended_curve_data : Prop := ∀ δ Δ, 3 ≤ δ → delta_polynomial_smooth_singularity_equivalence δ Δ → ∀ (F : Type) [Field F] [NumberField F] (G : quotient_etale_pderiv_vanishing F)
  (x : Fin 3 → F), G.IsHomogeneous δ → nonzero_solution_implies_nonvanishing_jacobian G → eval x G = 0 → x ≠ 0 → ∃ X ρ, hensel_lift_data G x X ρ ∧
    smooth_subalgebra_with_pole_count (genus_2 δ) (special_subalgebra X) ∧ (∀ (w : FinitePlace F) (a : F), w (small (genus_2 δ)) = 1 →
      (∀ m, w (a * G.coeff m) ≤ 1) → w (gen_element_of_index_schanuel_main_existence Δ (C a * G)) = 1 → height_bounds_product_formula (genus_2 δ) (special_subalgebra X) w.1) ∧
    ∀ (E : Type) [Field E] [Algebra F E] (v : AbsoluteValue E ℝ) (ι : special_subalgebra X →ₐ[F] E⸨X⸩) μ, local_chart_compatibility (genus_2 δ) v ι μ →
      ∃ (X' : Fin 3 → E⸨X⸩) (ρ' c y z : E⸨X⸩) (n : ℕ) (H H' : quotient_etale_pderiv_vanishing E),
        hensel_lift_data (map (algebraMap F E) G) (algebraMap F E ∘ x) X' ρ' ∧ ρ'.coeff 0 = μ * algebraMap F E (ρ.coeff 0) ∧
        leading_term_at_k (2 * genus_2 δ) y ∧ leading_term_at_k (2 * genus_2 δ + 1) z ∧ bounded_support_step {w | v w ≤ 1} y ∧ bounded_support_step {w | v w ≤ 1} z ∧ c ≠ 0 ∧
        (∀ j, c * X' j ∈ Algebra.adjoin E {y, z}) ∧ H.IsHomogeneous n ∧ H'.IsHomogeneous n ∧ aeval X' H' ≠ 0 ∧
        y * aeval X' H' = z * aeval X' H

def bound_propagation_property : Prop := ∀ (δ r : ℕ) (ε B : ℝ), 3 ≤ δ → 0 ≤ ε → ε ≤ 1 → uniform_height_bound_statement_height_bound_conjectures_3_2 (genus_2 δ) r ε B →
  height_bound_for_homogeneous_polynomial_zeros δ r (3 * (δ - 1) ^ 2 * ε) (max B 0 + r * (2 * (3 * δ) ^ 7 + 2 * small (genus_2 δ)))

def constructible_set_conclusion_bundle : Prop := explicit_height_bound_integral_covering_and_lifting → explicit_height_bound_with_ackermann ∧ log_height_bound_for_roots_field_extension_valuation

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
