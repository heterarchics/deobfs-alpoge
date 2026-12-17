module
public import Proofs.diophantine_approx_bound_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.cross_ratio_and_torsion_bounds
open NumberField Height IsDedekindDomain Real Module MvPolynomial
variable {F : Type} [Field F]

def cross_product_2d_cross_ratio_and_torsion_bounds (x y : Fin 2 → F) : F := x 0 * y 1 - x 1 * y 0
def cross_ratio_ratio (a b c u : Fin 2 → F) : F := cross_product_2d_cross_ratio_and_torsion_bounds a u * cross_product_2d_cross_ratio_and_torsion_bounds b c / (cross_product_2d_cross_ratio_and_torsion_bounds a b * cross_product_2d_cross_ratio_and_torsion_bounds u c)
def pairwise_nondegenerate {k : ℕ} (x : Fin k → Fin 2 → F) : Prop := ∀ i j, i ≠ j → cross_product_2d_cross_ratio_and_torsion_bounds (x i) (x j) ≠ 0
def cross_ratio_of_embedding {k : ℕ} (x : Fin k → Fin 2 → F) (q : Fin 4 ↪ Fin k) : F := cross_ratio_ratio (x (q 0)) (x (q 1)) (x (q 2)) (x (q 3))
def permuted_cross_product_inverse {k : ℕ} (x : Fin k → Fin 2 → F) (σ : Equiv.Perm (Fin k)) : F :=
  (∏ i, cross_product_2d_cross_ratio_and_torsion_bounds (x (σ i)) (x (σ (finRotate k i))))⁻¹

structure HomogeneousCoprimeForm (F : Type) [Field F] (δ : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous δ
  coprime : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0
namespace HomogeneousCoprimeForm
variable {δ : ℕ} (f : HomogeneousCoprimeForm F δ)
def lift (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)
def has_degenerate_orbit (x : Fin 2 → F) : Prop := x ≠ 0 ∧ ∃ i j : ℕ, i < j ∧ cross_product_2d_cross_ratio_and_torsion_bounds (f.lift^[i] x) (f.lift^[j] x) = 0
def bounded_degenerate_points (B : ℕ) : Prop := {P : Projectivization F (Fin 2 → F) | f.has_degenerate_orbit P.rep}.encard ≤ B
variable [NumberField F]
def size : ℝ := logHeight (fun p : Fin 2 × Fin (δ + 1) =>
  (f.form p.1).coeff (Finsupp.single (0 : Fin 2) (p.2 : ℕ) + Finsupp.single (1 : Fin 2) (δ - (p.2 : ℕ)))) + finrank ℚ F
def frobenius_data_unitary_approximation_setup (g : HomogeneousCoprimeForm F δ) (M : GL (Fin 2) F) : Prop := ∀ x, g.lift (M.val.mulVec x) = M.val.mulVec (f.lift x)
def gaussian_space_structure : Prop := f.has_degenerate_orbit ![0, 1] ∧ f.has_degenerate_orbit ![1, 1] ∧ f.has_degenerate_orbit ![1, 0]
def minimal_size_among_equivariant : Prop := f.gaussian_space_structure ∧ ∀ g M, f.frobenius_data_unitary_approximation_setup g M → g.gaussian_space_structure → f.size ≤ g.size
def sub_equiv_mapped_inductive : Prop := f.minimal_size_among_equivariant ∧ IntermediateField.adjoin ℚ {t : F | f.has_degenerate_orbit ![t, 1]} = ⊤
end HomogeneousCoprimeForm

def height_conjectures_and_cross_ratio : Prop := ∀ δ, 2 ≤ δ → ∀ d, ∃ B, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ f : HomogeneousCoprimeForm F δ, f.bounded_degenerate_points B
def uniform_bounded_torsion_bound : Prop := ∀ δ, 2 ≤ δ → ∀ (F : Type) [Field F] [NumberField F], ∃ B, ∀ f : HomogeneousCoprimeForm F δ, f.bounded_degenerate_points B
def bounded_torsion_points_on_elliptic_curve_cross_ratio_and_torsion_bounds_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F], ∃ B : ℕ,
  ∀ (E : WeierstrassCurve F) [E.IsElliptic], {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ B
def degree_bounded_torsion_points : Prop := ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F], finrank ℚ F = d →
  ∀ (E : WeierstrassCurve F) [E.IsElliptic], {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ B

variable [NumberField F] {k : ℕ}
def non_unit_prime_height_sum (x : Fin k → Fin 2 → F) : ℝ := ∑ᶠ (v : HeightOneSpectrum (𝓞 F))
  (_ : ∃ q, v.valuation F (cross_ratio_of_embedding x q) ≠ 1), log (Ideal.absNorm v.asIdeal)
def log_height_one_sum (x : Fin k → Fin 2 → F) : ℝ := ∑ q, logHeight₁ (cross_ratio_of_embedding x q)
def weighted_homogeneous_polynomial_cross_ratio_and_torsion_bounds (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) : Prop :=
  G ≠ 0 ∧ ∀ i, G.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) e

def height_upper_bound_with_discriminant_cross_ratio_and_torsion_bounds : Prop := ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), weighted_homogeneous_polynomial_cross_ratio_and_torsion_bounds G e ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, pairwise_nondegenerate x →
    aeval (fun p => x p.1 p.2) G ≠ 0 →
    logHeight (permuted_cross_product_inverse x) ≤ non_unit_prime_height_sum x + ε * log_height_one_sum x + log |(discr F : ℝ)| + C
def height_upper_bound_scaled_discriminant : Prop := ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), weighted_homogeneous_polynomial_cross_ratio_and_torsion_bounds G e ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, pairwise_nondegenerate x →
    aeval (fun p => x p.1 p.2) G ≠ 0 →
    logHeight (permuted_cross_product_inverse x) ≤ non_unit_prime_height_sum x + ε * log_height_one_sum x + C * (1 + log |(discr F : ℝ)|)
def height_decomposition_bound_cross_ratio_and_torsion_bounds : Prop := ∀ k, 13 ≤ k → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F),
  pairwise_nondegenerate x → log_height_one_sum x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (permuted_cross_product_inverse x) - non_unit_prime_height_sum x) +
    10 * k ^ 2 * non_unit_prime_height_sum x + C * finrank ℚ F
def reduction_map_structure : Prop := (∀ δ, 2 ≤ δ → ∀ d, ∃ B, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ f : HomogeneousCoprimeForm F δ, f.sub_equiv_mapped_inductive → f.bounded_degenerate_points B) → height_conjectures_and_cross_ratio
def extension_of_torsion_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ B : ℕ), 2 ≤ B →
  (∀ f : HomogeneousCoprimeForm F δ, f.minimal_size_among_equivariant → f.bounded_degenerate_points B) → ∀ f : HomogeneousCoprimeForm F δ, f.bounded_degenerate_points B
def height_bound_by_complexity : Prop := ∀ δ, 2 ≤ δ → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousCoprimeForm F δ) x,
  f.has_degenerate_orbit x → logHeight x ≤ C * f.size
def homogeneous_polynomials : Prop := ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) → IntermediateField.adjoin ℚ S = ⊤ → log |(discr F : ℝ)| ≤ C * J
def prime_height_power_bound : Prop := ∀ δ, 2 ≤ δ → ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousCoprimeForm F δ)
  (x : Fin (δ ^ j) → Fin 2 → F), pairwise_nondegenerate x → (∀ i, f.has_degenerate_orbit (x i)) → non_unit_prime_height_sum x ≤ C * δ ^ j * j * f.size
def choice {δ : ℕ} (f : HomogeneousCoprimeForm F δ) (u : Fin k → Fin 2 → F) (s : Fin k → Bool) : Fin k → Fin 2 → F :=
  fun i => if s i then f.lift (u i) else u i
def ultraproduct_transfer_framework : Prop := ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousCoprimeForm F δ),
  f.minimal_size_among_equivariant → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.has_degenerate_orbit (u i)) →
    (∀ s, pairwise_nondegenerate (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ log_height_one_sum (choice f u s)
def good_hypothesis : Prop := ∀ δ, 1 ≤ δ → ∀ k e, ∃ B, ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, weighted_homogeneous_polynomial_cross_ratio_and_torsion_bounds G e →
  ∀ (F : Type) [Field F] [NumberField F] (f : HomogeneousCoprimeForm F δ), ¬ f.bounded_degenerate_points B → ∃ u : Fin k → Fin 2 → F,
    (∀ i, f.has_degenerate_orbit (u i)) ∧ ∀ s, pairwise_nondegenerate (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0
def bounded_log_height_finite : Prop := ∀ (d : ℕ) (J : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  {t : F | logHeight₁ t ≤ J}.encard ≤ B
def field_structure_main_convergence : Prop := height_upper_bound_with_discriminant_cross_ratio_and_torsion_bounds → height_decomposition_bound_cross_ratio_and_torsion_bounds → reduction_map_structure → height_bound_by_complexity → homogeneous_polynomials → prime_height_power_bound → ultraproduct_transfer_framework → good_hypothesis →
  bounded_log_height_finite → height_conjectures_and_cross_ratio
def main_implication_chain_two_cross_ratio_and_torsion_bounds : Prop := height_upper_bound_scaled_discriminant → height_decomposition_bound_cross_ratio_and_torsion_bounds → extension_of_torsion_bound → height_bound_by_complexity → prime_height_power_bound → ultraproduct_transfer_framework → good_hypothesis →
  bounded_log_height_finite → uniform_bounded_torsion_bound
def hypothesis_pair_implications : Prop := (diophantine_approximation_height_bounds.affine_slope_growth_bound_diophantine_approximation_height_bounds → height_upper_bound_with_discriminant_cross_ratio_and_torsion_bounds) ∧ (diophantine_approximation_height_bounds.uniform_linear_growth_bound → height_upper_bound_scaled_discriminant)
def bounded_torsion_points_on_elliptic_curve_cross_ratio_and_torsion_bounds_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (B : ℕ),
  (∀ f : HomogeneousCoprimeForm F 4, f.bounded_degenerate_points B) → ∀ (E : WeierstrassCurve F) [E.IsElliptic],
    {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ (2 * B : ℕ)
end bounded_height_framework.cross_ratio_and_torsion_bounds
