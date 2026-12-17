module
public import Proofs.diophantine_approx_bound_3

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open NumberField Height IsDedekindDomain Real Module MvPolynomial

variable {F : Type} [Field F]

def pair_determinant_height_conjectures_and_cross_ratio (x y : Fin 2 → F) : F := x 0 * y 1 - x 1 * y 0

def cross_ratio_height_conjectures_and_cross_ratio (a b c u : Fin 2 → F) : F := pair_determinant_height_conjectures_and_cross_ratio a u * pair_determinant_height_conjectures_and_cross_ratio b c / (pair_determinant_height_conjectures_and_cross_ratio a b * pair_determinant_height_conjectures_and_cross_ratio u c)

def pairwise_independent {k : ℕ} (x : Fin k → Fin 2 → F) : Prop := ∀ i j, i ≠ j → pair_determinant_height_conjectures_and_cross_ratio (x i) (x j) ≠ 0

def four_point_cross_ratio {k : ℕ} (x : Fin k → Fin 2 → F) (q : Fin 4 ↪ Fin k) : F :=
  cross_ratio_height_conjectures_and_cross_ratio (x (q 0)) (x (q 1)) (x (q 2)) (x (q 3))

def permuted_cross_product_inverse {k : ℕ} (x : Fin k → Fin 2 → F) (σ : Equiv.Perm (Fin k)) : F :=
  (∏ i, pair_determinant_height_conjectures_and_cross_ratio (x (σ i)) (x (σ (finRotate k i))))⁻¹

structure coprime_homogeneous_pair (F : Type) [Field F] (δ : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous δ
  coprime : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0

namespace coprime_homogeneous_pair

variable {δ : ℕ} (f : coprime_homogeneous_pair F δ)

def lift (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)

def degenerate_orbit_condition (x : Fin 2 → F) : Prop :=
  x ≠ 0 ∧ ∃ i j, i < j ∧ pair_determinant_height_conjectures_and_cross_ratio (f.lift^[i] x) (f.lift^[j] x) = 0

def degenerate_orbit_count_bound (B : ℕ) : Prop :=
  {P : Projectivization F (Fin 2 → F) | f.degenerate_orbit_condition P.rep}.encard ≤ B

def frobenius_data_unitary_approximation_setup (g : coprime_homogeneous_pair F δ) (M : GL (Fin 2) F) : Prop :=
  ∀ x, g.lift ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) = (M : Matrix (Fin 2) (Fin 2) F).mulVec (f.lift x)

def gaussian_space_structure : Prop := f.degenerate_orbit_condition ![0, 1] ∧ f.degenerate_orbit_condition ![1, 1] ∧ f.degenerate_orbit_condition ![1, 0]

variable [NumberField F]

def size : ℝ :=
  logHeight (fun p : Fin 2 × Fin (δ + 1) =>
    (f.form p.1).coeff (Finsupp.single 0 (p.2 : ℕ) + Finsupp.single 1 (δ - p.2))) + finrank ℚ F

def sub_equiv_mapped_inductive : Prop :=
  f.gaussian_space_structure ∧ (∀ g M, f.frobenius_data_unitary_approximation_setup g M → g.gaussian_space_structure → f.size ≤ g.size) ∧
    IntermediateField.adjoin ℚ {t : F | f.degenerate_orbit_condition ![t, 1]} = ⊤

end coprime_homogeneous_pair

def choice {δ k : ℕ} (f : coprime_homogeneous_pair F δ) (u : Fin k → Fin 2 → F) (s : Fin k → Bool) : Fin k → Fin 2 → F :=
  fun i => if s i then f.lift (u i) else u i

def weighted_homogeneous_height_conjectures_and_cross_ratio {k : ℕ} (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) : Prop :=
  G ≠ 0 ∧ ∀ i, G.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) e

variable [NumberField F] {k : ℕ}

def valuation_sum_height_conjectures_and_cross_ratio (x : Fin k → Fin 2 → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∃ q, v.valuation F (four_point_cross_ratio x q) ≠ 1),
    log (Ideal.absNorm v.asIdeal)

def injection_height_sum (x : Fin k → Fin 2 → F) : ℝ := ∑ q : Fin 4 ↪ Fin k, logHeight₁ (four_point_cross_ratio x q)

def uniform_bound_statement_height_conjectures_and_cross_ratio : Prop :=
  ∀ δ, 2 ≤ δ → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : coprime_homogeneous_pair F δ, f.degenerate_orbit_count_bound B

end bounded_height_framework.height_conjectures_and_cross_ratio
