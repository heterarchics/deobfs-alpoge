import Proofs.hahn_series_algebra_map

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def bounded_support_step (S : Set R) (y : R⸨X⸩) : Prop := ∀ n, y.coeff n ∈ S

def coeffs_in_set_up_to_degree (S : Set R) (k M : ℕ) (y : R⸨X⸩) : Prop := ∀ w : ℕ, w ≤ M → y.coeff ((w : ℤ) - k) ∈ S

def small (g : ℕ) : ℕ := ((4 * g + 2) ^ 4).factorial

def is_admissible_index_set (g : ℕ) (S : Finset ℕ) : Prop := S.card = g ∧ ∀ i ∈ S, 1 ≤ i ∧ i < 2 * g

def step_function_structure_matrix_step_filtration_foundations.unnamed_integral_covering_and_lifting (C : step_function_structure_matrix_step_filtration_foundations R g) (Φ : R⸨X⸩ → R⸨X⸩) (S : Finset ℕ) : R :=
  (Matrix.of fun a b : Fin g => (Φ (C.f (Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a))).coeff (-(Nat.nth (· ∉ S) b : ℤ))).det

def bivariate_vanishing_with_weighted_degree_bound (a b : ℕ) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R) : Prop := MvPolynomial.aeval ![y, z] F = 0 ∧
  ∀ m ∈ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support, m 0 * a + m 1 * b < a * b

def good_sequence_membership_in_subalgebra (g : ℕ) (A : Subalgebra R R⸨X⸩) (y : ℕ → R⸨X⸩) : Prop := y (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 ∧
  ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), y j ∈ A ∧ leading_term_at_k j (y j)

def unique_automorphism_for_unit_jacobian : Prop := ∀ (R : Type) [CommRing R] (μ : Rˣ) (u : R⸨X⸩), u.coeff 1 = μ → (∀ n < 1, u.coeff n = 0) →
  ∃! Φ, graded_automorphism μ Φ ∧ Φ (single 1 1) = u

def jacobian_automorphism_groupoid_properties : Prop := ∀ (R : Type) [CommRing R], graded_automorphism (1 : Rˣ) AlgEquiv.refl ∧ ∀ μ : Rˣ,
  (∃ Φ, graded_automorphism μ Φ ∧ ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) ∧ ∀ Φ, graded_automorphism μ Φ → graded_automorphism μ⁻¹ Φ.symm ∧
    (∀ ν Ψ, graded_automorphism ν Ψ → graded_automorphism (μ * ν) (Φ.trans Ψ)) ∧
    (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), ∃ Φ', graded_automorphism (Units.map (ρ : R →* R') μ) Φ' ∧
      ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) ∧
    ∀ I : Ideal R, bounded_support_step I (Φ (single 1 1) - single 1 1) → ∀ y, bounded_support_step I (Φ y - y) ∧
      bounded_support_step (I ^ 2 : Ideal R) (Φ y - y - (Φ (single 1 1) - single 1 1) * LaurentSeries.derivative R y)

def sqrt_expression_vanishing : Prop := ∀ (R : Type) [CommRing R] (a : ℕ) (y : R⸨X⸩), 0 < a → IsUnit (a : R) → leading_term_at_k a y →
  ∃! Φ, graded_automorphism 1 Φ ∧ Φ y = single (-(a : ℤ)) 1

def ring_span_characterization : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations R g), C.valid_basis_conditions →
  (∀ y : R⸨X⸩, y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l) ∧ (∀ j ≥ 2 * g, leading_term_at_k j (C.f j)) ∧
  (∀ C' : step_function_structure_matrix_step_filtration_foundations R g, C'.valid_basis_conditions → C'.cardinality_delta_norm_bounds = C.cardinality_delta_norm_bounds → C'.ring = C.ring → C' = C) ∧
  C.ring = Algebra.adjoin R (C.f '' Set.Iic (4 * g + 1)) ∧
  (∀ μ : Rˣ, ∃ C' Φ, C'.valid_basis_conditions ∧ C.scale_constraints μ C' ∧ C.structure_sigma_decomposition_and_lattice C' μ Φ ∧ (∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) ∧
    C'.wronskian_bracket = C.wronskian_bracket ∧ (C.sub_equiv_mapped_inductive → C'.sub_equiv_mapped_inductive) ∧ (C.global_zeta_properties → C'.global_zeta_properties)) ∧
  (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).valid_basis_conditions ∧ (C.map ρ).wronskian_bracket = ρ C.wronskian_bracket ∧
    (C.sub_equiv_mapped_inductive → (C.map ρ).sub_equiv_mapped_inductive) ∧ (∀ y ∈ C.ring, y.map ρ ∈ (C.map ρ).ring) ∧
    ∀ C' μ Φ Φ', C'.valid_basis_conditions → C.structure_sigma_decomposition_and_lattice C' μ Φ → graded_automorphism (Units.map (ρ : R →* R') μ) Φ' →
      (∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) → (C.map ρ).structure_sigma_decomposition_and_lattice (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ') ∧
  ∀ (R₀ : Type) [CommRing R₀] (ρ : R₀ →+* R), Function.Injective ρ → (∀ j w, C.c j w ∈ ρ.range) →
    ∃ C₀ : step_function_structure_matrix_step_filtration_foundations R₀ g, C₀.valid_basis_conditions ∧ C₀.map ρ = C ∧ (C.sub_equiv_mapped_inductive → C₀.sub_equiv_mapped_inductive) ∧ (C.global_zeta_properties → C₀.global_zeta_properties)

def equivalence_transform_data : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations R g) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (S : Finset ℕ),
  C.valid_basis_conditions → graded_automorphism μ Φ → is_admissible_index_set g S → (IsUnit (C.unnamed_integral_covering_and_lifting Φ S) ↔ ∃ C' : step_function_structure_matrix_step_filtration_foundations R g, C'.valid_basis_conditions ∧ C'.cardinality_delta_norm_bounds = S ∧ C.structure_sigma_decomposition_and_lattice C' μ Φ)

def order_valuation : Prop := ∀ (K : Type) [Field K] (g : ℕ) (A : Subalgebra K K⸨X⸩),
  ((∀ f ∈ A, f.order ≤ 0) → {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g →
    ∃ C : step_function_structure_matrix_step_filtration_foundations K g, C.valid_basis_conditions ∧ C.global_zeta_properties ∧ C.ring = A) ∧
  ∀ C : step_function_structure_matrix_step_filtration_foundations K g, C.valid_basis_conditions → C.ring = A → (∀ f ∈ A, f.order ≤ 0) ∧ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g ∧
    ∀ (a : ℕ) (y : A), leading_term_at_k a y.1 → 0 < a → Module.Finite (Algebra.adjoin K {y}) A ∧
      Module.finrank (Algebra.adjoin K {y}) A = a

def integral_degree_bound : Prop := ∀ (R : Type) [CommRing R] (a b : ℕ) (y z : R⸨X⸩), 0 < a → 0 < b → a.Coprime b → leading_term_at_k a y →
  leading_term_at_k b z → (∀ F F', bivariate_vanishing_with_weighted_degree_bound a b y z F → bivariate_vanishing_with_weighted_degree_bound a b y z F' → F = F') ∧
  (∀ F (S : Subring R), bivariate_vanishing_with_weighted_degree_bound a b y z F → coeffs_in_set_up_to_degree S a (a * b) y → coeffs_in_set_up_to_degree S b (a * b) z → ∀ m, F.coeff m ∈ S) ∧
  (∀ F G, bivariate_vanishing_with_weighted_degree_bound a b y z F → MvPolynomial.aeval ![y, z] G = 0 → F ∣ G) ∧
  ∀ (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations R g), IsDomain R → C.valid_basis_conditions → y ∈ C.ring → z ∈ C.ring → ∃ F, bivariate_vanishing_with_weighted_degree_bound a b y z F

def Pair : Prop := ∀ (R : Type) [CommRing R] (S : Subring R) (a b : ℕ) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R),
  0 < a → IsUnit (a : S) → leading_term_at_k a y → leading_term_at_k b z → bivariate_vanishing_with_weighted_degree_bound a b y z F → (∀ m, F.coeff m ∈ S) → bounded_support_step S y →
    bounded_support_step S z

def coefficient_growth_bound_integral_covering_and_lifting : Prop := ∀ (E : Type) [Field E] [CharZero E] (v : AbsoluteValue E ℝ) (a b : ℕ) (y z : E⸨X⸩)
  (F : MvPolynomial (Fin 2) E) (B : ℝ), 0 < a → 0 < b → a.Coprime b → leading_term_at_k a y → leading_term_at_k b z →
  bivariate_vanishing_with_weighted_degree_bound a b y z F → 0 < B → (∀ w : ℕ, v (y.coeff ((w : ℤ) - a)) ≤ B ^ w) →
  (∀ w ≤ a * b, v (z.coeff ((w : ℤ) - b)) ≤ B ^ w) → ∀ w : ℕ,
    (1 ≤ v a → v (z.coeff ((w : ℤ) - b)) ≤ (B * 2 ^ 2 ^ (a * b + 5)) ^ w) ∧
    (IsNonarchimedean v → v (z.coeff ((w : ℤ) - b)) * v a ^ (2 * w) ≤ B ^ w)

def subalgebra_integrality_propagation : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (S : Subring R) (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations R g), 0 < g →
  IsUnit (small g : S) → C.valid_basis_conditions →
  (∀ y, good_sequence_membership_in_subalgebra g C.ring y → (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), coeffs_in_set_up_to_degree S j ((4 * g + 2) ^ 2) (y j)) →
    (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), bounded_support_step S (y j)) ∧ ∀ h ∈ C.ring, (∀ n < -(2 * g : ℤ), h.coeff n = 0) →
      coeffs_in_set_up_to_degree S (2 * g) (2 * g * (2 * g + 1)) h → bounded_support_step S h) ∧
  (C.sub_equiv_mapped_inductive → (∀ p ∈ full_index_range g, C.c p.1 p.2 ∈ S) → ∀ j w, C.c j w ∈ S)

def coefficient_absolute_value_bound : Prop := ∀ (E : Type) [Field E] [CharZero E] (v : AbsoluteValue E ℝ) (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations E g), 0 < g →
  C.valid_basis_conditions → C.sub_equiv_mapped_inductive → (∀ p ∈ tail_index_range g, v (C.c p.1 p.2) ≤ 1) → ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ w : ℕ,
    ((∀ a : ℕ, 0 < a → 1 ≤ v a) → v (C.c j w) ≤ (2 ^ 2 ^ (4 * g + 4) ^ 2) ^ w) ∧
    (IsNonarchimedean v → v (C.c j w) * v (small g) ^ (2 * w) ≤ 1)

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting
