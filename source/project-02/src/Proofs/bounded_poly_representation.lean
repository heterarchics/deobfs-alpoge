import Proofs.system_encoding_descent

noncomputable section

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def ex (s : ℕ) : ℕ := (s + 2) ^ (s + 2)

def bounded_by_m (ν : RingSeminorm R) (s : ℕ) (y : R⸨X⸩) : Prop :=
  (∀ n < -(s : ℤ), y.coeff n = 0) ∧ ∀ w : ℕ, ν (y.coeff ((w : ℤ) - s)) ≤ 2 ^ (s * (w + 1))

def support_degree_constraint_integral_covering_and_lifting (a b : ℕ) (F : MvPolynomial (Fin 2) R) : Prop := ∀ m ∈ (F - X 1 ^ a + X 0 ^ b).support, m 0 * a + m 1 * b < a * b

def polynomial_coefficient_vanishing_integral_covering_and_lifting (a b : ℕ) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R) : Prop := support_degree_constraint_integral_covering_and_lifting a b F ∧
  ∀ i j : ℕ, (aeval ![y, z] F).coeff (-(i * a + j * b : ℕ) : ℤ) = 0

structure step_function_structure_matrix_step_filtration_foundations.chain_structure (C : step_function_structure_matrix_step_filtration_foundations R g) : Prop where
  base : C.f 0 = 1 ∧ (∀ j ∈ C.cardinality_delta_norm_bounds, C.f j = 0) ∧ C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1
  chain : ∀ j ∈ Set.Icc (2 * g) (4 * g), leading_term_at_k (j + 1) (C.f (j + 1)) ∧ ∃ F, bivariate_vanishing_with_weighted_degree_bound j (j + 1) (C.f j) (C.f (j + 1)) F
  low : ∀ h < 2 * g, leading_term_at_k (2 * g + 1) (C.f (2 * g + 1) + C.f h) ∧
    ∃ F, bivariate_vanishing_with_weighted_degree_bound (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1) + C.f h) F
  high : ∀ j > 4 * g + 1, C.f j = C.f (2 * g) * C.f (j - 2 * g) -
    ∑ l ∈ Finset.range j, (C.f (2 * g) * C.f (j - 2 * g)).coeff (-(l : ℤ)) • C.f l

def step_function_structure_matrix_step_filtration_foundations.epsilon_index (C : step_function_structure_matrix_step_filtration_foundations R g) (i j : ℕ) : R⸨X⸩ :=
  C.f i * C.f j - ∑ l ∈ Finset.range (8 * g + 3), (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l

def step_function_structure_matrix_step_filtration_foundations.chain_determinant_condition (C : step_function_structure_matrix_step_filtration_foundations R g) (t : R) (b : Fin (4 * g + 2) → ℕ) (b' : Fin (4 * g + 3) → ℕ) (d : R) : Prop :=
  ∃ (F₁ F₂ F₃ : MvPolynomial (Fin 2) R) (y : R⸨X⸩), polynomial_coefficient_vanishing_integral_covering_and_lifting (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁ ∧
    polynomial_coefficient_vanishing_integral_covering_and_lifting (4 * g + 2) (4 * g + 3) (C.snd_via_image fun h => b h) (C.snd_via_image fun h => b' h) F₂ ∧
    y = t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁) ∧ polynomial_coefficient_vanishing_integral_covering_and_lifting (4 * g ^ 2 - 1) (13 * (4 * g ^ 2 - 1) + 1) y
      (aeval ![C.snd_via_image fun h => b h, C.snd_via_image fun h => b' h] (pderiv 1 F₂) + y * C.f (12 * (4 * g ^ 2 - 1) + 1)) F₃ ∧
    d = F₃.coeff 0

def main_representation_property : Prop := (∀ (R σ : Type) [CommRing R] (γ : σ → R), Function.Surjective (aeval γ : MvPolynomial σ ℤ → R) →
    ∃ ν : RingSeminorm R, ν 1 ≤ 1 ∧ (∀ i, ν (γ i) ≤ 2) ∧
      ∀ (a : R) (s : ℕ), ν a ≤ 2 ^ s → ∃ P, bounded_height_number_field_structure (s + 1) P ∧ aeval γ P = a) ∧
  ∀ (σ : Type) (N s : ℕ) (P : MvPolynomial (Option σ) ℤ), bounded_height_number_field_structure s P → ∃ P₀ : MvPolynomial σ ℤ, bounded_height_number_field_structure (s * (N + 1)) P₀ ∧
    ∀ (R : Type) [CommRing R] (x : σ → R) (t : R), N * t = 1 → aeval x P₀ = N ^ s * aeval (fun o => o.elim t x) P

def seminorm_closure_properties : Prop := ∀ (R : Type) [CommRing R] (ν : RingSeminorm R), ν 1 ≤ 1 →
  (∀ (s : ℕ) (n : ℤ) (a : R), -(s : ℤ) ≤ n → ν a ≤ 2 ^ s → bounded_by_m ν s (single n a)) ∧
  (∀ s y, bounded_by_m ν s y → (∀ s' ≥ s, bounded_by_m ν s' y) ∧ bounded_by_m ν s (-y) ∧ bounded_by_m ν (2 * s + 1) (LaurentSeries.derivative R y) ∧
    (∀ a : R, ν a ≤ 2 ^ s → bounded_by_m ν (2 * s) (a • y)) ∧ (∀ z, bounded_by_m ν s z → bounded_by_m ν (2 * s + 1) (y * z)) ∧
    ∀ n ≤ (s : ℤ), ν (y.coeff n) ≤ 2 ^ ex s) ∧
  (∀ (ι : Type) (A : Finset ι) (y : ι → R⸨X⸩) (s : ℕ), A.card ≤ 2 ^ s → (∀ i ∈ A, bounded_by_m ν s (y i)) →
    bounded_by_m ν (2 * s) (∑ i ∈ A, y i)) ∧
  (∀ (s : ℕ) y z (F : MvPolynomial (Fin 2) R), bounded_by_m ν s y → bounded_by_m ν s z → F.totalDegree ≤ s → (∀ m, ν (F.coeff m) ≤ 2 ^ s) →
    bounded_by_m ν (ex (ex s)) (aeval ![y, z] F)) ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (s : ℕ), Fintype.card ι ≤ s → (∀ i j, ν (M i j) ≤ 2 ^ s) →
    ν M.det ≤ 2 ^ ex s ∧ ∀ i j, ν (M.adjugate i j) ≤ 2 ^ ex s

def coprime_interpolation_property : Prop := ∀ (R : Type) [CommRing R] (a b : ℕ) (y z : R⸨X⸩), 0 < a → 0 < b → a.Coprime b → leading_term_at_k a y →
  leading_term_at_k b z → (∃! F, polynomial_coefficient_vanishing_integral_covering_and_lifting a b y z F) ∧ ∀ F, polynomial_coefficient_vanishing_integral_covering_and_lifting a b y z F →
    (∀ (R' : Type) [CommRing R'] (ρ : R →+* R') (y' z' : R'⸨X⸩), leading_term_at_k a y' → leading_term_at_k b z' → (∀ w ≤ a * b,
      y'.coeff ((w : ℤ) - a) = ρ (y.coeff ((w : ℤ) - a)) ∧ z'.coeff ((w : ℤ) - b) = ρ (z.coeff ((w : ℤ) - b))) →
        polynomial_coefficient_vanishing_integral_covering_and_lifting a b y' z' (map ρ F)) ∧
    (∀ t : R, a * t = 1 → leading_term_at_k ((a - 1) * b) (t • aeval ![y, z] (pderiv 1 F))) ∧
    ∀ (ν : RingSeminorm R) (s : ℕ), ν 1 ≤ 1 → bounded_by_m ν s y → bounded_by_m ν s z → a * b ≤ s → ∀ m, ν (F.coeff m) ≤ 2 ^ ex^[3] s

def inverse_element_property_integral_covering_and_lifting : Prop := ∀ (R : Type) [CommRing R] (a b : ℕ) (t : R) (y : R⸨X⸩) (F : MvPolynomial (Fin 2) R), 0 < a →
  0 < b → a * t = 1 → leading_term_at_k a y → support_degree_constraint_integral_covering_and_lifting a b F → (∃! z, leading_term_at_k b z ∧ bivariate_vanishing_with_weighted_degree_bound a b y z F) ∧
    ∀ z (ν : RingSeminorm R) (s : ℕ), leading_term_at_k b z → bivariate_vanishing_with_weighted_degree_bound a b y z F → ν 1 ≤ 1 → ν t ≤ 2 ^ s → bounded_by_m ν s y → a * b ≤ s →
      (∀ m, ν (F.coeff m) ≤ 2 ^ s) → bounded_by_m ν (ex^[3] s) z

def exponential_lower_bounds : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (S : Finset ℕ) (t : R) (x : ℕ × ℤ → R), 0 < g → schwarz_condition g S →
  small g * t = 1 → ∃ C : step_function_structure_matrix_step_filtration_foundations R g, C.cardinality_delta_norm_bounds = S ∧ (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).chain_structure ∧
      ∀ C' : step_function_structure_matrix_step_filtration_foundations R' g, IsDomain R' → C'.good_hypotheses → C'.sub_equiv_mapped_inductive → C'.cardinality_delta_norm_bounds = S → (∀ p ∈ full_index_range g, C'.c p.1 p.2 = ρ (x p)) →
        C.map ρ = C') ∧
    ∀ ν : RingSeminorm R, ν 1 ≤ 1 → ν t ≤ 2 → (∀ p, ν (x p) ≤ 2) → ∀ j, bounded_by_m ν (ex^[20 * (g + j + 1)] g) (C.f j)

def zero_factorization_log_deriv : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] (m : ι → L⸨X⸩) (w : ι → ℕ) (h : L⸨X⸩) (e : ℕ)
  (A : Matrix ι ι L⸨X⸩), (∃ i, m i ≠ 0) → (∀ i, h * m i = ∑ j, A i j * m j) →
  (∀ i j n, (A i j).coeff n ≠ 0 → (w j : ℤ) - w i - e ≤ n ∧ n ≤ 0) → h.order ≤ Fintype.card ι * e

def hydra_growth_complexity_bounds : Prop := ∀ (L : Type) [Field L] (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations L g), 0 < g → C.chain_structure →
  ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, (C.epsilon_index i j).order ≤ ex (ex (4 * g))

def bounded_coefficient_extraction : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations R g), 0 < g → schwarz_condition g C.cardinality_delta_norm_bounds → C.chain_structure →
  (∀ j ≤ 4 * g + 1, ∀ i ≤ 4 * g + 1, j ∉ C.cardinality_delta_norm_bounds → i ∉ C.cardinality_delta_norm_bounds → (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0) →
  (∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, C.epsilon_index i j = 0) → C.good_hypotheses

def universal_object_existence_with_universality : Prop := ∀ (g N : ℕ) (S : Finset ℕ) (co : Fin N → ℕ × ℤ), 0 < g → schwarz_condition g S →
  Set.range co = full_index_range g → ∃ (R : Type) (_ : CommRing R) (t : R) (C : step_function_structure_matrix_step_filtration_foundations R g), small g * t = 1 ∧ C.good_hypotheses ∧ C.cardinality_delta_norm_bounds = S ∧
    Function.Surjective (aeval (fun o : Option (Fin N) => o.elim t (C.pad_with_one co)) : MvPolynomial _ ℤ → R) ∧
    (∀ (L : Type) [Field L] (D : step_function_structure_matrix_step_filtration_foundations L g), (small g : L) ≠ 0 → D.good_hypotheses → D.sub_equiv_mapped_inductive → D.cardinality_delta_norm_bounds = S → ∃ ρ, C.map ρ = D) ∧
    ∀ (R' : Type) [CommRing R'] (ρ : R →+* R') (ν : RingSeminorm R'), ν 1 ≤ 1 → ν (ρ t) ≤ 2 →
      (∀ p, ν (ρ (C.pad_with_one co p)) ≤ 2) → ∀ j, bounded_by_m ν (ex^[20 * (g + j + 1)] g) ((C.map ρ).f j)

def automorphism_norm_transfer : Prop := ∀ (R : Type) [CommRing R] (ν : RingSeminorm R) (a s : ℕ) (t : R) (y z : R⸨X⸩)
  (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), 0 < a → a ≤ s → a * t = 1 → ν 1 ≤ 1 → ν t ≤ 2 ^ s → graded_automorphism 1 Φ → Φ y = single (-(a : ℤ)) 1 →
    bounded_by_m ν s y → bounded_by_m ν s z → bounded_by_m ν (ex^[6] s) (Φ z)

def curve_isomorphism_norm_bound : Prop := ∀ (R : Type) [CommRing R] (ν : RingSeminorm R) (g s : ℕ) (t : R) (C C' : step_function_structure_matrix_step_filtration_foundations R g)
  (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), ν 1 ≤ 1 → 4 * g + 2 ≤ s → C.good_hypotheses → C'.good_hypotheses → C.matroid_isomorphism C' 1 Φ → C.unnamed_integral_covering_and_lifting Φ C'.cardinality_delta_norm_bounds * t = 1 →
  ν t ≤ 2 ^ s → (∀ j ≤ 4 * g + 1, bounded_by_m ν s (Φ (C.f j))) →
    (∀ j ≤ 4 * g + 1, bounded_by_m ν (ex^[9 * (g + 1)] s) (C'.f j)) ∧ ν C'.derivative_product ≤ 2 ^ ex^[9 * (g + 2)] s

def integral_closure_bounded_characterization : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations L g) (t : L), 0 < g →
  (small g : L) ≠ 0 → (2 * g : ℕ) * t = 1 → C.good_hypotheses → (IsIntegrallyClosed C.ring ↔ ∃ b b' d,
    (∀ h, b h ≤ (4 * g + 2) ^ 4) ∧ (∀ h, b' h ≤ (4 * g + 2) ^ 4) ∧ C.chain_determinant_condition t b b' d ∧ d ≠ 0)

def tower_exponential_bound_integral_covering_and_lifting (g : ℕ) : ℕ := ex^[ex^[9] g] g

def inductive_predicate_scheme_integral_covering_and_lifting (P : ∀ (g : ℕ) {N : ℕ}, Finset ℕ → (Fin N → ℕ × ℤ) → Prop) : Prop :=
  ∀ (g N : ℕ) (S : Finset ℕ) (co : Fin N → ℕ × ℤ), 0 < g → schwarz_condition g S → Function.Injective co →
    Set.range co = full_index_range g → P g S co

def curve_defining_equations_existence : Prop := inductive_predicate_scheme_integral_covering_and_lifting fun g {N} S co => ∃ E : Fin (tower_exponential_bound_integral_covering_and_lifting g) → MvPolynomial (Fin N) ℤ,
  (∀ i, bounded_height_number_field_structure (tower_exponential_bound_integral_covering_and_lifting g) (E i)) ∧ ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L),
    (∀ i, aeval x (E i) = 0) ↔ ∃ C : step_function_structure_matrix_step_filtration_foundations L g, C.period_matrix_structure S ∧ C.pad_with_one co = x

def curve_defining_polynomials_nonvanishing : Prop := inductive_predicate_scheme_integral_covering_and_lifting fun g {N} S co => ∃ δ : Fin (tower_exponential_bound_integral_covering_and_lifting g) → MvPolynomial (Fin N) ℤ,
  (∀ l, bounded_height_number_field_structure (tower_exponential_bound_integral_covering_and_lifting g) (δ l)) ∧ ∀ (R : Type) [CommRing R] (D : step_function_structure_matrix_step_filtration_foundations R g), IsUnit (small g : R) → D.good_hypotheses → D.sub_equiv_mapped_inductive →
    D.cardinality_delta_norm_bounds = S → D.discriminant_divisibility_discriminant_fiber_algebra fun l => aeval (D.pad_with_one co) (δ l)

def curve_extension_with_unique_solutions : Prop := inductive_predicate_scheme_integral_covering_and_lifting fun g {N} S₀ co => ∀ S, schwarz_condition g S →
  ∃ P : Fin (tower_exponential_bound_integral_covering_and_lifting g) → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ, (∀ i, bounded_height_number_field_structure (tower_exponential_bound_integral_covering_and_lifting g) (P i)) ∧
    ∀ (L R : Type) [Field L] [CharZero L] [CommRing R] (ρ : L →+* R) (C : step_function_structure_matrix_step_filtration_foundations L g), C.period_matrix_structure S₀ →
      ∀ (z : Fin N → R) (b : Fin (2 * g) → R),
        ((∃ D, (C.map ρ).valid_transition S b D ∧ D.pad_with_one co = z) ↔
          ∃ u : Fin 3 → R, ∀ i, aeval (Sum.elim (ρ ∘ C.pad_with_one co) (Sum.elim z (Fin.append b u))) (P i) = 0) ∧
        {u : Fin 3 → R | ∀ i, aeval (Sum.elim (ρ ∘ C.pad_with_one co) (Sum.elim z (Fin.append b u))) (P i) = 0}.Subsingleton

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting
