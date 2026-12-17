module
public import Proofs.kahler_differential_norm

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry NumberField Module MvPolynomial V_structure

def primitive_element_exists_kahler_differential_scheme_theory_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k],
    ∃ θ : 𝓞 k, θ ≠ 0 ∧ IntermediateField.adjoin ℚ {(θ : k)} = ⊤

def primitive_element_generates_module : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : V_structure k) (θ : 𝓞 k), θ ≠ 0 →
    IntermediateField.adjoin ℚ {(θ : k)} = ⊤ →
    IntermediateField.adjoin ℚ (Set.range (V.evaluate_point θ)) = ⊤

def kaehler_dim_equals_module_dim_kahler_differential_scheme_theory_2 : Prop :=
  ∀ (k : Type) [Field k] (V : V_structure k), Module.rank V.K Ω[V.K⁄k] = V.dim

def derivations_basis_exists : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K] (n : ℕ),
    Module.rank K Ω[K⁄k] = n → Nonempty (Basis (Fin n) K (Derivation ℚ K K))

def derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2 : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K] (n : ℕ),
    Module.rank K Ω[K⁄k] = n → ∀ shift_deriv : Basis (Fin n) K (Derivation ℚ K K),
    ∃ E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K, kahler_differential_determinant_condition shift_deriv E ∧ Function.Injective E

def coord_ratio_adjoin_condition : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : V_structure k) (θ : 𝓞 k), θ ≠ 0 →
    IntermediateField.adjoin ℚ {(θ : k)} = ⊤ → ∀ j : Fin (2 * V.M + 1 + 1),
    ((Algebra.adjoin ℚ (Set.range fun i => V.evaluate_point θ i / V.evaluate_point θ j) : Subalgebra ℚ V.K) :
        Set V.K) =
      Algebra.adjoin k (Set.range fun i => V.coord i / V.coord ⟨j / 2, by have := j.isLt; omega⟩)

def local_ring_membership_condition_kahler_differential_scheme_theory : Prop :=
  ∀ (k : Type) [Field k] (V : V_structure k) (b : Fin (V.M + 1))
    (q : PrimeSpectrum (Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b))),
    ∃ x ∈ (V.local_deriv_bound b).1, ∀ y : V.K,
      (∃ s : Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b), s ∉ q.asIdeal ∧
        (s : V.K) * y ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b)) ↔
      formally_rational_at_point x y

def ideal_sheaf_local_char_condition : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : V_structure k)
    (D : V.X.IdealSheafData) (d : V.pair_data_linear_recurrence_and_polynomial_bounds D) (j : Fin (2 * V.M + 1 + 1))
    (q : PrimeSpectrum (d.to_pair.local_deriv_bound j)),
    ∃ x ∈ (V.local_deriv_bound ⟨j / 2, by have := j.isLt; omega⟩).1, ∀ y : V.K,
      d.to_pair.algebraic_dependence_pair j q y ↔ formally_rational_at_point x y

def coord_to_sheaf_implication : Prop := coord_ratio_adjoin_condition → local_ring_membership_condition_kahler_differential_scheme_theory → ideal_sheaf_local_char_condition

def closed_point_density : Prop :=
  ∀ (k : Type) [Field k] (V : V_structure k) (x : V.X) (U : V.X.Opens), x ∈ U →
    ∃ x' ∈ U, x ⤳ x' ∧ IsClosed ({x'} : Set V.X)

def stalk_kahler_basis : Prop :=
  ∀ (k : Type) [Field k] (V : V_structure k) (x : V.X),
    ∃ b : Fin V.dim → V.X.presheaf.stalk x,
      (∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
        KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
          ∑ i, algebraMap _ V.K (c i) • KaehlerDifferential.D k V.K (algebraMap _ V.K (b i))) ∧
      LinearIndependent V.K fun i => KaehlerDifferential.D k V.K (algebraMap _ V.K (b i))

def closed_point_kahler_spanning : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : V_structure k) (x : V.X),
    IsClosed ({x} : Set V.X) → ∀ (c : ℕ) (y : Fin c → V.X.presheaf.stalk x),
    is_standard_local_ring (V.X.presheaf.stalk x) c y →
    ∃ h : c = V.dim, ∀ a : V.X.presheaf.stalk x, ∃ e : Fin V.dim → V.X.presheaf.stalk x,
      KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
        ∑ i, algebraMap _ V.K (e i) •
          KaehlerDifferential.D k V.K (algebraMap _ V.K (y (Fin.cast h.symm i)))

def exterior_power_kahler_relation : Prop :=
  ∀ (k K O : Type) [Field k] [Field K] [Algebra k K] [CommRing O] [Algebra O K] (n : ℕ)
    (y : Fin n → O), (∀ a : O, ∃ c : Fin n → O,
      KaehlerDifferential.D k K (algebraMap O K a) =
        ∑ i, algebraMap O K (c i) • KaehlerDifferential.D k K (algebraMap O K (y i))) →
    ∀ (T : ℕ) (c : Fin T → O) (a : Fin T → Fin n → O), ∃ s : O,
      ∑ τ, algebraMap O K (c τ) • exteriorPower.ιMulti K n
          (fun i => KaehlerDifferential.D k K (algebraMap O K (a τ i))) =
        algebraMap O K s • exteriorPower.ιMulti K n
          (fun i => KaehlerDifferential.D k K (algebraMap O K (y i)))

def closed_point_exterior_generator : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : V_structure k) (x : V.X),
    IsClosed ({x} : Set V.X) → ∀ (c : ℕ) (y : Fin c → V.X.presheaf.stalk x),
    is_standard_local_ring (V.X.presheaf.stalk x) c y →
    ∃ h : c = V.dim, ∀ ω, V.has_exterior_form x ω → ∃ s : V.X.presheaf.stalk x,
      ω = algebraMap _ V.K s • exteriorPower.ιMulti V.K V.dim
        (fun i => KaehlerDifferential.D k V.K (algebraMap _ V.K (y (Fin.cast h.symm i))))

def stalk_sheaf_implication_chain : Prop :=
  stalk_kahler_basis → closed_point_kahler_spanning → exterior_power_kahler_relation → closed_point_exterior_generator

def differential_form_local_expansion : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : V_structure k)
    (D : V.X.IdealSheafData), is_regular_embedding D → ∀ (a : ℕ) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]),
    V.ideal_sheaf_vanishing_condition D a ω → ∀ (x : V.X) (b : Fin (V.M + 1)),
    IsClosed ({x} : Set V.X) → x ∈ (V.local_deriv_bound b).1 →
    ∃ (T : ℕ) (c : Fin T → V.K) (u : Fin T → Fin V.dim → V.K),
      (∀ τ, formally_rational_at_point x (c τ)) ∧ (∀ τ i, V.unit_like_element D x (u τ i)) ∧
      (V.coord 0 / V.coord b) ^ a • ω = ∑ τ, c τ • exteriorPower.ιMulti V.K V.dim
        (fun i => (u τ i)⁻¹ • KaehlerDifferential.D k V.K (u τ i))

def differential_form_expansion_implication : Prop := closed_point_exterior_generator → differential_form_local_expansion

def evaluation_bound_from_divisor : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : V_structure k)
    (D : V.X.IdealSheafData), is_regular_embedding D → ∀ (d : V.pair_data_linear_recurrence_and_polynomial_bounds D)
    (E : ⋀[V.K]^V.dim Ω[V.K⁄k] →ₗ[V.K] V.K), kahler_differential_determinant_condition d.shift_deriv E →
    ∀ (a : ℕ) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]), V.ideal_sheaf_vanishing_condition D a ω →
    d.to_pair.decomposition_property 1 a (E ω)

def expansion_chain_implication : Prop :=
  ideal_sheaf_local_char_condition → closed_point_density → differential_form_local_expansion → evaluation_bound_from_divisor

def homogeneous_polynomial_local_unit_factorization : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : V_structure k)
    (D : V.X.IdealSheafData) (x : V.X), x ∉ D.support →
    ∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧ V.wit_jacobian_span_condition D G ∧
      ∀ b, x ∈ (V.local_deriv_bound b).1 → ∃ c : V.X.presheaf.stalk x, IsUnit c ∧
        algebraMap _ V.K c = aeval (fun i => V.coord i / V.coord b) (G.map (algebraMap (𝓞 k) k))

def polynomial_clearing_denominators : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : V_structure k)
    (D : V.X.IdealSheafData) (θ : 𝓞 k), θ ≠ 0 → IntermediateField.adjoin ℚ {(θ : k)} = ⊤ →
    ∃ (N L : ℕ), 0 < N ∧ ∀ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ),
      G.IsHomogeneous e → V.wit_jacobian_span_condition D G → ∀ b : Fin (V.M + 1),
      ∃ g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ, g.IsHomogeneous (e + L) ∧
        V.polynomial_local_integrality θ D g ∧ ∀ (F : Type) [Field F] [Algebra k F] (y : Fin (V.M + 1) → F),
          aeval (interleave_theta_powers V.M θ y) g = N * y b ^ L * aeval y (G.map (algebraMap (𝓞 k) k))

def finite_generation_theta_polynomials : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : V_structure k)
    (D : V.X.IdealSheafData) (θ : 𝓞 k),
    ∃ (r : ℕ) (g : Fin r → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) (deg : Fin r → ℕ),
      (∀ j, (g j).IsHomogeneous (deg j)) ∧ (∀ j, V.polynomial_local_integrality θ D (g j)) ∧
      ∀ G e, G.IsHomogeneous e → V.polynomial_local_integrality θ D G → G ∈ Ideal.span (Set.range g)

def nonempty_divisor_class : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : V_structure k)
    (D : V.X.IdealSheafData), is_regular_embedding D → Nonempty (V.pair_data_linear_recurrence_and_polynomial_bounds D)

def main_hypothesis_chain_kahler_differential_scheme_theory : Prop :=
  primitive_element_exists_kahler_differential_scheme_theory_2 → primitive_element_generates_module → kaehler_dim_equals_module_dim_kahler_differential_scheme_theory_2 → derivations_basis_exists →
    homogeneous_polynomial_local_unit_factorization → polynomial_clearing_denominators → finite_generation_theta_polynomials → nonempty_divisor_class

def height_bound_from_divisor : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : V_structure k)
    (D : V.X.IdealSheafData) (d : V.pair_data_linear_recurrence_and_polynomial_bounds D), ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (y : Fin (V.M + 1) → F),
      (∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧
        V.wit_jacobian_span_condition D G ∧ aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0) →
      (finrank ℚ k : ℝ) * d.to_pair.height_from_valuations (interleave_theta_powers V.M d.θ y) ≤
        V.normalized_height_sum D y + C

def denominator_clearing_height_bound_kahler_differential_scheme_theory : Prop := polynomial_clearing_denominators → height_bound_from_divisor

def nonvanishing_polynomial_existence_kahler_differential_scheme_theory : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : V_structure k)
    (D : V.X.IdealSheafData) (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F)
    (y : Fin (V.M + 1) → F), P.pt ∉ D.support → projective_coordinate_condition P V.coord y →
    ∃ (G : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), G.IsHomogeneous e ∧ V.wit_jacobian_span_condition D G ∧
      aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0

def local_factorization_nonvanishing : Prop := homogeneous_polynomial_local_unit_factorization → nonvanishing_polynomial_existence_kahler_differential_scheme_theory

def existence_1d_variety_with_form : Prop :=
  ∃ V : V_structure ℚ, V.dim = 1 ∧ Nonempty (V.pointed_stalk_hom ℚ) ∧
    ∃ ω, ω ≠ 0 ∧ V.ideal_sheaf_vanishing_condition ⊤ 2 ω

def log_height_bound_theta : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (θ : 𝓞 k), θ ≠ 0 → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (M : ℕ) (y : Fin (M + 1) → F), y ≠ 0 →
      Height.logHeight (interleave_theta_powers M θ y) ≤ Height.logHeight y + C * finrank k F

def finitely_generated_subalgebra_avoidance : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : V_structure k) (A : Subalgebra ℚ V.K),
    A.FG → ∃ Z : TopologicalSpace.Closeds V.X, Z ≠ ⊤ ∧ ∀ x : V.X, x ∉ Z → ∀ a ∈ A, formally_rational_at_point x a

def existence_of_algebra_homomorphism_kahler_differential_scheme_theory : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : V_structure k) (A : Subalgebra ℚ V.K)
    (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F),
    (∀ a ∈ A, formally_rational_at_point P.pt a) → ∃ φ : A →ₐ[ℚ] F, ∀ (a : A) (c : V.X.presheaf.stalk P.pt),
      algebraMap _ V.K c = (a : V.K) → φ a = P.iso ((V.X.residue P.pt).hom c)

def height_bound_with_error_kahler_differential_scheme_theory : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : V_structure k)
    (D : V.X.IdealSheafData), is_regular_embedding D → ∀ (d : V.pair_data_linear_recurrence_and_polynomial_bounds D) (a N : ℕ)
    (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]), (∀ i, V.ideal_sheaf_vanishing_condition D a (ω i)) →
    ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ (Z : TopologicalSpace.Closeds V.X) (C : ℝ), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r →
    ∀ P : V.pointed_stalk_hom F, P.pt ∉ Z →
    ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), projective_coordinate_condition P V.coord y → projective_coordinate_condition P ω z →
      Height.logHeight z / finrank k F ≤
        (finrank ℚ k : ℝ) * d.to_pair.height_from_valuations (interleave_theta_powers V.M d.θ y) +
        Real.log |(discr F : ℝ)| / finrank k F +
        (a + ε) * (Height.logHeight (interleave_theta_powers V.M d.θ y) / finrank k F) + C

def main_theorem_implication_kahler_differential_scheme_theory : Prop :=
  kaehler_dim_equals_module_dim_kahler_differential_scheme_theory_2 → derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2 → evaluation_bound_from_divisor → finitely_generated_subalgebra_avoidance →
    existence_of_algebra_homomorphism_kahler_differential_scheme_theory → diophantine_approximation_height_bounds.affine_slope_growth_bound_diophantine_approximation_height_bounds → height_bound_with_error_kahler_differential_scheme_theory

end bounded_height_framework.V.extended_scheme_height_properties
