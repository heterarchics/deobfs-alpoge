module
public import Proofs.height_bound_conjecture_8
public import Proofs.kahler_derivations_basis
public import Proofs.height_bound_auxiliary

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties
def bound_function_one : ℕ → ℕ := algebraic_independence_bounding.iterated_99_composition height_bound_counting_lift.bound_function_2
def bound_function_two : ℕ → ℕ := algebraic_independence_bounding.iterated_99_composition height_bound_counting_lift.bound_function_1
end bounded_height_framework.V.extended_scheme_height_properties

noncomputable section
namespace bounded_height_framework.V.extended_scheme_height_properties
open AlgebraicGeometry NumberField Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding V_structure

section Defs
variable {k : Type} [Field k] [NumberField k] {V : V_structure k} {D : V.X.IdealSheafData}

def kaehler_span_condition (D : V.X.IdealSheafData) {t : ℕ} (u : Fin t → V.K) : Prop :=
  ∀ x : V.X, ∃ (y : Fin V.dim → V.X.presheaf.stalk x) (J : Finset (Fin V.dim)) (U : V.X.affineOpens) (hx : x ∈ U.1)
    (h : Γ(V.X, U.1)), (∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
      KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
        ∑ i, algebraMap _ V.K (c i) • KaehlerDifferential.D k V.K (algebraMap _ V.K (y i))) ∧
      D.ideal U = Ideal.span {h} ∧ Associated (V.X.presheaf.germ U.1 x hx h) (∏ i ∈ J, y i) ∧
      ∀ i ∈ J, algebraMap _ V.K (y i) ∈ Set.range u

def double_index_embedding {M : ℕ} (i : Fin (M + 1)) : Fin (2 * M + 1 + 1) := ⟨2 * i, by omega⟩

def differential_form_condition_kahler_differential_scheme_theory_3 (g : ℕ) (d : V.pair_data_linear_recurrence_and_polynomial_bounds D) (T : Fin V.dim → Fin (V.M + 1)) {N : ℕ}
    (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  pair_good_condition g d.to_pair (fun l => double_index_embedding (T l)) ∧ N ≤ g ∧
    (∃ t ≤ g, ∃ u : Fin t → V.K, (∀ l, bounded_rational_expression g (V.evaluate_point d.θ) (u l)) ∧ kaehler_span_condition D u) ∧
    ∀ i, ∃ f : V.K, bounded_rational_expression g (V.evaluate_point d.θ) f ∧ ω i = f • exteriorPower.ιMulti V.K V.dim
      fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)
end Defs

def height_bound_scheme_kahler_differential_scheme_theory (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : V_structure k) (D : V.X.IdealSheafData)
    (d : V.pair_data_linear_recurrence_and_polynomial_bounds D) (T : Fin V.dim → Fin (V.M + 1)) (a N : ℕ) (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    (∀ i, V.ideal_sheaf_vanishing_condition D a (ω i)) → a ≤ g → differential_form_condition_kahler_differential_scheme_theory_3 g d T ω →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), P.pt ∉ D.support →
      ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), projective_coordinate_condition P V.coord y → projective_coordinate_condition P ω z → y 0 ≠ 0 →
        (bounded_algebraic_dependence (e g (finrank k F)) fun l => y (T l) / y 0) ∨
          Height.logHeight z / finrank k F ≤ V.normalized_height_sum D y +
            (a + 1 / (g + 1) : ℝ) * (Height.logHeight y / finrank k F) +
            err g (finrank k F) (Real.log |(discr F : ℝ)|) (Real.log |(discr k : ℝ)|)

variable (G : ℕ → ℕ)

def height_bound_variant_one_kahler_differential_scheme_theory : Prop := height_bound_scheme_kahler_differential_scheme_theory (shifted_bound_function_algebraic_independence_bounding G) fun g r L L₀ => L / r - L₀ + G (g + r)
def height_bound_variant_two_kahler_differential_scheme_theory : Prop := height_bound_scheme_kahler_differential_scheme_theory (fun g _ => G g) fun g r L _ => G (g + r) * (1 + L)

def integral_element_bound_kahler_differential_scheme_theory : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : 𝓞 k), θ ≠ 0 →
  IntermediateField.adjoin ℚ {(θ : k)} = ⊤ → (bounded_algebraic_dependence g fun _ : Unit => (θ : k)) →
    finrank ℚ k ≤ g ∧ |discr k| ≤ G g ∧ Height.logHeight₁ (θ : k) ≤ G g ∧
      ∃ R : ℕ, 0 < R ∧ R ≤ G g ∧ θ ∣ R ∧ ∀ c : 𝓞 k, R * c ∈ Algebra.adjoin ℤ {θ}
def height_inequality_with_homogeneous : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : V_structure k)
  (D : V.X.IdealSheafData) (d : V.pair_data_linear_recurrence_and_polynomial_bounds D), (bounded_algebraic_dependence g fun _ : Unit => (d.θ : k)) →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (y : Fin (V.M + 1) → F),
      (∃ (H : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), H.IsHomogeneous e ∧
        V.wit_jacobian_span_condition D H ∧ aeval y (H.map (algebraMap (𝓞 k) k)) ≠ 0) → y ≠ 0 →
      (finrank ℚ k : ℝ) * d.to_pair.height_from_valuations (interleave_theta_powers V.M d.θ y) ≤ V.normalized_height_sum D y + G g ∧
        Height.logHeight (interleave_theta_powers V.M d.θ y) ≤ Height.logHeight y + G g * finrank k F
def main_effective_bound : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : V_structure k)
  (D : V.X.IdealSheafData) (d : V.pair_data_linear_recurrence_and_polynomial_bounds D) (T : Fin V.dim → Fin (V.M + 1)) (a N : ℕ)
  (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]) (E : ⋀[V.K]^V.dim Ω[V.K⁄k] →ₗ[V.K] V.K), kahler_differential_determinant_condition d.shift_deriv E →
    (∀ i, V.ideal_sheaf_vanishing_condition D a (ω i)) → differential_form_condition_kahler_differential_scheme_theory_3 g d T ω →
      height_bound_counting_lift.gaussian_space_structure (g + 2 * (g + 1) ^ 2) d.to_pair 1 a fun i => E (ω i)
def existence_of_covering_data_kahler_differential_scheme_theory : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : V_structure k)
  (D : V.X.IdealSheafData), is_regular_embedding D → ∀ (N : ℕ) (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    ∃ (g : ℕ) (d : V.pair_data_linear_recurrence_and_polynomial_bounds D) (T : Fin V.dim → Fin (V.M + 1)), differential_form_condition_kahler_differential_scheme_theory_3 g d T ω

def lift_preserves_property_kahler_differential_scheme_theory : Prop := ∀ G G', Lift G G' → integral_element_bound_kahler_differential_scheme_theory G'
def lift_preserves_property_two_kahler_differential_scheme_theory : Prop := ∀ G G', Lift G G' → integral_element_bound_kahler_differential_scheme_theory G → height_inequality_with_homogeneous G'
def main_bound_from_hypotheses_kahler_differential_scheme_theory : Prop := ideal_sheaf_local_char_condition → exterior_power_kahler_relation → main_effective_bound
def lift_implication_chain : Prop := derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2 → existence_of_algebra_homomorphism_kahler_differential_scheme_theory → nonvanishing_polynomial_existence_kahler_differential_scheme_theory → main_effective_bound →
  ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → integral_element_bound_kahler_differential_scheme_theory G → height_inequality_with_homogeneous G →
    (height_bound_counting_lift.height_bound_mL_over_d_variant G → height_bound_variant_one_kahler_differential_scheme_theory G') ∧ (height_bound_counting_lift.height_bound_G_variant G → height_bound_variant_two_kahler_differential_scheme_theory G')
def covering_from_hypotheses : Prop := nonempty_divisor_class → kaehler_dim_equals_module_dim_kahler_differential_scheme_theory_2 → local_ring_membership_condition_kahler_differential_scheme_theory → closed_point_density →
  closed_point_kahler_spanning → existence_of_covering_data_kahler_differential_scheme_theory
def covering_implies_property : Prop := existence_of_covering_data_kahler_differential_scheme_theory → ∀ G, height_bound_variant_one_kahler_differential_scheme_theory G → height_bound_conjecture_kahler_differential_scheme_theory

def computability_conjunction_kahler_differential_scheme_theory : Prop := (Computable bound_function_one ∧ height_bound_variant_one_kahler_differential_scheme_theory bound_function_one) ∧
  Computable bound_function_two ∧ height_bound_variant_two_kahler_differential_scheme_theory bound_function_two

end bounded_height_framework.V.extended_scheme_height_properties
