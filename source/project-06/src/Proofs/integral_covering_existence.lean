module
public import Proofs.signed_nat_list_polynomials
public import Proofs.kahler_height_bound

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties
def combined_growth_function (h : total_search_exists) : ℕ → ℕ :=
  algebraic_independence_bounding.iterated_99_composition fun g => height_bound_counting_lift.bound_function_1 g + bounded_min_witness_sum h g
end bounded_height_framework.V.extended_scheme_height_properties

noncomputable section
namespace bounded_height_framework.V.extended_scheme_height_properties
open NumberField Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

structure implicit_function_data_structure {K : Type} [Field K] [CharZero K] {a : ℕ} (y : Fin a → K) (n : ℕ) where
  s : ℕ
  x : Fin n ⊕ Fin s → K
  ρ : Fin s → MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ
  inv : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ
  ne : ∀ i, x i ≠ 0
  root : ∀ i, aeval (Sum.elim y x) (ρ i) = 0
  unit : aeval (Sum.elim y x) (inv * (Matrix.of fun i j => pderiv (.inr (.inr j)) (ρ i)).det) = 1
  top : gen (Sum.elim y x) = ⊤

def integral_covering_property {K : Type} [Field K] [CharZero K] {a n J : ℕ} {y : Fin a → K} (A : Fin J → implicit_function_data_structure y n) : Prop :=
  ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → ∃ j, ∀ i, (A j).x i ∈ O

def variety_covering_property : Prop := ∀ (K : Type) [Field K] [CharZero K] (a n : ℕ) (Y : Fin a ⊕ Fin n → K) (ϑ : K),
  AlgebraicIndependent ℚ Y → IsAlgebraic (gen Y) ϑ → (gen fun o : Option _ => o.elim ϑ Y) = ⊤ →
    ∃ (J : ℕ) (A : Fin J → implicit_function_data_structure (Y ∘ .inl) n), integral_covering_property A
def bounded_integral_covering (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (K ι : Type) [Field K] [CharZero K] [Fintype ι] (a n : ℕ)
  (Y : Fin a ⊕ Fin n → K) (w : ι → K), a + n + Fintype.card ι ≤ g → AlgebraicIndependent ℚ Y →
    (∀ l, bounded_dependence_with_constant g Y (w l)) → gen (Sum.elim Y w) = ⊤ → ∃ J ≤ G g, ∃ A : Fin J → implicit_function_data_structure (Y ∘ .inl) n,
      integral_covering_property A ∧ ∀ j, (A j).s ≤ G g ∧ (∀ i, bounded_dependence_with_constant (G g) Y ((A j).x i)) ∧ (∀ i, main_estimates_and_descent (G g) ((A j).ρ i)) ∧
        main_estimates_and_descent (G g) (A j).inv
def list_computed_integral_covering (G : ℕ → ℕ) : Prop := ∀ (a n : ℕ) (w : List signed_nat_list) (c : List problem_type),
  check_candidate (a, n, w) c = true → ∀ (K : Type) [Field K] [CharZero K] (x : ℕ → K),
    (AlgebraicIndependent ℚ fun i : Fin (a + n) => x i) → (signed_nat_list.pad_with_N (a + n) w).val x = 0 →
    (gen fun i : Fin (a + n + 1) => x i) = ⊤ → let g := G (Encodable.encode c)
      ∃ J ≤ g, ∃ A : Fin J → implicit_function_data_structure (fun i : Fin a => x i) n, integral_covering_property A ∧ ∀ j, (A j).s ≤ g ∧
        (∀ i, bounded_rational_expression g (fun i : Fin (a + n + 1) => x i) ((A j).x i)) ∧ (∀ i, main_estimates_and_descent g ((A j).ρ i)) ∧
          main_estimates_and_descent g (A j).inv
def encoding_bound_property (G : ℕ → ℕ) : Prop := ∀ (g a n : ℕ) (w : List signed_nat_list), a + n + w.length ≤ g →
  (∀ p ∈ w, p.length ≤ 2 ^ g ∧ ∀ m ∈ p, m.2.length ≤ g ∧ ∀ i ∈ m.2, i ≤ g) → Encodable.encode (a, n, w) ≤ G g
def kaehler_differential_generation_kahler_differential_scheme_theory_2 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ)
  (y : Fin 0 → K) (A : implicit_function_data_structure y n), has_transcendence_basis k K n → smooth_affine_conditions_n n (Algebra.adjoin k (Set.range A.x)) ∧
    ∀ q, ∀ z ∈ subalgebra_localization_denominators (Algebra.adjoin k (Set.range A.x)) q, ∃ c : Fin n → K,
      (∀ i, c i ∈ subalgebra_localization_denominators (Algebra.adjoin k (Set.range A.x)) q) ∧
        KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (A.x (.inl i))

def tensor_valuation_condition (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) {n : ℕ} (t : Fin n → K)
    (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → tensor_exterior_power k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => kaehler_differential_wedge k n t : tensor_exterior_power k K n m)
  is_proportional_family k n m ω ∧ ∀ i (O : ValuationSubring K), is_special_valuation_subring k n O → is_expressible_over_set k n m (O : Set K) (ω i)
def counting_bound_zero_growth (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : projective_scheme_data k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.function_field_adjoin),
    let w := ratio_map V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, bounded_dependence_with_constant g t (w o)) →
      (∀ i, bounded_rational_expression g w (f i)) → tensor_valuation_condition k m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.is_common_zero_point x → x b ≠ 0 →
        (has_small_degree_annihilator (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def implication_to_covering : Prop := property_v_finite_subalgebra_cover → variety_covering_property
def implication_to_kahler_differential_scheme_theory : Prop := eval_ring_homomorphism_properties → variety_covering_property → total_search_exists
def lift_implies_list_covering_kahler_differential_scheme_theory_2 : Prop := eval_ring_homomorphism_properties → ∀ G G', Lift G G' → list_computed_integral_covering G'
def lift_implies_encoding_bound : Prop := ∀ G G', Lift G G' → encoding_bound_property G'
def main_convergence_statement_kahler_differential_scheme_theory : Prop := V.dual_exists → eval_ring_homomorphism_properties → ∀ h G G', Lift G G' → (∀ b, bounded_min_witness_sum h b ≤ G b) →
  size_bound_class.entropy_admissibility G → Field.field_minimal_polynomial G → encoding_bound_property G → list_computed_integral_covering G → bounded_integral_covering G'
def height_bound_from_all_hypotheses : Prop := property_v_rational_descent → property_v_derivations_basis_kahler_differential_scheme_theory_2 → property_v_evaluation_determinant → kaehler_differential_generation_kahler_differential_scheme_theory_2 →
  differential_form_valuation_to_prime_transfer → differential_form_spanning_localization_kahler_differential_scheme_theory_2 → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → bounded_integral_covering G →
    height_bound_counting_lift.counting_bound_product_form G → counting_bound_zero_growth G'
def height_bound_implies_conclusion : Prop := ∀ G, counting_bound_zero_growth G → property_v_valuation_ring_extension

def computability_and_bounds_package (h : total_search_exists) : Prop :=
  Computable (combined_growth_function h) ∧ bounded_integral_covering (combined_growth_function h) ∧ counting_bound_zero_growth (combined_growth_function h)

end bounded_height_framework.V.extended_scheme_height_properties
