import Proofs.cone_system_fiber_properties
import Proofs.cohomological_height_bound
import Proofs.formal_smoothness_transcendence

noncomputable section

open Module bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open adelic_structure
open main_multivariable_approximation (squared_norm_sum_main_multivariable_approximation valuation_dominance_condition_main_multivariable_approximation)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

structure cone_data_cone_fundamental_theory (K : Type) where
  len : ℕ
  w : Fin 5 → Fin len → K
  m : ℕ

namespace cone_data_cone_fundamental_theory
variable (P : cone_data_cone_fundamental_theory K) {R : Subalgebra k K}

def trdeg_eq_via_adjoin_embedding (i : Fin 5) (φ : complex_points_of_subalgebra R) : ℝ := Real.log (squared_norm_sum_main_multivariable_approximation (φ.to_int_finsupp (P.w i)))
def ψ : complex_points_of_subalgebra R → ℝ := (P.m : ℝ)⁻¹ • (P.trdeg_eq_via_adjoin_embedding 0 - P.trdeg_eq_via_adjoin_embedding 1)
def θ : complex_points_of_subalgebra R → ℝ := P.trdeg_eq_via_adjoin_embedding 2 - P.trdeg_eq_via_adjoin_embedding 3

variable (k) in
def cone_condition_cone_valuation_functions (E : ℕ) : Prop := 0 < P.m ∧ (∀ i, ∃ l, P.w i l ≠ 0) ∧ (∀ l, valuation_dominance_condition_main_multivariable_approximation k (P.w 2) (P.w 3 l)) ∧
  ∀ (n : ℕ) (ξ : Fin n → K), ∃ T : Finset K, ∀ (D : Fin n → Derivation k K K) (R : Subalgebra k K) (U : structure_with_polynomial_data (complex_points_of_subalgebra R) n),
    main_hypotheses_bundle_discriminant_height_main U ξ D → IsTranscendenceBasis k ξ → (∀ a ∈ T, a ∈ R) → (∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R) →
      (∃ A : dynamical_system_data (complex_points_of_subalgebra R), A.meromorphic_order_bound U P.ψ ∧ A.trivial_order_condition U P.θ) ∧ U.boundedness_uniqueness P.θ ∧
        ∀ ε > (0 : ℝ), U.algebraic_independence_bounding ((E : ℝ) • P.ψ - P.trdeg_eq_via_adjoin_embedding 4 + ε • U.α)

end cone_data_cone_fundamental_theory

def cone_valuation_inequality_cone_fundamental_theory_3 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n E j e : ℕ) (P : cone_data_cone_fundamental_theory K)
  (D : Basis (Fin n) K (Derivation k K K)), 0 < n → FiniteDimensional (IntermediateField.adjoin k (Set.range (P.w 4))) K →
  P.cone_condition_cone_valuation_functions k E → ∃ f ≠ (0 : K), ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∃ u : Fin n → K,
    ((∃ l', ∀ l, O.valuation (P.w 2 l) ≤ O.valuation (P.w 3 l')) → ∀ i, O.valuation (u i) = 1) ∧
      ∀ B, 1 ≤ B → (∀ p, O.valuation (P.w 4 p) ≤ B) → ∀ l p, ∃ l', O.valuation (P.w 0 l ^ j * P.w 4 p ^ e * f) ≤
        O.valuation (P.w 1 l') ^ j * B ^ (n + 2) * O.valuation (multiplicity_limsup D u) ^ (j * P.m + e * E + 1)

def System.system_cone_property (Q : System) : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (c : ℕ)
  (x : Fin Q.N → K), Q.is_cone_point x → gen x = ⊤ → Q.is_local_section_tuple (algebraMap K L ∘ x) →
  (Q.triple_from_pair (algebraMap K L ∘ x)).encard ≤ c → ∃ P : cone_data_cone_fundamental_theory K, P.m ∣ Q.step_three c ∧ P.cone_condition_cone_valuation_functions ℚ Q.E ∧
    insert 0 (Set.range (P.w 4)) = insert 0 (Set.range (Q.pow x)) ∧ ∀ O : ValuationSubring L, (∀ a : ℚ, (a : L) ∈ O) →
      (∀ a, Q.equiv_structure (algebraMap K L ∘ x) O a → ∀ l', ∃ l,
        O.valuation (a ^ P.m * algebraMap K L (P.w 1 l')) ≤ O.valuation (algebraMap K L (P.w 0 l))) ∧
      (Q.good_function_structure_probabilistic_independence_bounds (algebraMap K L ∘ x) O → ∃ l', ∀ l,
        O.valuation (algebraMap K L (P.w 2 l)) ≤ O.valuation (algebraMap K L (P.w 3 l')))

def cone_implies_main : Prop := ∀ Q : System, Q.entropy_admissibility → Q.system_cone_property → Q.differential_operator_structure

end bounded_height_framework.height_bound_conjectures_2.Cone
