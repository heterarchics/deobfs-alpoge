import Proofs.cone_valuation_extension
import Proofs.place_height_cone_fundamentals

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open MvPolynomial NumberField Height Module Real bounded_height_framework.V.algebraic_independence_bounding reduction_axioms adelic_structure

def transcendence_cone_data.valuation_basis_data {n : ℕ} (X : transcendence_cone_data n) {E : Type} [Field E] (val : X.K → E) (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] (ρ : E →+* L) (x : L), bounded_dependence_with_constant s (ρ ∘ val ∘ X.τ) x → ∃ a, bounded_dependence_with_constant s X.τ a ∧ ρ (val a) = x

namespace System
variable (Q : System) {n : ℕ} (X : transcendence_cone_data n)

def valuation_compatibility_state_machine_expansion (s : ℕ) (x : Fin Q.N → X.K) : Prop := Q.has_nat_size s ∧ has_rational_expansion s X.τ ∧ Q.system_cone_solution X s x ∧ ∀ z ∈ Q.triple_from_pair x,
  X.good_tuple_structure_truncated_gauge_approximation s z.2 ∧ ∀ p ∈ Q.affine_ratio_map, ∃ a, bounded_dependence_with_constant s X.τ a ∧ a ^ Q.wt p = z.2 p

def periodic_function_structure (x : Fin Q.N → X.K) (s m j L : ℕ) (f : X.K) : Prop := ∀ p, ∀ a ≠ (0 : X.K), Q.pow x p ≠ 0 →
  bounded_dependence_with_constant s X.τ a → (∀ (r : ℕ) (t : Fin r → X.K), X.good_tuple_structure_truncated_gauge_approximation s t → (∀ O, rationals_and_elements_in_valuation_subring O t → Q.equiv_structure x O a) →
    X.has_bounded_lift t m (Q.pow x p ^ L * a ^ j * f)) ∧ ∀ z ∈ Q.triple_from_pair x, ∀ l, aeval (Q.loc_scale a⁻¹ z.2) (Q.δ z.1 l) ≠ 0 →
      ∃ (Y : transcendence_cone_data n) (ι : Y.K →+* X.K) (x' z' : Fin Q.N → Y.K) (b : Y.K), Q.system_embedding_compatibility ι x a z l x' z' ∧
        gen (Fin.append x' z') = ⊤ ∧ ι b = Q.pow x p ^ L * a ^ j * f ∧
          Y.is_rational_function_at_c (Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z') m b

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

def cone_system_galois_compatible (x : Fin Q.N → F) (x' : Fin Q.N → E) : Prop := Q.is_cone_point x' ∧ Q.bounded_orbit_point x' ∧
  ∃ (E₁ : Type) (_ : Field E₁) (_ : NumberField E₁) (_ : Algebra F E₁) (_ : Algebra E E₁) (_ : IsScalarTower F E E₁)
    (_ : IsGalois F E₁) (ν : E₁), ν ≠ 0 ∧ algebraMap F E₁ ∘ x = Q.loc_scale ν (algebraMap E E₁ ∘ x')

variable (F) in
def valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (x : Fin Q.N → E) (v : FinitePlace E) : Prop := ∃ z ∈ Q.triple_from_pair x, ∃ p ∈ Q.affine_ratio_map, z.2 p ≠ 0 ∧
  ∀ a, a ^ Q.wt p = z.2 p → (∀ p', v (Q.loc_scale a⁻¹ z.2 p') ≤ 1) ∧ (∃ l, v (aeval (Q.loc_scale a⁻¹ z.2) (Q.δ z.1 l)) = 1) ∧
    place_factors_through_base F v (Set.range (Fin.append (Q.loc_scale a⁻¹ x) (Q.loc_scale a⁻¹ z.2)))

def cone_system_height_bound_cone_system_properties_2 (x : Fin Q.N → E) (h : ℝ) : Prop := ∃ (a : InfinitePlace E → E) (b : FinitePlace E → E),
  (∀ v, Q.weighted_homogeneous_support_condition x v.1 (a v)) ∧ (∀ v, Q.weighted_homogeneous_support_condition x v.1 (b v)) ∧ {v : FinitePlace E | v (b v) ≠ 1}.Finite ∧
    ∑ v : InfinitePlace E, v.mult * log (v (a v)) + ∑ᶠ v : FinitePlace E, log (v (b v)) ≤ h

end System

def cone_main_theorem_cone_fundamental_theory_4 : Prop := ∀ (Q : System) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (x : Fin Q.N → F) (x' : Fin Q.N → E) (S : Set (FinitePlace F)), Q.entropy_admissibility → Q.cone_system_galois_compatible x x' → Q.cover_condition x S →
    ∀ v ∉ gen_set_at_j E S, v (Q.W : E) = 1 → Q.valuation_derivative_bound_linear_recurrence_and_polynomial_bounds F x' v

def cone_height_transfer : Prop := ∀ (Q : System) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (x : Fin Q.N → F) (x' : Fin Q.N → E) (h : ℝ), Q.entropy_admissibility → Q.cone_system_galois_compatible x x' → Q.cone_system_height_bound_cone_system_properties_2 x' (finrank F E * h) →
    ∃ (E₁ : Type) (_ : Field E₁) (_ : NumberField E₁) (_ : Algebra F E₁), Q.cone_system_height_bound_cone_system_properties_2 (algebraMap F E₁ ∘ x) (finrank F E₁ * h)

def prime_above_structure : Prop := ∀ (n : ℕ) (K E : Type) [Field K] [CharZero K] [Field E] [CharZero E] [IsAlgClosed E]
  (τ : Fin n → K) (t : Fin n → E), AlgebraicIndependent ℚ τ → ∃ z : ring_hom_data K E, (∀ l, τ l ∈ z.A ∧ z.val (τ l) = t l) ∧
    ∀ e, ¬ bounded_algebraic_dependence e t → ∀ f, bounded_dependence_with_constant e τ f → f ∈ z.A

variable (G G' : ℕ → ℕ)

def cone_subtuple_nonvanishing : Prop := ∀ (g N : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin N → F), N ≤ g →
  ∃ (s n : ℕ) (T : Fin n → Fin N), g ≤ s ∧ n ≤ N ∧ G^[99] s ≤ G' g ∧ ¬ bounded_algebraic_dependence (G^[99] s) (y ∘ T) ∧
    ∀ p, bounded_dependence_with_constant s (y ∘ T) (y p)

def cone_galois_lift : Prop := ∀ (s e n : ℕ) (F : Type) [Field F] [NumberField F] (t : Fin n → F), n < s → s ≤ e →
  ¬ bounded_algebraic_dependence (G e) t → ∃ (X : transcendence_cone_data n) (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (z : ring_hom_data X.K E),
    IsGalois F E ∧ finrank F E ≤ G s ∧ X.Over z F (G s) ∧ X.good_hypothesis z e ∧ z.val ∘ X.τ = algebraMap F E ∘ t ∧
      X.valuation_basis_data id s ∧ X.valuation_basis_data z.val s

def cone_jacobian_condition : Prop := ∀ (s n : ℕ) (Q : System) (L : Type) [Field L] [CharZero L] (t : Fin n → L) (x : Fin Q.N → L),
  Q.has_nat_size s → Q.entropy_admissibility → n ≤ s → Q.is_cone_point x → (∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, bounded_height_number_field_structure s P ∧
    aeval (fun o : Option (Fin n) => o.elim (x p) t) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (x p) t) (pderiv none P) ≠ 0) →
    ∀ S b, Q.valid_transition x S b → ∀ l, bounded_dependence_with_constant (G s) t (b l)

def cone_image_preservation_cone_fundamental_theory : Prop := ∀ s : ℕ, ∃ s₁, s < s₁ ∧ s₁ ≤ G s ∧ ∀ (n : ℕ) (Q : System) (X : transcendence_cone_data n) (E : Type) [Field E]
  [CharZero E] (z : ring_hom_data X.K E) (x : Fin Q.N → X.K), Q.has_nat_size s → Q.entropy_admissibility → n ≤ s → X.good_tuple_structure_truncated_gauge_approximation s x → X.good_hypothesis z (G s) →
  X.valuation_basis_data id s₁ → X.valuation_basis_data z.val s₁ → Q.is_cone_point (z.val ∘ x) → Q.is_cone_point x ∧ Q.bounded_orbit_point x ∧ Q.bounded_orbit_point (z.val ∘ x) ∧
    (Q.triple_from_pair x).encard ≤ G s ∧ Q.triple_from_pair (z.val ∘ x) = (fun w => (w.1, z.val ∘ w.2)) '' Q.triple_from_pair x ∧
      ∀ w ∈ Q.triple_from_pair x, X.good_tuple_structure_truncated_gauge_approximation s₁ w.2 ∧ ∀ p ∈ Q.affine_ratio_map, ∃ a, bounded_dependence_with_constant s₁ X.τ a ∧ a ^ Q.wt p = w.2 p

def cone_ratio_lift : Prop := ∀ (s e n : ℕ) (Q : System) (F : Type) [Field F] [NumberField F] (x : Fin Q.N → F)
  (p₀ : Fin Q.N) (T : Fin n → Fin Q.N), Q.has_nat_size s → Q.entropy_admissibility → Q.is_cone_point x → 0 < Q.wt p₀ → x p₀ ≠ 0 → n ≤ s → s ≤ e →
  (¬ bounded_algebraic_dependence (G e) fun l => Q.pow x (T l) / Q.pow x p₀) →
  (∀ p, bounded_dependence_with_constant s (fun l => Q.pow x (T l) / Q.pow x p₀) (Q.pow x p / Q.pow x p₀)) →
  ∃ (X : transcendence_cone_data n) (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (z : ring_hom_data X.K E) (x' : Fin Q.N → X.K),
    IsGalois F E ∧ finrank F E ≤ G s ∧ X.Over z F (G s) ∧ X.good_hypothesis z e ∧ Q.valuation_compatibility_state_machine_expansion X (G s) x' ∧
      Q.cone_system_galois_compatible x (z.val ∘ x') ∧ Q.triple_from_pair (z.val ∘ x') = (fun w => (w.1, z.val ∘ w.2)) '' Q.triple_from_pair x'

def cone_valuation_factorization : Prop := ∀ (s n : ℕ) (Q : System) (X : transcendence_cone_data n) (x : Fin Q.N → X.K) (Γ : Type) [LinearOrder Γ]
  (v : X.K → Γ), Q.entropy_admissibility → Q.valuation_compatibility_state_machine_expansion X s x → ∃ (a : X.K) (r : ℕ) (c : Fin r → X.K), a ≠ 0 ∧ bounded_dependence_with_constant s X.τ a ∧
    X.good_tuple_structure_truncated_gauge_approximation s c ∧ (X.good_tuple_structure_truncated_gauge_approximation (G s) fun i => a / c i) ∧ (∀ i, c i ≠ 0 ∧ v a ≤ v (c i)) ∧
    (∀ O, (rationals_and_elements_in_valuation_subring O fun i => a / c i) → Q.equiv_structure x O a) ∧ ∃ z ∈ Q.triple_from_pair x, ∀ p ∈ Q.affine_ratio_map, z.2 p = 0 ∨
      ∃ a', bounded_dependence_with_constant s X.τ a' ∧ a' ^ Q.wt p = z.2 p ∧ v a' ≤ v a

def cone_height_decomposition : Prop := ∀ (s n : ℕ) (Q : System) (X : transcendence_cone_data n) (x : Fin Q.N → X.K), Q.entropy_admissibility → Q.differential_operator_structure → Q.valuation_compatibility_state_machine_expansion X s x →
  ∃ (m j L : ℕ) (f : X.K), 0 < m ∧ 0 < j ∧ 0 < L ∧ m + j + L ≤ G s ∧ s * m ≤ (s + 1) * j ∧ f ≠ 0 ∧
    bounded_dependence_with_constant (G s) X.τ f ∧ Q.periodic_function_structure X x s m j L f

def cone_local_height_bound_cone_fundamental_theory_3 : Prop := ∀ s : ℕ, ∃ s₁, s ≤ s₁ ∧ s₁ ≤ G s ∧ ∀ (s₂ n m j L : ℕ) (Q : System) (X : transcendence_cone_data n) (F E : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (z : ring_hom_data X.K E) (x : Fin Q.N → X.K) (f : X.K)
  (p : Fin Q.N), Q.entropy_admissibility → Q.valuation_compatibility_state_machine_expansion X s x → Q.periodic_function_structure X x s₁ m j L f → s₁ + j + L ≤ s₂ → f ≠ 0 → bounded_dependence_with_constant s₂ X.τ f →
  X.good_hypothesis z (G s₂) → Q.triple_from_pair (z.val ∘ x) = (fun w => (w.1, z.val ∘ w.2)) '' Q.triple_from_pair x → Q.pow x p ≠ 0 →
    (∀ v : InfinitePlace E, ∃ a, bounded_dependence_with_constant s X.τ a ∧ Q.weighted_homogeneous_support_condition (z.val ∘ x) v.1 (z.val a) ∧
      X.solution_point_data X.has_bounded_lift z.val (.inl v) (G s₂) m (Q.pow x p ^ L * a ^ j * f)) ∧ ∀ v : FinitePlace E,
    (∃ a, bounded_dependence_with_constant s X.τ a ∧ Q.weighted_homogeneous_support_condition (z.val ∘ x) v.1 (z.val a) ∧
      X.solution_point_data X.has_bounded_lift z.val (.inr v) (G s₂) m (Q.pow x p ^ L * a ^ j * f)) ∧ (Q.valuation_derivative_bound_linear_recurrence_and_polynomial_bounds F (z.val ∘ x) v →
    ∃ a, bounded_dependence_with_constant s X.τ a ∧ Q.weighted_homogeneous_support_condition (z.val ∘ x) v.1 (z.val a) ∧ X.regular_at_point z F v (G s₂) m (Q.pow x p ^ L * a ^ j * f))

def cone_global_height_bound_cone_fundamental_theory_3 : Prop := ∀ (s n : ℕ) (Q : System) (X : transcendence_cone_data n) (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] [IsGalois F E] (z : ring_hom_data X.K E) (x : Fin Q.N → X.K) (S : Set (FinitePlace F)), Q.entropy_admissibility →
  Q.differential_operator_structure → Q.valuation_compatibility_state_machine_expansion X s x → X.Over z F s → finrank ℚ E ≤ s → X.good_hypothesis z (G s) → S.Finite →
  Q.triple_from_pair (z.val ∘ x) = (fun w => (w.1, z.val ∘ w.2)) '' Q.triple_from_pair x →
  (∀ v ∉ gen_set_at_j E S, v (Q.W : E) = 1 → Q.valuation_derivative_bound_linear_recurrence_and_polynomial_bounds F (z.val ∘ x) v) →
    Q.cone_system_height_bound_cone_system_properties_2 (z.val ∘ x) (finrank F E * ((1 + 1 / (s + 1)) * (sum_log_abs_norm_places S + log |(discr F : ℝ)|) + G s))

def cone_property_1_cone_fundamental_theory_2 : Prop := conductor_properties_conjecture → coherent_pair_property → iterative_approximation_estimates → hensel_lift_condition_cone_fundamental_theory → cone_main_theorem_cone_fundamental_theory_4
def cone_property_2 : Prop := main_hypotheses_bundle_main_approximation_theorem → conductor_properties_conjecture → coherent_pair_property → iterative_approximation_estimates → cone_height_transfer
def cone_property_3 : Prop := ∀ G, good_function_structure_probabilistic_independence_bounds G → cone_subtuple_nonvanishing G (iterated_99_composition G)
def cone_galois_lift_property : Prop := V.derivation_logarithmic_matrix.existence_dual_derivations → V.derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → prime_above_structure → ∀ G G', Lift G G' →
  has_nat_size.entropy_admissibility G → finite_solution_bound G → evaluation_at_maximal_ideal G → cone_galois_lift G'
def cone_property_5 : Prop := ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → cone_jacobian_condition G'
def cone_property_6 : Prop := ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → finite_solution_bound G → evaluation_at_maximal_ideal G → cone_jacobian_condition G → cone_image_preservation_cone_fundamental_theory G'
def cone_property_7 : Prop := coherent_pair_property → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → evaluation_at_maximal_ideal G → cone_galois_lift G →
  cone_image_preservation_cone_fundamental_theory G → cone_ratio_lift G'
def cone_property_8 : Prop := ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → cone_valuation_factorization G'
def cone_property_9 : Prop := cone_universality_property → coherent_pair_property → existence_of_bounded_nonzero_element → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → cone_transfer_property_cone_fundamental_theory G →
  cone_valuation_factorization G → cone_key_existence_property G → cone_height_decomposition G'
def cone_property_10 : Prop := cone_universality_property → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → evaluation_at_maximal_ideal G → cone_valuation_factorization G → cone_local_height_bound_cone_fundamental_theory_3 G'
def cone_property_11 : Prop := main_hypotheses_bundle_main_approximation_theorem → conductor_properties_conjecture → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → finite_solution_bound G → evaluation_at_maximal_ideal G →
  cone_height_decomposition G → cone_local_height_bound_cone_fundamental_theory_3 G → cone_galois_summation_bound G → cone_global_height_bound_cone_fundamental_theory_3 G'
def cone_system_growth_property : Prop := conductor_properties_conjecture → cone_main_theorem_cone_fundamental_theory_4 → cone_height_transfer → ∀ G G', good_function_structure_probabilistic_independence_bounds G → cone_subtuple_nonvanishing G G' →
  cone_ratio_lift G → cone_global_height_bound_cone_fundamental_theory_3 G → cone_system_growth_condition G'

end bounded_height_framework.height_bound_conjectures_2.Cone
