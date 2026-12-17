import Proofs.nonvanishing_existence
import Proofs.tower_bound_hilbert_function
import Proofs.voita_tower_inequalities
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace hilbert_function_degree_bounds.B
open MvPolynomial IntermediateField Module reduction_valuation_roth E291425 height_chain_conjectures canonical_height_and_annihilator_conjectures.growth_param_conditions bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.option_elimination_reduction Height
open bounded_height_framework_2.V (pointed_stalk_hom)
open Fintype (card)
noncomputable section

def poly_property_implication : Prop := ∀ (γ ι κ : Type) [Fintype ι] [Fintype κ] (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ M →
  (∀ i, bounded_height_number_field_conditions g (Y i)) → (∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), fiber_nonempty_noether_lemma_and_nullstellensatz Y c → ¬ AlgebraicIndependent ℚ c) →
  ∃ μ : MvPolynomial γ ℤ, μ ≠ 0 ∧ bounded_height_number_field_conditions (aux_bound_exp M g) μ ∧
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), fiber_nonempty_noether_lemma_and_nullstellensatz Y c → aeval c μ = 0
def linear_recurrence_and_polynomial_bounds : Prop := ∀ G : ℕ → ℕ, Monotone G → (∀ k, k ≤ G k) → ∀ (F ι : Type) [Field F] [CharZero F] [Fintype ι] (c : ι → F)
  (k₀ : ℕ), 1 ≤ k₀ → ∃ (k : ℕ) (S : Finset ι), k₀ ≤ k ∧ k ≤ G^[card ι] k₀ ∧ ¬ has_small_degree_annihilator (G k) (fun t : S => c t) ∧
    ∀ i, bounded_dependence_with_constant k (fun t : S => c t) (c i)
def single_element_polynomial_approximation_polynomial_vanishing_height_bounds : Prop := ∀ (F τ : Type) [Field F] [CharZero F] (t : τ → F) (a : F) (k : ℕ), ¬ has_small_degree_annihilator k t → bounded_dependence_with_constant k t a →
  ∃ ρ : MvPolynomial (Option τ) ℤ, bounded_height_number_field_conditions (2 ^ k * k) ρ ∧ aeval (fun o => o.elim a t) ρ = 0 ∧
    aeval (fun o : Option τ => o.elim a t) (pderiv none ρ) ≠ 0
def bounded_degree_polynomial_cardinality : Prop := ∀ (σ : Type) [Fintype σ] (e : ℕ), {H : MvPolynomial σ ℤ | bounded_height_number_field_conditions e H}.encard ≤ (T 8 (e + card σ) : ℕ)
def vector_non_degeneracy_from_large_set : Prop := ∀ (K τ : Type) [Field K] [Fintype τ] (ν n e : ℕ) (t : τ → K) (X : Set (finsupp_zmod_p K ν)), ¬ has_small_degree_annihilator e t →
  field_data (T 12 (e + card τ + n * ν)) X → ∃ y : Fin n → finsupp_zmod_p K ν, (∀ i, y i ∈ X ∧ y i 0 ≠ 0) ∧
    ¬ has_small_degree_annihilator e (Sum.elim t fun p : Fin n × Fin ν => y p.1 p.2.succ / y p.1 0)

def smooth_nonvanishing_theta_structure {L τ κ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) : Prop :=
  AlgebraicIndependent ℚ y ∧ card τ + card κ ≤ g ∧ ∀ l, bounded_dependence_with_constant g y (w l)
def master_axioms : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) (a : L),
  smooth_nonvanishing_theta_structure g y w → bounded_rational_expression g w a → bounded_dependence_with_constant (T 8 g) y a
def zero_set_volume_bound : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L), smooth_nonvanishing_theta_structure g y w →
  (∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) → ∃ l, 1 ≤ O.valuation (w l)) →
    ∃ R : MvPolynomial κ ℤ, bounded_height_number_field_conditions (T 20 g) R ∧ aeval w R = 0 ∧ R.coeff 0 ≠ 0

structure noetherian_condition {F ι π : Type} [Field F] [Fintype ι] [Fintype π] (c : ι → F) (S : Finset ι) (y : π → F) (k G : ℕ) : Type 1 where
  L : Type
  [subfield_gen : Field L]
  [main_product_construction : CharZero L]
  [orbit_set_is_closed : IsAlgClosed L]
  ξ : ι → L
  η : π → L
  z : pointed_stalk_hom L F
  fg_implies_finite_span : smooth_nonvanishing_theta_structure k (Sum.elim (fun t : S => ξ t) η) (Sum.elim ξ η)
  alg : ∀ i, bounded_dependence_with_constant k (fun t : S => ξ t) (ξ i)
  val : (∀ i, z.val (ξ i) = c i) ∧ ∀ p, z.val (η p) = y p
  dependent_element_in_valuation_ring : ∀ a, bounded_rational_expression G (Sum.elim ξ η) a → a ∈ z.A
attribute [instance] noetherian_condition.subfield_gen noetherian_condition.main_product_construction noetherian_condition.orbit_set_is_closed
def exists_reduction_family : Prop := ∀ (F ι π : Type) [Field F] [CharZero F] [Fintype ι] [Fintype π] (c : ι → F) (S : Finset ι) (y : π → F)
  (k G : ℕ), 2 * (card ι + card π) ≤ k → T 2 k ≤ G → (∀ i, bounded_dependence_with_constant k (fun t : S => c t) (c i)) →
  ¬ has_small_degree_annihilator (T 10 G) (Sum.elim (fun t : S => c t) y) → Nonempty (noetherian_condition c S y (T 2 k) G)
def conjecture_torsion_bound : Prop := ∀ (L F τ κ ι ι' B κ' : Type) [Field L] [CharZero L] [Field F] [NumberField F] [Fintype τ] [Fintype κ]
  [Fintype ι] [Fintype ι'] [Fintype B] [Fintype κ'] (g r : ℕ) (y : τ → L) (w : κ → L) (z : pointed_stalk_hom L F) (a : ι → L) (b : ι' → L)
  (g₀ : L) (j : B → L) (u : B → κ' → L) (C : ℝ), smooth_nonvanishing_theta_structure g y w → r ≤ g → (∀ x, bounded_rational_expression (T 2 g) w x → x ∈ z.A) → a ≠ 0 → g₀ ≠ 0 →
  (∀ x ∈ insert g₀ (Set.range a ∪ Set.range b), bounded_rational_expression g w x) →
  (∀ β, j β ≠ 0 ∧ bounded_rational_expression g w (j β) ∧ ∀ i, u β i ≠ 0 ∧ bounded_rational_expression g w (u β i)) →
  (∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) → ∃ β, (∀ i, O.valuation (u β i) = 1) ∧
    O.valuation g₀ * value_group_of_family O a ≤ O.valuation (j β) ^ r * value_group_of_family O b) →
  (∀ α β, height_correction_sum (fun v => Real.log (hermitian_norm v)) (fun β => z.val (j β)) (fun β i => z.val (u β i)) α β ≤ C) →
  logHeight (fun i => z.val (a i)) ≤ logHeight (fun i => z.val (b i)) + r * C + finrank ℚ F * (T 50 g : ℕ)
def derivation_and_valuation_bound_for_homogeneous_system : Prop := ∀ (L ι : Type) [Field L] [IsAlgClosed L] [CharZero L] (ξ : ι → L) (κ : Subfield L) (ν s b₀ : ℕ)
  (Φ : Fin (ν + 1) → embedding_data_multivariate_system_framework L ν) (A : Fin (ν + 1) → Fin (ν + 1) → embedding_data_multivariate_system_framework L ν) (x : finsupp_zmod_p L ν) (K j : ℕ), (∀ i, ξ i ∈ κ) →
  (∀ a, (Φ a).IsHomogeneous s) → (∀ a α, (Φ a).coeff α ∈ insert 0 (Set.range ξ)) → (∀ c, X c ^ b₀ = ∑ i, A c i * Φ i) → x 0 = 1 →
  (AlgebraicIndependent κ fun a : Fin ν => x a.succ) → 0 < j → 2 * (j + ν) ≤ K →
  ∃ (D : Fin ν → Derivation κ (adjoin κ (Set.range fun a : Fin ν => x a.succ)) (adjoin κ (Set.range fun a : Fin ν => x a.succ)))
    (U : Finset (Fin ν → adjoin κ (Set.range fun a : Fin ν => x a.succ))),
    (∀ a b, D a ⟨x b.succ, subset_adjoin _ _ ⟨b, rfl⟩⟩ = if a = b then 1 else 0) ∧
    (∀ u ∈ U, normalized_jacobian_ratio D u ≠ 0 ∧ ∀ b, bounded_rational_expression (T 12 (s + K)) (Sum.elim ξ fun a : Fin ν => x a.succ) (u b : L)) ∧
    ∀ (O : ValuationSubring L) (e : O.ValueGroup), (∀ q : ℚ, (q : L) ∈ O) → 1 ≤ e → (∀ a, ValuationDivisibilityCondition O (Φ a) e) →
      (∀ a b, ValuationDivisibilityCondition O (A a b) e) → ∃ u ∈ U, (∀ b, O.valuation (u b : L) = 1) ∧ ∃ ζ β, uniformizer_structure O Φ K (j + ν) (e ^ 2) ζ β ∧
        O.valuation β * value_group_of_family O x ^ s = value_group_of_family O (fun a => eval x (Φ a)) ∧ 1 ≤ O.valuation (linearized_coefficient_matrix ζ).det ^ (j * j) * e ^ (2 * ν * j) *
          (O.valuation (normalized_jacobian_ratio D u).1 * value_group_of_family O x ^ (ν + 1)) ^ ((j + 2 * ν) * (j + ν))
def prime_valuation_condition_valuation_integrality_bounds_5 {L F κ : Type} [Field L] [Field F] [NumberField F] (w : κ → L) (z : pointed_stalk_hom L F) (g : ℕ)
    (f : ∀ O : ValuationSubring L, O.ValueGroup) (h : ℝ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (b : ι → L),
  (∀ i, bounded_rational_expression g w (b i) ∧ b i ∈ z.A) ∧ (fun i => z.val (b i)) ≠ 0 ∧ (∀ O, value_group_of_family O b = f O) ∧ log_house (fun i => z.val (b i)) = h
def valuation_approximation_monotonicity : Prop := ∀ (L F κ : Type) [Field L] [Field F] [NumberField F] (w : κ → L) (z : pointed_stalk_hom L F),
  (∀ g g' f h, g ≤ g' → prime_valuation_condition_valuation_integrality_bounds_5 w z g f h → prime_valuation_condition_valuation_integrality_bounds_5 w z g' f h) ∧
  (∀ g g' f f' h h', prime_valuation_condition_valuation_integrality_bounds_5 w z g f h → prime_valuation_condition_valuation_integrality_bounds_5 w z g' f' h' → prime_valuation_condition_valuation_integrality_bounds_5 w z (g + g') (fun O => f O * f' O) (h + h')) ∧
  (∀ g f h (n : ℕ), prime_valuation_condition_valuation_integrality_bounds_5 w z g f h → prime_valuation_condition_valuation_integrality_bounds_5 w z (n * g) (fun O => f O ^ n) (n * h)) ∧
  ∀ (ι : Type) [Fintype ι] g (f : ι → ∀ O : ValuationSubring L, O.ValueGroup) (h : ι → ℝ), (∀ i, prime_valuation_condition_valuation_integrality_bounds_5 w z g (f i) (h i)) →
    prime_valuation_condition_valuation_integrality_bounds_5 w z (card ι * g) (fun O => ∏ i, f i O) (∑ i, h i)
def steinberg_definition : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (n ν k g r : ℕ) (c : ι → F) (S : Finset ι)
  (y : Fin n × Fin ν → F) (M : noetherian_condition c S y k (T 10 g)) (κ : Subfield M.L) (H : ℝ), k ≤ g → r ≤ g → n ≤ g → 0 ≤ H → (∀ i, M.ξ i ∈ κ) →
  ¬ has_small_degree_annihilator (T 30 g) (Sum.elim (fun t : S => c t) y) → (∀ l, log_house ![1, Sum.elim c y l] ≤ H) →
  ∀ (D : ∀ i, Fin ν → Derivation κ (adjoin κ (Set.range fun a => M.η (i, a))) (adjoin κ (Set.range fun a => M.η (i, a))))
    (U : ∀ i, Finset (Fin ν → adjoin κ (Set.range fun a => M.η (i, a)))),
  (∀ i a b, D i a ⟨M.η (i, b), subset_adjoin _ _ ⟨b, rfl⟩⟩ = if a = b then 1 else 0) →
  (∀ i, ∀ u ∈ U i, normalized_jacobian_ratio (D i) u ≠ 0 ∧ ∀ b, bounded_rational_expression g (Sum.elim M.ξ fun a => M.η (i, a)) (u b : M.L)) →
  ∀ (g₀ : M.L) (a : ∀ O : ValuationSubring M.L, O.ValueGroup) (f : Fin n → ∀ O : ValuationSubring M.L, O.ValueGroup) (h h' : ℝ),
  g₀ ≠ 0 → bounded_rational_expression g (Sum.elim M.ξ M.η) g₀ → prime_valuation_condition_valuation_integrality_bounds_5 (Sum.elim M.ξ M.η) M.z g a h →
  (∀ i, ∃ h₁ ≤ h', prime_valuation_condition_valuation_integrality_bounds_5 (Sum.elim M.ξ M.η) M.z g (f i) h₁) →
  (∀ O : ValuationSubring M.L, (∀ q : ℚ, (q : M.L) ∈ O) → ∀ i, ∃ u ∈ U i, (∀ b, O.valuation (u b : M.L) = 1) ∧
    O.valuation g₀ * a O ≤ O.valuation (normalized_jacobian_ratio (D i) u).1 ^ r * f i O) →
  n * h ≤ n * h' + r * (2 * (card ι : ℝ) ^ 2 + 1) * H + (T 70 g : ℕ) * (finrank ℚ F + log_discriminant_height_chain_conjectures F)
def axiom_height_growth_bound : Prop := ∀ ν s, 2 ≤ s → ∃ b₀ c : ℕ, b₀ + c ≤ T 12 (ν + s) ∧ ∀ (K : Type) [Field K] [NumberField K] (Φ : height_chain_conjectures.homogeneous_injective_system K ν s)
  (X Y : Set (finsupp_zmod_p K ν)) (U η : ℝ) (m : ℕ), 1 ≤ U → Φ.rational_point_structure X Y → main_arithmetic_geometry_results U X → main_arithmetic_geometry_results U Y →
  (∀ u : GL (Fin (ν + 1)) K, ¬ exists_nonvanishing_homogeneous (c + m) X fun x => ht (u.1.mulVec x) ≤ η * U) →
  ∃ (r : K) (A : Fin (ν + 1) → Fin (ν + 1) → embedding_data_multivariate_system_framework K ν) (z : partial_function_with_tag_type ν m → Fin (ν + 1) ⊕ Fin (ν + 1) → finsupp_zmod_p K ν), r ≠ 0 ∧
    (∀ a, MvPolynomial.X a ^ b₀ = ∑ i, A a i * (C r * Φ.F i)) ∧ (∀ a b, (A a b).IsHomogeneous (b₀ - s)) ∧
    (∀ a α, log_house ![1, r * (Φ.F a).coeff α] ≤ c * U ∧ ∀ b, log_house ![1, (A a b).coeff α] ≤ c * U) ∧
    (∀ i t, z i t 0 = 1 ∧ ∃ e : K, e • z i t ∈ X) ∧ (∀ i, η * U < log_house (main_existence_theorem_homogeneous_approximation_4 (z i))) ∧
    ∀ t (G : embedding_data_multivariate_system_framework K ν), G.IsHomogeneous m → (∀ i, eval (z i t) G = 0) → G = 0
def continuity_estimate : Prop := linear_recurrence_and_polynomial_bounds → vector_non_degeneracy_from_large_set → exists_reduction_family → derivation_and_valuation_bound_for_homogeneous_system → valuation_approximation_monotonicity → steinberg_definition → axiom_height_growth_bound → ∀ N, 1 ≤ N → existence_of_linear_transform_with_height_bound N

end
end hilbert_function_degree_bounds.B
