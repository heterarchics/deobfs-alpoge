module
public import Proofs.divisor_valuation_covering_data
public import Proofs.iterated_power_growth_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open NumberField Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.distance_completeness

def diophantine_approximation_bound_height_bound_roth_theorem (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g j : ℕ) (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (q s : ℕ) (𝒜 : V.extended_polynomial_valuation_conditions q s) (K A : V.divisor_data)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.has_nat_size g →
    K.good_kahler_form (φ • proper_integral_group_object_etale_derivations_galois_spectrum.max_minors_matrix 𝒜.τ) → bounded_dependence_with_constant g 𝒜.τ φ → (∀ i, 𝒜.dominates_at_j g K i (κ i)) →
    A.auxiliary_sequence_condition m σ → m ≤ g → (∀ l, bounded_dependence_with_constant g 𝒜.τ (σ l)) → (∀ i, 𝒜.dominates_at_j g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    bounded_algebraic_dependence (e g j (finrank ℚ F)) (P.gen_element_of_index_schanuel_main_existence ∘ 𝒜.τ) ∨
    ∀ (c : valuation_subring_data_reduced_basis_valuation F → Fin (q + 1)) (T : Finset (valuation_subring_data_reduced_basis_valuation F)) (D : T → V.divisor_data) (h : T → V.K),
      (∀ w, 𝒜.norm_dominance P w (c w)) → (∀ w, (D w).stalk_condition_at_closed_points ∧ 𝒜.dominates_at_j g (D w) (c w) (h w)) →
      (∑ᶠ w : valuation_subring_data_reduced_basis_valuation F, -Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (κ (c w))))) +
          ∑ w : T, (-Real.log (w.1.norm (P.gen_element_of_index_schanuel_main_existence (h w))) - w.1.cone_height) ≤
        1 / (j + 1) * (∑ᶠ w : valuation_subring_data_reduced_basis_valuation F, -Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (a (c w))))) +
          err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|)

theorem diophantine_approximation_bound_height_bound_roth_theorem.diophantine_bound_diagonal_specialization {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (h : diophantine_approximation_bound_height_bound_roth_theorem e err) :
    generalized_height_inequality_with_error (fun g => e g g) fun g => err g g := fun g => h g g

def tower_degree_parameter (b j : ℕ) : ℕ := diophantine_approximation_height_bounds.sub_fin_succ 3 ((j + 2) ^ 2 ^ (2 * 10 ^ 15 * (b + 1) ^ 5))

def explicit_diophantine_bound_height_bound_roth_theorem_2 : Prop := diophantine_approximation_bound_height_bound_roth_theorem (fun g j d => tower_degree_parameter (g + d) j) fun g j d L => L + tower_degree_parameter (g + d) j

end bounded_height_framework.V.height_bound_roth_theorem
