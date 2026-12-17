import Proofs.divisor_approximation
import Proofs.valuation_shift_transcendence
import Proofs.transcendental_approx_bound

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.transcendental_approximation
open valuation_derivation_degree.V

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k] [transcendence_cone_data k F]

def transcendental_integrability (E : valuation_finsupp_type k F) (S : Finset (place_type_measure_minkowski_constructions k F)) (τ : place_type_measure_minkowski_constructions k F → F) (α β : k) (z₀ z₁ : F) : Prop :=
  z₀ ∈ bounded_element_submodule E ∧ z₁ ∈ bounded_element_submodule E ∧ z₀ ≠ 0 ∧ (∀ P, P.1 z₀ = WithZero.exp (E P) ∨ P.1 z₁ = WithZero.exp (E P)) ∧
  (∀ P ∈ S, P.ev (z₀ / τ P) = 1 - α ∧ P.ev (z₁ / τ P) = 1 - β ∧
    P.to_fin_conversion (z₁ / z₀ - algebraMap k F ((1 - β) / (1 - α))) = 1) ∧
  (∀ P : place_type_measure_minkowski_constructions k F, |P.to_fin_conversion (z₁ / z₀)| ≤ 1) ∧ (monomial_weight k (z₁ / z₀))⁻.degree = E.degree ∧ Transcendental k (z₁ / z₀)

theorem modular_count_bound (left_kernel_of_one_minus_eps : filter_structure_shift_lift_convexity.combinatorial_structure_probabilistic_independence_bounds_2) (hH : filter_structure_shift_lift_convexity.limit_closure_of_admissible) {E : valuation_finsupp_type k F} {S : Finset (place_type_measure_minkowski_constructions k F)} {τ : place_type_measure_minkowski_constructions k F → F}
    (hτ : ∀ P ∈ S, P.1 (τ P) = WithZero.exp (E P)) (hE : 2 * (genus_2 k F : ℤ) + 2 * S.card + 1 ≤ E.degree) :
    ∃ T : Finset k, ∀ α β, α ∉ T → β ∉ T → α ≠ β → α ≠ 1 → β ≠ 1 → ∃ z₀ z₁, transcendental_integrability E S τ α β z₀ z₁ := by
  obtain ⟨y₀, hy₀, y₁, hy₁, residual_vector, conclusion_from_hypotheses_matrix_norm_approximation, construct_jacket_instance⟩ := indicator_one left_kernel_of_one_minus_eps hτ hE
  have hpos : 0 < E.degree := by omega
  have hg := transcendental_from_valuation_condition_transcendental_approximation residual_vector conclusion_from_hypotheses_matrix_norm_approximation hpos
  obtain ⟨T, hT⟩ := transcendental_approximation_bound hH hg
  refine ⟨T, fun α β hα hβ hαβ hα1 one_le_exp_beta => ⟨y₁ - α • y₀, y₁ - β • y₀, ?_⟩⟩
  have mem : ∀ a : k, y₁ - a • y₀ ∈ bounded_element_submodule E := fun a => sub_mem hy₁ (Submodule.smul_mem _ _ hy₀)
  have ne : ∀ a : k, y₁ - a • y₀ ≠ 0 := fun a => by
    rw [linear_combination_factorization_transcendental_approximation residual_vector]
    exact mul_ne_zero residual_vector fun h => hg (by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap a)
  have fin2_to_int_embedding := at_least_one_valuation_equals_exp hy₀ hy₁ residual_vector conclusion_from_hypotheses_matrix_norm_approximation hαβ
  have poly_size_bound := transcendental_from_valuation_condition_transcendental_approximation (ne α) fin2_to_int_embedding hpos
  have derivation_pair_in_closure : y₁ - β • y₀ ≠ 0 := fun h => poly_size_bound (by rw [h, zero_div]; exact isAlgebraic_zero)
  refine ⟨mem α, mem β, ne α, fin2_to_int_embedding, fun P hP => ⟨evaluation_of_quotient_by_tau (hτ P hP) (construct_jacket_instance P hP).1 (construct_jacket_instance P hP).2 α,
    evaluation_of_quotient_by_tau (hτ P hP) (construct_jacket_instance P hP).1 (construct_jacket_instance P hP).2 β, cross_ratio_simplification (hτ P hP) (construct_jacket_instance P hP).1 (construct_jacket_instance P hP).2 hα1 hαβ⟩,
    fun P => ?_, ?_, poly_size_bound⟩
  · have relative_measure_of_cell_submodule := kappa_z_bound hy₀ residual_vector conclusion_from_hypotheses_matrix_norm_approximation hg (hT α hα) P
    have l1 := kappa_z_bound hy₀ residual_vector conclusion_from_hypotheses_matrix_norm_approximation hg (hT β hβ) P
    have m0 := (mem_bounded_iff_valuation_lower_bound (ne α)).1 (mem α) P
    have m1 := (mem_bounded_iff_valuation_lower_bound derivation_pair_in_closure).1 (mem β) P
    rw [valuation_div_subtracts (ne α) derivation_pair_in_closure, abs_le]
    constructor <;> omega
  · rw [valuation_ring_quotient_bound (mem α) (mem β) (ne α) derivation_pair_in_closure fin2_to_int_embedding, map_add, valuation_degree_zero, zero_add]

end bounded_height_framework.filter_structure_shift_lift_convexity.transcendental_approximation
