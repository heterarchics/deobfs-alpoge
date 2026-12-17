import Proofs.bounded_resolution
import Proofs.covering_density_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.flatness_data Matrix

def ackermann_13 : ℕ → ℕ := ack 13
structure fast_growing_extends_ackermann (F : ℕ → ℕ) : Prop extends graded_submodule_family F where
  pair_zero_eq_eq : ∀ R, ackermann_13 R ≤ F R
def is_constructible_curve {D : flatness_data} (C : D.galois_descent_data_approximation_admissibility) : Prop := ∃ h : exists_auxiliary_structure ackermann_13, C = h.choose.C D
theorem is_constructible_curve.main_result {D D' : flatness_data} {C : D.galois_descent_data_approximation_admissibility} {C' : D'.galois_descent_data_approximation_admissibility} (h : is_constructible_curve C) (h' : is_constructible_curve C') : ∃ S, uniform_filtration_lift_structure ackermann_13 S ∧ S.C D = C ∧ S.C D' = C' :=
  let ⟨m, e⟩ := h; let ⟨_, e'⟩ := h'; ⟨_, m.choose_spec, e.symm, e'.symm⟩
theorem universal_constructible_structure_exists (h : exists_auxiliary_structure ackermann_13) : ∃ S, uniform_filtration_lift_structure ackermann_13 S ∧ ∀ D, is_constructible_curve (S.C D) := ⟨_, h.choose_spec, fun _ => ⟨h, rfl⟩⟩
def infimum_natural_predicate (P : ℕ → Prop) : ℕ∞ := ⨅ (R : ℕ) (_ : P R), (R : ℕ∞)
theorem infimum_predicate_le_witness {P : ℕ → Prop} {R : ℕ} (h : P R) : infimum_natural_predicate P ≤ R := iInf₂_le R h
theorem infimum_predicate_implies_P {P : ℕ → Prop} (m : ∀ a b, a ≤ b → P a → P b) {R : ℕ} (h : infimum_natural_predicate P ≤ R) : P R := by
  by_contra n
  have : ((R + 1 : ℕ) : ℕ∞) ≤ infimum_natural_predicate P := le_iInf₂ fun a p => Nat.cast_le.2 (Nat.succ_le_of_lt (lt_of_not_ge fun l => n (m _ _ l p)))
  exact absurd (Nat.cast_le.1 (this.trans h)) (Nat.not_succ_le_self R)

variable (F : ℕ → ℕ)
def induction_on_iteration_data (P : ∀ D : flatness_data, D.galois_descent_data_approximation_admissibility → ℕ → ℕ → Prop) : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility) M R, construction_data_foundations D R → is_constructible_curve C → growth_parameters M R → P D C M R
def existence_of_specialization_main : Prop := induction_on_iteration_data fun D C M R => fast_growing_bounds_algebraic.F.enriched_data D M (C.θ M) (F R) (wronskian_divisibility_by_gcd D.n (F R))
def divisibility_eventual_property : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility) M, 0 < M → 3 ∣ M → ∃ b₀, ∀ b ≥ b₀, fast_growing_bounds_algebraic.F.enriched_data D M (C.θ M) b (wronskian_divisibility_by_gcd D.n b)
def bounded_solution_property_number_theoretic_transfer : Prop := induction_on_iteration_data fun _ C _ R => bounded_truncation_existence C (F R) ∧ alternative_bound_or_subalgebra C (F R) ∧ descent_with_bound C (F R)
def function_property : Prop := induction_on_iteration_data fun D C M R => fast_growing_bounds_algebraic.F.subalgebra_existence_property D M (C.θ M) (F R)
def main_implication_statement_fast_growing_bounds_algebraic : Prop := ∀ F, fast_growing_extends_ackermann F → bounded_solution_property_number_theoretic_transfer F → function_property (iterate_99 F)
def base_iteration_existence : Prop := induction_on_iteration_data fun D C M R => ∃ a ≤ F R, ∃ (r : ℕ) (θ' : Fin r → dual_basis_structure_galois_valuation_descent D.L D.y₀ → ℂ) (ζ' : ℂ),
  C.ζ M ∈ IntermediateField.adjoin ℚ {ζ'} ∧ cone_data_transcendence_cone_existence D.L D.y₀ θ' M (F R) ζ' ∧ fast_growing_bounds_algebraic.F.compatible_norm_map_structure D (C.θ M) θ' ζ' a
def jacobian_transfer_property : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ matrix_factorization_consequence L, ∀ J' ∈ affine_set L J, (∀ Γ s c, (witt_eval2_map_commute L J Γ s → witt_eval2_map_commute L J' Γ s) ∧
  (bounded_finiteness_property_approximation_growth_bounds L J' Γ c → bounded_finiteness_property_approximation_growth_bounds L J Γ c)) ∧ ∀ M R r (θ' : Fin r → dual_basis_structure_galois_valuation_descent L J' → ℂ) ζ c k, cone_data_transcendence_cone_existence L J' θ' M R ζ → height_bounded_by L J' θ' M ζ c k →
    ∃ θ : Fin r → dual_basis_structure_galois_valuation_descent L J → ℂ, cone_data_transcendence_cone_existence L J θ M R ζ ∧ height_bounded_by L J θ M ζ c k
structure sufficient_hypotheses_structure : Prop where
  subring_of_pairs : fast_growing_extends_ackermann F ∧ ∀ R, growth_param_conditions R → F R ≤ ack 18 R
  ex_mem_degree_sum : exists_auxiliary_structure ackermann_13
  residual_vector : covering_property_fast_growing_bounds_algebraic F
  lifted_data : existence_of_specialization_main F
  cast_to_complex : function_property F
def main_conclusion_statement_fast_growing_bounds_algebraic : Prop := fast_growing_bounds_algebraic.F.spec_condition_for_adjoined → fast_growing_bounds_algebraic.F.reduction_exists → jacobian_transfer_property → ∀ F, sufficient_hypotheses_structure F → base_iteration_existence F → reduction_axioms ∧ existence_of_good_parameters_fast_growing_bounds_algebraic
def main_proposition_implication_chain_fast_growing_bounds_algebraic : Prop := fast_growing_bounds_algebraic.F.spec_condition_for_adjoined → fast_growing_bounds_algebraic.F.reduction_exists → fast_growing_bounds_algebraic.F.function_property → fast_growing_bounds_algebraic.F.base_iteration_existence → (∃ S, almost_complex_lattice_automorphic.trivial_spectrum S) → divisibility_eventual_property → solution_encoding_type

end fast_growing_bounds_algebraic
