import Proofs.bounded_resolution
import Proofs.covering_density_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix

def ackermann_13 : ℕ → ℕ := ack 13
structure fast_growing_extends_ackermann (F : ℕ → ℕ) : Prop extends fast_growing_structure F where
  f_i_nonzero : ∀ R, ackermann_13 R ≤ F R
def is_constructible_curve {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) : Prop := ∃ h : exists_auxiliary_structure ackermann_13, C = h.choose.C D
theorem is_constructible_curve.filtration_matroid {D D' : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {C' : D'.galois_descent_data_approximation_admissibility} (h : is_constructible_curve C) (h' : is_constructible_curve C') : ∃ S, uniform_filtration_lift_structure ackermann_13 S ∧ S.C D = C ∧ S.C D' = C' :=
  let ⟨m, e⟩ := h; let ⟨_, e'⟩ := h'; ⟨_, m.choose_spec, e.symm, e'.symm⟩
theorem universal_constructible_structure_exists (h : exists_auxiliary_structure ackermann_13) : ∃ S, uniform_filtration_lift_structure ackermann_13 S ∧ ∀ D, is_constructible_curve (S.C D) := ⟨_, h.choose_spec, fun _ => ⟨h, rfl⟩⟩
def infimum_natural_predicate (P : ℕ → Prop) : ℕ∞ := ⨅ (R : ℕ) (_ : P R), (R : ℕ∞)
theorem infimum_predicate_le_witness {P : ℕ → Prop} {R : ℕ} (h : P R) : infimum_natural_predicate P ≤ R := iInf₂_le R h
theorem infimum_predicate_implies_P {P : ℕ → Prop} (m : ∀ a b, a ≤ b → P a → P b) {R : ℕ} (h : infimum_natural_predicate P ≤ R) : P R := by
  by_contra n
  have : ((R + 1 : ℕ) : ℕ∞) ≤ infimum_natural_predicate P := le_iInf₂ fun a p => Nat.cast_le.2 (Nat.succ_le_of_lt (lt_of_not_ge fun l => n (m _ _ l p)))
  exact absurd (Nat.cast_le.1 (this.trans h)) (Nat.not_succ_le_self R)

variable (F : ℕ → ℕ)
def simplified_uniform_bound (P : ∀ D : data_bundle_almost_complex_lattice_automorphic, D.galois_descent_data_approximation_admissibility → ℕ → ℕ → Prop) : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) M R, bounded_integral_element_bounded_integrality D R → is_constructible_curve C → OpSubgroupStructure M R → P D C M R
def existence_of_period_map : Prop := simplified_uniform_bound fun D C M R => fast_growing_bounds_algebraic.F.quaternion_structure D M (C.θ M) (F R) (taylor_determinant D.n (F R))
def divisibility_eventual_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) M, 0 < M → 3 ∣ M → ∃ b₀, ∀ b ≥ b₀, fast_growing_bounds_algebraic.F.quaternion_structure D M (C.θ M) b (taylor_determinant D.n b)
def degree_bound_or_galois : Prop := simplified_uniform_bound fun _ C _ R => bounded_truncation_existence C (F R) ∧ alternative_bound_or_subalgebra C (F R) ∧ descent_with_bound C (F R)
def function_property : Prop := simplified_uniform_bound fun D C M R => fast_growing_bounds_algebraic.F.subalgebra_existence_property D M (C.θ M) (F R)
def main_implication_statement_fast_growing_bounds_algebraic : Prop := ∀ F, fast_growing_extends_ackermann F → degree_bound_or_galois F → function_property (iterate_99 F)
def auxiliary_field_reduction : Prop := simplified_uniform_bound fun D C M R => ∃ a ≤ F R, ∃ (r : ℕ) (θ' : Fin r → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ) (ζ' : ℂ),
  C.ζ M ∈ IntermediateField.adjoin ℚ {ζ'} ∧ presentation_data_descent_data_frobenius_lifting D.L D.y₀ θ' M (F R) ζ' ∧ fast_growing_bounds_algebraic.F.structure_equiv_lift D (C.θ M) θ' ζ' a
def period_axiom : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ special_mu_set L, ∀ J' ∈ affine_set L J, (∀ Γ s c, (witt_eval2_map_commute L J Γ s → witt_eval2_map_commute L J' Γ s) ∧
  (bounded_finiteness_of_irreducible_components L J' Γ c → bounded_finiteness_of_irreducible_components L J Γ c)) ∧ ∀ M R r (θ' : Fin r → period_domain_seminorm_axiom_bundle L J' → ℂ) ζ c k, presentation_data_descent_data_frobenius_lifting L J' θ' M R ζ → height_bounded_by L J' θ' M ζ c k →
    ∃ θ : Fin r → period_domain_seminorm_axiom_bundle L J → ℂ, presentation_data_descent_data_frobenius_lifting L J θ M R ζ ∧ height_bounded_by L J θ M ζ c k
structure sufficient_hypotheses_structure : Prop where
  to_onnf_abbrev : fast_growing_extends_ackermann F ∧ ∀ R, growth_param_conditions R → F R ≤ ack 18 R
  product_height : exists_auxiliary_structure ackermann_13
  y0_in_domain_X : covering_property_fast_growing_bounds_algebraic F
  exists_decomposition : existence_of_period_map F
  cast_to_complex : function_property F
def iterated_bound_conclusion : Prop := fast_growing_bounds_algebraic.F.spec_condition_for_adjoined → fast_growing_bounds_algebraic.F.reduction_exists → period_axiom → ∀ F, sufficient_hypotheses_structure F → auxiliary_field_reduction F → reduction_axioms ∧ separation_with_field_bound
def main_proposition_implication_chain_fast_growing_bounds_algebraic : Prop := fast_growing_bounds_algebraic.F.spec_condition_for_adjoined → fast_growing_bounds_algebraic.F.reduction_exists → fast_growing_bounds_algebraic.F.function_property → fast_growing_bounds_algebraic.F.auxiliary_field_reduction → (∃ S, almost_complex_lattice_automorphic.trivial_spectrum S) → divisibility_eventual_property → growth_bound_monotonicity

end fast_growing_bounds_algebraic
