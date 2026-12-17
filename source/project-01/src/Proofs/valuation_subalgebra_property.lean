import Proofs.valuation_ring_ideals
import Proofs.diophantine_implication_chains

noncomputable section

open MvPolynomial derivation_frame_existence ideal_saturation_main_theorems.bounded_degree_ideal_equigenericity ideal_saturation_main_theorems.effective_ideal_finiteness ideal_saturation_main_theorems.valuation_ring_ideal_equivalence transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J

namespace ideal_saturation_main_theorems.G

def valuation_bound_def {K R : Type} [Field K] [Field R] [Algebra K R] (B : Subalgebra K R) (O : ValuationSubring R) : Prop :=
  ∀ a ∈ B, a ∈ O ∧ (O.valuation a = 1 → a⁻¹ ∈ B)

def adapted_step_submodule_bounds : Prop := ∀ (N : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (x : Fin N → R) (O : ValuationSubring R),
  x ≠ 0 → Over K O → ∃ B : Subalgebra K R, (B : Set R) = modular_action_structure K x O ∧ valuation_bound_def B O ∧
    (∃ l, x l ≠ 0 ∧ ∀ j, x j / x l ∈ O) ∧ ∀ l, x l ≠ 0 → ((∀ j, x j / x l ∈ O) → ∀ j, x j / x l ∈ B) ∧
      ∀ B' : Subalgebra K R, valuation_bound_def B' O → (∀ j, x j / x l ∈ B') → B ≤ B'

def homogeneous_ideal_vanishing_condition {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] (n : ℕ) (x : Fin N → R) : Prop :=
  ∃ (d : ℕ) (I : Ideal (exponential_map_posdef N K)), good_ideal_structure_2.good_ideal_structure n I ∧ (∀ f, f ∈ I ↔ truncation_cone_approximation (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    good_point_bounded_degree_ideal_equigenericity I x

def smooth_frame_structure {N n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] (x : Fin N → R) (D : Fin n → Derivation K R R)
    (O : ValuationSubring R) (u : Fin n → R) : Prop := (∀ j, u j ∈ modular_action_structure K x O) ∧ wronskian_2x2 D u ≠ 0 ∧
  ∀ u' : Fin n → R, (∀ j, u' j ∈ modular_action_structure K x O) → O.valuation (wronskian_2x2 D u') ≤ O.valuation (wronskian_2x2 D u)

def universal_implication_scheme (Q : ∀ (N n : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (_ : Fin N → R) (_ : Fin n → Derivation K R R)
    (_ : ValuationSubring R), Prop) : Prop := ∀ (N n : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R]
  (x : Fin N → R) (z : Fin n → R) D (O : ValuationSubring R), homogeneous_ideal_vanishing_condition (K := K) n x → derivation_approximation_framework.tangent_space_structure z D → Over K O → Q N n K R x D O

def integral_closure_and_intersection_property : Prop := universal_implication_scheme fun _ _ K R _ _ _ x D O => (∃ u, smooth_frame_structure x D O u ∧
  ∀ m g, GT.analytic_extension_into_cone D m g → g / wronskian_2x2 D u ^ m ∈ modular_action_structure K x O) ∧
    ∀ a : R, (∀ O' : ValuationSubring R, modular_action_structure K x O ⊆ O' → a ∈ O') → a ∈ modular_action_structure K x O

def valuation_monotonicity_property : Prop := universal_implication_scheme fun _ n K R _ _ _ x D O => ∀ (N' r : ℕ) (x' : Fin N' → R) (ψ : Fin r → R) u u',
  transcendence_basis_derivations_condition K n x' ψ → smooth_frame_structure x D O u → (∀ j, u' j ∈ modular_action_structure K x' O) → O.valuation (wronskian_2x2 D u') ≤ O.valuation (wronskian_2x2 D u)

def valuation_ring_inclusion_valuation_subalgebra_implications : Prop := ∀ (N n r r' : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (x x' : Fin N → R)
  (ψ : Fin r → R) (ψ' : Fin r' → R), homogeneous_ideal_vanishing_condition (K := K) n x → homogeneous_ideal_vanishing_condition (K := K) n x' → transcendence_basis_derivations_condition K n x ψ → transcendence_basis_derivations_condition K n x' ψ' →
  equivalent_valuation_sets K x' ψ' → ∀ O, Over K O → modular_action_structure K x' O ⊆ modular_action_structure K x O

def valuation_strict_inequality_two_elements : Prop := ∀ (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (O : ValuationSubring R)
  (z w u : Fin 2 → R) (D : Fin 2 → Derivation K R R), derivation_approximation_framework.tangent_space_structure z D → derivation_approximation_framework.transcendence_basis_special_element K O w 0 → derivation_approximation_framework.proper_analytic_action_data O (w 0) →
  (∀ j, u j ∈ O ∧ ∃ P : Polynomial K, P ≠ 0 ∧ O.valuation (Polynomial.aeval (u j) P) < 1) →
    O.valuation (wronskian_2x2 D u) < O.valuation (wronskian_2x2 D w)

def integral_element_membership_valuation_subalgebra_implications : Prop := ∀ (N : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (B : Subalgebra K R) [IsFractionRing B R]
  (O : ValuationSubring R) (y : Fin N → R), valuation_bound_def B O → (∀ a : R, (∀ O' : ValuationSubring R, (B : Set R) ⊆ O' → a ∈ O') →
    a ∈ B) → (∀ j, y j ∈ O) → (∀ O' : ValuationSubring R, valuation_bound_def B O' → (∀ j, y j ∈ O') → ∀ j, ∃ P : Polynomial B,
      P.Monic ∧ O'.valuation (Polynomial.aeval (y j) P) < 1) → ∀ j, y j ∈ B

def valuation_ring_inclusion_dim2 : Prop := ∀ (N r : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (x x' : Fin N → R)
  (ψ' : Fin r → R), homogeneous_ideal_vanishing_condition (K := K) 2 x → homogeneous_ideal_vanishing_condition (K := K) 2 x' → transcendence_basis_derivations_condition K 2 x' ψ' →
    ∀ O, Over K O → modular_action_structure K x' O ⊆ modular_action_structure K x O

def ideal_property_implication : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (exponential_map_posdef N K)),
  ideal_property_n_d n d I → well_behaved_ideal_effective_ideal_finiteness n d I

def finite_ideal_selection : Prop := ∀ (N : ℕ) (K : Type) [Field K] (𝓘 : Set (Ideal (exponential_map_posdef N K))) (T : Finset (Ideal (exponential_map_posdef N K))),
  (∀ I ∈ 𝓘, ∃ J ∈ T, equigeneric_ideals K I J) → ∃ T' : Finset (Ideal (exponential_map_posdef N K)), T'.card ≤ T.card ∧ ∀ I ∈ 𝓘, ∃ J ∈ T', J ∈ 𝓘 ∧
    ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x x' : Fin N → R), good_point_bounded_degree_ideal_equigenericity I x ∧ good_point_bounded_degree_ideal_equigenericity J x'

structure extended_hypothesis_structure : Prop extends D.extended_hypotheses_bundle where
  witt_vector_polynomial_construction : derivation_duality_property
  bounded_degree_growth : bounded_degree_growth_ideal_saturation_main_theorems

structure main_theorem_package : Prop where
  to_skeleton : extended_hypothesis_structure → adapted_step_submodule_bounds
  chartAt : extended_hypothesis_structure → adapted_step_submodule_bounds → integral_closure_and_intersection_property
  valuation_monotone : extended_hypothesis_structure → adapted_step_submodule_bounds → integral_closure_and_intersection_property → valuation_monotonicity_property
  main_implication_21 : extended_hypothesis_structure → adapted_step_submodule_bounds → integral_closure_and_intersection_property → valuation_monotonicity_property → valuation_ring_inclusion_valuation_subalgebra_implications
  valuation_tools : extended_hypothesis_structure → valuation_strict_inequality_two_elements
  integral_membership : extended_hypothesis_structure → integral_element_membership_valuation_subalgebra_implications
  valuation_ring_inclusion : extended_hypothesis_structure → adapted_step_submodule_bounds → integral_closure_and_intersection_property → valuation_monotonicity_property → valuation_strict_inequality_two_elements → integral_element_membership_valuation_subalgebra_implications → valuation_ring_inclusion_dim2
  inter_implication_j : extended_hypothesis_structure → adapted_step_submodule_bounds → ideal_property_implication
  pick : extended_hypothesis_structure → finite_ideal_selection
  inst : extended_hypothesis_structure → adapted_step_submodule_bounds → integral_closure_and_intersection_property → valuation_ring_ideal_equivalence.height_spectrum_approximation_condition

theorem ideal_equivalence_from_properties (a : valuation_ring_inclusion_valuation_subalgebra_implications) (s : valuation_ring_inclusion_dim2) (g : ideal_property_implication) {N n d : ℕ} {K : Type} [Field K] [CharZero K] :
    (∀ I : Ideal (exponential_map_posdef N K), is_special_submodule n d I → well_behaved_ideal_effective_ideal_finiteness n d I) ∧ ∀ (I J : Ideal (exponential_map_posdef N K)) (R : Type) [Field R] [Algebra K R]
      (x x' : Fin N → R), is_special_submodule n d I → is_special_submodule n d J → good_point_bounded_degree_ideal_equigenericity I x → good_point_bounded_degree_ideal_equigenericity J x' → equivalent_valuation_sets K x x' := by
  have gen : ∀ I : Ideal (exponential_map_posdef N K), is_special_submodule n d I → well_behaved_ideal_effective_ideal_finiteness n d I := fun I h => h.elim (g N n d K I) fun h => h.1 ▸ h.2.1
  have fr : ∀ (I : Ideal (exponential_map_posdef N K)) (R : Type) [Field R] [Algebra K R] (x : Fin N → R), is_special_submodule n d I → good_point_bounded_degree_ideal_equigenericity I x →
      ∃ (r : ℕ) (ψ : Fin r → R), transcendence_basis_derivations_condition K n x ψ := fun I R _ _ x h f =>
    h.elim (fun h => (h.2.2 R x f).imp fun _ => Exists.imp fun _ k => k.1) fun h => h.1 ▸ h.2.2 R x f
  have le : ∀ (I J : Ideal (exponential_map_posdef N K)) (R : Type) [Field R] [Algebra K R] (x x' : Fin N → R), is_special_submodule n d I → is_special_submodule n d J →
      good_point_bounded_degree_ideal_equigenericity I x → good_point_bounded_degree_ideal_equigenericity J x' → ∀ O, Over K O → modular_action_structure K x' O ⊆ modular_action_structure K x O := by
    intro I J R _ _ x x' h h' f f'
    have v : homogeneous_ideal_vanishing_condition (K := K) n x := ⟨d, I, (gen I h).1, (gen I h).2.1, f⟩
    have v' : homogeneous_ideal_vanishing_condition (K := K) n x' := ⟨d, J, (gen J h').1, (gen J h').2.1, f'⟩
    obtain ⟨r, ψ, k⟩ := fr I R x h f
    rcases h' with h' | ⟨rfl, h'⟩
    · obtain ⟨r', ψ', k', e⟩ := h'.2.2 R x' f'
      exact a N n r r' K R x x' ψ ψ' v v' k k' e
    · obtain ⟨r', ψ', k'⟩ := h'.2 R x' f'
      exact s N r' K R x x' ψ' v v' k'
  exact ⟨gen, fun I J R _ _ x x' h h' f f' O o => (le J I R x' x h' h f' f O o).antisymm (le I J R x x' h h' f f' O o)⟩

theorem main_composite_bound (o : extended_hypothesis_structure) (q : main_theorem_package) : (effective_ideal_finiteness.effective_bounded_finiteness → noetherian_fiberwise_analysis) ∧ (finite_bertini_kolmogorov_classification_2.effective_bounded_finiteness → bounded_generation) := by
  have h_q_apply_11 := q.to_skeleton o
  have h_chart_at := q.chartAt o h_q_apply_11
  have h_q_apply_17 := q.valuation_monotone o h_q_apply_11 h_chart_at
  have h_q_pullback := q.main_implication_21 o h_q_apply_11 h_chart_at h_q_apply_17
  have q_apply_4 := q.valuation_tools o
  have q_o := q.integral_membership o
  have h_quotient := q.valuation_ring_inclusion o h_q_apply_11 h_chart_at h_q_apply_17 q_apply_4 q_o
  have h_q_2 := q.inter_implication_j o h_q_apply_11
  have q_pick := q.pick o
  refine ⟨Exists.imp fun G t => ⟨t.1, fun N n d K _ _ S => ?_⟩, fun t N n d K _ _ T fg => ?_⟩
  all_goals obtain ⟨gen, iso⟩ := ideal_equivalence_from_properties h_q_pullback h_quotient h_q_2 (N := N) (n := n) (d := d) (K := K)
  · obtain ⟨T, c, h⟩ := (t.2 N n d K S _ rfl).2
    obtain ⟨T', c', h'⟩ := q_pick N K {I | is_special_submodule n d I ∧ generic_position_outside_finite_set n S I} T fun I k => h I (gen I k.1) k.2
    refine ⟨T', (Nat.cast_le.2 c').trans c, fun I a b => ?_⟩
    obtain ⟨J, m, k, R, _, _, x, x', f, f'⟩ := h' I ⟨a, b⟩
    exact ⟨J, m, R, _, _, x, x', f, f', iso I J R x x' a k.1 f f'⟩
  · obtain ⟨s, h⟩ := t N n d K T fg
    obtain ⟨T', -, h'⟩ := q_pick N K {I | is_special_submodule n d I ∧ ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) →
      good_ideal_structure_2.good_ideal_up_to_gal n O I} s fun I k => h I ⟨(gen I k.1).1, (gen I k.1).2.1, (gen I k.1).2.2, k.2⟩
    refine ⟨T', fun I a b => ?_⟩
    obtain ⟨J, m, k, R, _, _, x, x', f, f'⟩ := h' I ⟨a, b⟩
    exact ⟨J, m, R, _, _, x, x', f, f', iso I J R x x' a k.1 f f'⟩

end ideal_saturation_main_theorems.G
