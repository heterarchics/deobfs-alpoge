module
public import Proofs.uniform_bounded_irreducible
public import Proofs.integral_span_reduced_basis
public import Proofs.separating_transcendence_section

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open NumberField IsDedekindDomain Module valuation_derivation_degree.V char_p_frobenius_coefficients

structure reduction_data_structure_linear_recurrence_and_polynomial_bounds {F : Type} [Field F] [NumberField F] (K k L : Type) [Field K] [Field k] [Field L] [Algebra F L]
    [Algebra K L] [Algebra k L] (l : HeightOneSpectrum (𝓞 F)) : Type 1 where
  kernel_of_derivation_degree_bound_rational_evaluation : Type
  reduction_type : Type
  [combined_degree_bound_root_height_bounds_3 : Field kernel_of_derivation_degree_bound_rational_evaluation]
  [h_field_inst : Field reduction_type]
  [algebra : Algebra kernel_of_derivation_degree_bound_rational_evaluation reduction_type]
  [isAlgClosed : IsAlgClosed kernel_of_derivation_degree_bound_rational_evaluation]
  [fn : transcendental_extension_class_valuation_derivation_degree kernel_of_derivation_degree_bound_rational_evaluation reduction_type]
  reduction : extension_data_valuation_ring_integral_closure k L kernel_of_derivation_degree_bound_rational_evaluation reduction_type
  liesOver : reduction.place_compatible l
  good : reduction.full_degree_preservation_over_subfield K
  coord : K
  isPrimitive : reduction.separating_element_data (algebraMap K L coord)

attribute [instance] reduction_data_structure_linear_recurrence_and_polynomial_bounds.combined_degree_bound_root_height_bounds_3 reduction_data_structure_linear_recurrence_and_polynomial_bounds.h_field_inst reduction_data_structure_linear_recurrence_and_polynomial_bounds.algebra reduction_data_structure_linear_recurrence_and_polynomial_bounds.isAlgClosed reduction_data_structure_linear_recurrence_and_polynomial_bounds.fn

def reduction_data_structure_linear_recurrence_and_polynomial_bounds.closure_system_sublattice {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L] [Algebra F K]
    [Algebra F k] [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L] [IsScalarTower F k L]
    {l : HeightOneSpectrum (𝓞 F)} (r : reduction_data_structure_linear_recurrence_and_polynomial_bounds K k L l) (x : K) (n : ℕ) : Submodule (𝓞 F) K where
  carrier := {h | r.reduction.section_membership_condition F x r.coord n h}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' := fun h h' => ⟨add_mem h.1 h'.1, by rw [add_div, map_add]; exact add_mem h.2 h'.2⟩
  smul_mem' := fun a h hh => by
    rw [← algebraMap_smul F a]
    refine ⟨Submodule.smul_mem _ _ hh.1, ?_⟩
    rw [smul_div_assoc, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact mul_mem ((r.liesOver _).2 (l.valuation_le_one a)) hh.2

structure geometric_setup_linear_recurrence_and_polynomial_bounds (g d : ℕ) : Type 1 where
  F : Type
  K : Type
  L : Type
  [h_field : Field F]
  [numberField : NumberField F]
  [error_bound_coefficient : Field K]
  [h_field_l : Field L]
  [alg_f_k : Algebra F K]
  [algebra_instance_2 : Algebra F L]
  [h_algebra : Algebra K L]
  [h_algebra_2 : Algebra (AlgebraicClosure F) L]
  [h_scalar_tower_2 : IsScalarTower F K L]
  [h_scalar_tower : IsScalarTower F (AlgebraicClosure F) L]
  [isPushout : Algebra.IsPushout F K (AlgebraicClosure F) L]
  [fn : transcendental_extension_class_valuation_derivation_degree (AlgebraicClosure F) L]
  finrank_eq : finrank ℚ F = d
  different_exponent_formula : genus_2 (AlgebraicClosure F) L = g
  x : K
  transcendental : Transcendental F x
  S : Finset (HeightOneSpectrum (𝓞 F))
  place : ∀ l ∉ S, reduction_data_structure_linear_recurrence_and_polynomial_bounds K (AlgebraicClosure F) L l

attribute [instance] geometric_setup_linear_recurrence_and_polynomial_bounds.h_field geometric_setup_linear_recurrence_and_polynomial_bounds.numberField geometric_setup_linear_recurrence_and_polynomial_bounds.error_bound_coefficient geometric_setup_linear_recurrence_and_polynomial_bounds.h_field_l geometric_setup_linear_recurrence_and_polynomial_bounds.alg_f_k geometric_setup_linear_recurrence_and_polynomial_bounds.algebra_instance_2
  geometric_setup_linear_recurrence_and_polynomial_bounds.h_algebra geometric_setup_linear_recurrence_and_polynomial_bounds.h_algebra_2 geometric_setup_linear_recurrence_and_polynomial_bounds.h_scalar_tower_2 geometric_setup_linear_recurrence_and_polynomial_bounds.h_scalar_tower geometric_setup_linear_recurrence_and_polynomial_bounds.isPushout geometric_setup_linear_recurrence_and_polynomial_bounds.fn

abbrev quadratic_in_m_t (g d : ℕ) : ℕ := (d + 1) * (7 * (g - 1))

namespace geometric_setup_linear_recurrence_and_polynomial_bounds

variable {g d : ℕ} (X : geometric_setup_linear_recurrence_and_polynomial_bounds g d)

abbrev convex_closure : Type := AlgebraicClosure X.F

abbrev core_K_indexed (n : ℕ) : Submodule X.F X.K := degree_submodule X.F X.convex_closure X.L X.x n

abbrev closure_system_sublattice (l : HeightOneSpectrum (𝓞 X.F)) (hl : l ∉ X.S) (n : ℕ) : Submodule (𝓞 X.F) X.K :=
  (X.place l hl).closure_system_sublattice X.x n

abbrev size : ℝ := conductor_bound X.F X.S

def coprime_to_exceptional_primes (c : ℕ) : Prop := ∀ l ∉ X.S, ∀ i : ℕ, 0 < i → i ≤ c → (i : 𝓞 X.F) ∉ l.asIdeal

structure bounded_generation_structure (J : ℝ) (e : Fin (quadratic_in_m_t g d) → X.K) : Prop where
  span_eq : Submodule.span X.F (Set.range e) = X.core_K_indexed 4
  bounded_gen_prop : bounded_generation_property X.F (8 * g - 8) e J

structure generating_condition_with_local (J : ℝ) (e : Fin (quadratic_in_m_t g d) → X.K) : Prop extends X.bounded_generation_structure J e where
  integral_span_eq : ∀ l (hl : l ∉ X.S), integral_span_submodule l e = X.closure_system_sublattice l hl 4

def ring_integrality_and_unit_existence (B : ℝ) : Prop :=
  ∃ (Λ Λ' : Submodule (𝓞 X.F) X.K) (N N' : InfinitePlace X.F → X.K → ℝ) (n' : ℕ)
    (f : Fin (7 * (g - 1)) → X.K) (lam : Fin (7 * (g - 1)) → ℝ) (f' : Fin n' → X.K) (h_poly_witness : Fin n' → ℝ),
    reduced_basis_structure (X.core_K_indexed 4) Λ N (Real.exp B) f lam ∧
    reduced_basis_structure (X.core_K_indexed (4 * (8 * g - 8))) Λ' N' (Real.exp B) f' h_poly_witness ∧
    (∀ l (hl : l ∉ X.S), Λ ≤ X.closure_system_sublattice l hl 4 ∧
      ∀ s ∈ X.closure_system_sublattice l hl 4, ∃ a : 𝓞 X.F, a ∉ l.asIdeal ∧ a • s ∈ Λ) ∧
    (∀ s : Fin (8 * g - 8) → X.K, (∀ i, s i ∈ Λ) → ∏ i, s i ∈ Λ') ∧
    (∀ v, ∀ s ∈ X.core_K_indexed 4, 0 ≤ N v s) ∧
    (∀ v (s : Fin (8 * g - 8) → X.K), (∀ i, s i ∈ X.core_K_indexed 4) → N' v (∏ i, s i) ≤ Real.exp B * ∏ i, N v (s i)) ∧
    (∀ a, lam a ≤ Real.exp B) ∧ ∀ a, Real.exp (-B) ≤ h_poly_witness a

end geometric_setup_linear_recurrence_and_polynomial_bounds

def filtration_height_bounds : Prop :=
  ∀ g d : ℕ, 2 ≤ g → ∀ δ > (0 : ℝ), ∃ c : ℕ, ∃ ρ > (0 : ℝ), ∀ X : geometric_setup_linear_recurrence_and_polynomial_bounds g d, X.coprime_to_exceptional_primes c →
    ∀ (J : ℝ) (e : Fin (quadratic_in_m_t g d) → X.K), X.generating_condition_with_local J e → X.size ≤ ρ * J → X.ring_integrality_and_unit_existence (δ * J)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
