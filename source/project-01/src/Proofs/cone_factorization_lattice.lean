import Proofs.height_bound_matrix
import Proofs.lattice_basis_function
import Proofs.equivariant_height_growth

namespace matrix_quadratic_forms_2.height_approximation_main.dual_height_comparison

open ring_automorphism_lifting.K Matrix

open private compact_span_of_eigenfunctions from Proofs.height_bound_matrix
open private theta_two_differentiable from Proofs.lattice_basis_function

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem lattice_function_property_transfer (X : shimura_data_matrix_quadratic_forms g k Γ) {q : ℕ} {F : V (Fin g) → ℂ}
    (h : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F) : matrix_quadratic_forms_2.periodic_eigenform_structure k X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  have mem : ((fun i => (l.1 i : ℚ)), fun i => (l.2 i : ℚ)) ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 (Fin g) := by
    simp only [vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const,
      AddSubgroup.mem_zmultiples_iff]
    exact ⟨fun i => ⟨l.1 i, by simp⟩, fun i => ⟨l.2 i, by simp⟩⟩
  convert h.2 _ (X.exponent _ mem) using 2
  ext i <;> simp [vanishing_ideal_cone_geometry.replace_form, lattice_span]

private theorem matrix_cone_construction_at_squared_level {Ω : Matrix (Fin g) (Fin g) ℂ} {N M : ℕ} (sym_implies : symmetric_positive_definite_imaginary Ω) (hN : Even N)
    (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) : matrix_quadratic_forms_2.periodic_eigenform_structure M Ω (N ^ 2) fun a => to_int_finsupp N Ω a b := by
  refine ⟨⟨fun z => discrete_gaussian_lattice N Ω z b, differentiable_pi.1 (theta_two_differentiable sym_implies N) b, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · beta_reduce
    rw [congrFun (sym_implies.gaussian_power_formula N a) b, Pi.smul_apply, smul_eq_mul]
    push_cast
    rfl
  · have e1 : (M : ℝ) • lattice_span l = lattice_span ((M : ℤ) • l) := by
      ext i <;> simp [lattice_span]
    rw [sqrt_eight_lambda_eta, e1, congrFun (sym_implies.gaussian_even_power_shift hN a _) b, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← approximation_hypotheses_valuation_definitions.ex_additive_law,
      sym_antisymmetric_complex_exponential_fundamentals]
    push_cast
    rw [show ((N : ℂ) ^ 2 * -(sym a (lattice_span ((M : ℤ) • l)) : ℂ) + (N : ℂ) ^ 2 * (sym a (lattice_span ((M : ℤ) • l)) : ℂ)) = 0 by
      ring, approximation_hypotheses_valuation_definitions.ex_zero, one_mul]

theorem cone_factorization {Ω : Matrix (Fin g) (Fin g) ℂ} {ι : Type} [Fintype ι] {N M : ℕ} (sym_implies : symmetric_positive_definite_imaginary Ω) (hN : Even N)
    (N₀ : N ≠ 0) (M₀ : M ≠ 0) {P : ι → V (Fin g) → ℂ} (hP : ∀ l, matrix_quadratic_forms_2.periodic_eigenform_structure M Ω (N ^ 2) (P l)) :
    ∃ φ : (Fin g → ℂ) → ι ⊕ extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → ℂ, Cone Set.univ φ ∧
      ∀ a, ∃ e : ℂ, e ≠ 0 ∧ ∀ l, P l a = e * φ (affine_transform Ω a) (.inl l) := by
  obtain ⟨R, hR⟩ := sym_implies.lift_equiv_from_images
  have E := module_property_of_basis_function sym_implies hN N₀
  choose f hf e using fun l => (hP l).c_prime_is_valid
  let φ : (Fin g → ℂ) → ι ⊕ extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → ℂ := fun z => Sum.elim (f · z) (discrete_gaussian_lattice N Ω z)
  have fac (l a) : P l a = ex ((N : ℂ) ^ 2 * (cast_to_complex a.1 ⬝ᵥ affine_transform Ω a)) * φ (affine_transform Ω a) (.inl l) := by
    rw [e]
    push_cast
    rfl
  let ψ : ι ⊕ extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → V (Fin g) → ℂ := fun j a => Sum.elim (P · a) (to_int_finsupp N Ω a) j
  have value (a) : (ψ · a) = ex ((N : ℂ) ^ 2 * (cast_to_complex a.1 ⬝ᵥ affine_transform Ω a)) • φ (R a) := funext fun j => by
    rw [hR]
    cases j with
    | inl l => exact fac l a
    | inr b => exact congrFun (sym_implies.gaussian_power_formula N a) b
  have h_diff : Differentiable ℂ φ := differentiable_pi.2 fun j => by
    cases j with
    | inl l => exact hf l
    | inr b => exact differentiable_pi.1 E.differentiable b
  let W : (ι ⊕ extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → ℂ) →L[ℂ] (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → ℂ) :=
    ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (.inr b)
  have comp : discrete_gaussian_lattice N Ω = W ∘ φ := rfl
  have compact : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ z ∈ Set.univ, ∃ w ∈ C, ∃ c : ℂ, φ z = c • φ w := by
    have hψ (j) : matrix_quadratic_forms_2.periodic_eigenform_structure M Ω (N ^ 2) (ψ j) := by
      cases j with
      | inl l => exact hP l
      | inr b => exact matrix_cone_construction_at_squared_level sym_implies hN b
    obtain ⟨C, hC, cover⟩ := compact_span_of_eigenfunctions sym_implies E M₀ hψ
    refine ⟨_, hC.image R.continuous, Set.subset_univ _, fun z _ => ?_⟩
    obtain ⟨x, rfl⟩ := R.surjective z
    obtain ⟨a, ha, c, hc⟩ := cover x
    rw [value, value, ← eq_inv_smul_iff₀ (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _), smul_smul, smul_smul] at hc
    exact ⟨_, ⟨a, ha, rfl⟩, _, hc⟩
  refine ⟨φ, ⟨isOpen_univ, isPreconnected_univ, analytic_on_nhd_of_differentiable isOpen_univ h_diff.differentiableOn,
    fun z _ o => E.ne_zero z (by rw [comp, Function.comp_apply, o, map_zero]), compact,
    fun z _ t c ht => E.fderiv_condition z t c (by
      rw [comp, (W.hasFDerivAt.comp z (h_diff z).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, ht, map_smul,
        Function.comp_apply])⟩, fun a => ⟨_, approximation_hypotheses_valuation_definitions.exp_complex_nonzero _, fun l => fac l a⟩⟩

end matrix_quadratic_forms_2.height_approximation_main.dual_height_comparison
