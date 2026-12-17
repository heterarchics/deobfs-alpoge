import Proofs.galois_valuation_approximation
import Proofs.adic_lift_axioms

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
open Matrix Polynomial data_bundle_almost_complex_lattice_automorphic
open frobenius_lift_framework (rule_entry map_int_to_rat Eqv OpSubgroupStructure dvd_map)
open uniform_diophantine_structural_data (good_function_structure_probabilistic_independence_bounds theta_function_properties_trace_identities_and_valuation_bounds)
open diophantine_valuation_approximation (has_relatively_compact_range)
open Top (filtration_structure_filtration_weight_decomposition)
open filtration_structure_module_map_teichmuller_2 (is_maximal_toroidal_subalgebra is_toroidal_homomorphism)

variable (D : data_bundle_almost_complex_lattice_automorphic)
def good_element_structure_valuation_integral_closure_convergence (𝔱 : nat_le_mul_class D.n) (δ₀ : sq_matrix D.n ℚ) : Prop := is_toroidal_homomorphism D 𝔱 δ₀ ∧ (∀ a, δ₀ *ᵥ a = a → a ∈ 𝔱) ∧ (minpoly ℚ δ₀).Separable ∧
  D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱
variable {D}
def uniqueness_via_bilinear_form : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) 𝔱 x, is_maximal_toroidal_subalgebra D 𝔱 x → ∃ δ₀, good_element_structure_valuation_integral_closure_convergence D 𝔱 δ₀ ∧ (∀ δ, is_toroidal_homomorphism D 𝔱 δ → ∃ P : ℚ[X], δ = aeval δ₀ P) ∧
  ∃ P : ℂ[X], D.embed_right_real x = aeval (matrix_degree_bounded.le_pow_base_bound δ₀) P
def unit_eigenvalue_condition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic), ∀ x ∈ D.X, ∀ δ, (∀ a, δ * ad D.L ℚ a = ad D.L ℚ (δ *ᵥ a) * δ) → δ.det ≠ 0 → map_to_real_x δ *ᵥ x = x →
  D.matroid_isomorphism D δ ∧ (minpoly ℚ δ).Separable ∧ (∀ b ∈ scaling_factor_existence δ, ‖b‖ = 1) ∧ ∀ P, multiplicative_nonvanishing_on_set (scaling_factor_existence δ) P → D.matroid_isomorphism D (aeval δ P) ∧
    ∀ a, δ *ᵥ a = a → aeval δ P *ᵥ a = a
def exists_torsion_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) k y, C.monotone_predicate_le k y → ∀ M, 0 < M → (∀ σ u u', C.is_Galois_equivariant_pair σ y y u → C.is_Galois_equivariant_pair σ y y u' →
  congruent_mod_n M (u M) (u' M)) ∧ ∃ E : filtration_structure_filtration_weight_decomposition, FiniteDimensional ℚ E ∧ ∀ σ u, stabilizer_of_coloring E σ → C.is_Galois_equivariant_pair σ y y u → congruent_mod_n M (u M) 1
def base_data_existence_prop : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility), (∀ k y, C.monotone_predicate_le k y → ∃ N, 0 < N ∧ ∀ p (v : rule_entry p), ¬ p ∣ N → One v k → good_function_structure_probabilistic_independence_bounds C v y) ∧
  ∀ x, D.matrix_entrywise_bounded_analytic x → ∃ k, C.monotone_predicate_le k x ∧ ∀ τ u, τ (C.ζ 3) = C.ζ 3 → C.is_Galois_equivariant_pair τ x x u → stabilizer_of_coloring k τ
def weight_vector_transfer : Prop := ∀ (n l : ℕ) (H : frobenius_lift_framework.graded_structure n l) (μ : Fin l → ℤ) (F : Type) [Field F] (σ : F →+* F) (G c : sq_matrix n F)
  (s : ℤ → Finset F), (∀ i, ∀ a ∈ s i, σ a = a ∧ ∀ j, a ∈ s j → j = i) → filtration_structure_module_map_teichmuller_2.strict_weight_vanishing H μ c → filtration_structure_module_map_teichmuller_2.commutes_with_all_tovs σ G G c →
  (∀ i j, H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ → aeval c (∏ a ∈ s (H.wt i ⬝ᵥ μ), (Polynomial.X - Polynomial.C a)) i j = 0) → filtration_structure_module_map_teichmuller_2.strict_weight_vanishing H μ G
section
variable {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] (e : filtration_structure_module_map_teichmuller_2.p_adic_data_structure D C p)
def structure_morphism (x : vec_2 D.n ℝ) (δ₀ : sq_matrix D.n ℚ) : Prop := matrix_degree_bounded.has_good_index e.w C x ∧ (∃ d, d.Coprime p ∧ matrix_degree_bounded.multiplier_structure D D d δ₀) ∧ matrix_degree_bounded.transpose_2 δ₀ x = x ∧
  ∃ wt : ℂ → ℤ, (∀ z b, matrix_degree_bounded.le_pow_base_bound δ₀ *ᵥ z = b • z → ad D.L ℂ (Complex.I • unit_conjugate x) *ᵥ z = (wt b : ℂ) • z) ∧
    ∀ b ∈ scaling_factor_existence δ₀, (∀ ε : ℝ, 0 < ε → ∃ q : ℚ, e.v.ν (b - q) < ε) ∧ ∀ b' ∈ scaling_factor_existence δ₀, e.v.ν (b - b') < 1 → wt b = wt b'
def near_frobenius_condition (x : vec_2 D.n ℝ) : Prop := ∀ x' u, C.is_Galois_equivariant_pair e.v.σ x x' u → ∃ α, (∃ j, matrix_degree_bounded.multiplier_structure D D (p ^ j) α) ∧ matrix_degree_bounded.transpose_2 α x = x' ∧
  (∀ M, 0 < M → M.Coprime p → Eqv p M α (map_int_to_rat (u M))) ∧ ∀ d β, Nat.Coprime d p → matrix_degree_bounded.multiplier_structure D D d β → matrix_degree_bounded.transpose_2 β x' = x →
    ∀ (z : vec_2 D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 → ad D.L ℂ (Complex.I • unit_conjugate x) *ᵥ z = (k : ℂ) • z → matrix_degree_bounded.le_pow_base_bound (β * α) *ᵥ z = a • z →
      e.v.ν a = e.v.ν p ^ k
end
def unit_lifting_property_galois_descent_and_valuation_bounds : Prop := filtration_structure_module_map_teichmuller_2.uniformly_eventually_holds_p_adic_valuation_galois_2 fun e _ => ∀ M, ∀ a ∈ e.𝒜 M, ∀ (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R),
  IsUnit (x (Matrix.of fun i j => a.d i (f j)).det) → (∀ j, x (f j) ∈ e.ι.range) → ∃ ξ : a.R →+* e.W, e.ι.comp ξ = x
def good_point_implies_valuation : Prop := filtration_structure_module_map_teichmuller_2.uniformly_eventually_holds_p_adic_valuation_galois_2 fun e _ => ∀ x δ₀, structure_morphism e x δ₀ → near_frobenius_condition e x
def main_theorem_hypotheses_galois_descent_and_valuation_bounds : Prop := filtration_structure_module_map_teichmuller_2.lift_uniqueness_condition → filtration_structure_module_map_teichmuller_2.loc_global_hypotheses → unit_lifting_property_galois_descent_and_valuation_bounds
def main_hypotheses_bundle_prop : Prop := F.theta_abelian_variety_heights → F.main_rank_bound → transfer_structure_congruence.galois_analytic_division_framework → unit_eigenvalue_condition → weight_vector_transfer → filtration_structure_module_map_teichmuller_2.lift_uniqueness_condition → filtration_structure_module_map_teichmuller_2.loc_global_hypotheses → filtration_structure_module_map_teichmuller_2.existence_uniqueness_of_solutions → filtration_structure_module_map_teichmuller_2.intertwiner_compatibility → filtration_structure_module_map_teichmuller_2.frobenius_lift_theta_axioms_bundle → filtration_structure_module_map_teichmuller_2.parametric_solver_property → unit_lifting_property_galois_descent_and_valuation_bounds → good_point_implies_valuation
def power_series_order_bound (S : zeta_measure_structure) : Prop := ∀ D, Top.is_zero_or_monomial D → ∃ k : filtration_structure_filtration_weight_decomposition, FiniteDimensional ℚ k ∧ ∀ 𝔱 x δ₀, is_maximal_toroidal_subalgebra D 𝔱 x → good_element_structure_valuation_integral_closure_convergence D 𝔱 δ₀ → ∃ N, 0 < N ∧
  ∀ q (w : rule_entry q) u, ¬ q ∣ N → One w (k ⊔ IntermediateField.adjoin ℚ (scaling_factor_existence δ₀)) → (S.C D).is_Galois_equivariant_pair w.σ x x u → ∃ ψ, is_toroidal_homomorphism D 𝔱 ψ ∧
    (∀ M, 0 < M → M.Coprime q → Eqv q M ψ (map_int_to_rat (u M))) ∧ ∀ (z : vec_2 D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 →
      ad D.L ℂ (Complex.I • unit_conjugate x) *ᵥ z = (k : ℂ) • z → matrix_degree_bounded.le_pow_base_bound ψ *ᵥ z = a • z → w.ν a = w.ν q ^ k
def implies_pseudo_eigencondition : Prop := ring_homomorphism_properties → uniqueness_via_bilinear_form → unit_eigenvalue_condition → base_data_existence_prop → good_point_implies_valuation → ∀ S, filtration_structure_module_map_teichmuller_2.uniform_liftability S → power_series_order_bound S
def implies_property_galois_descent_and_valuation_bounds_2 : Prop := transfer_structure_congruence.galois_analytic_division_framework → transfer_structure_congruence.diophantine_approximation_and_covering → ring_homomorphism_properties → uniqueness_via_bilinear_form → unit_eigenvalue_condition → exists_torsion_bound → base_data_existence_prop → main_approximation_theorem_galois_descent_and_valuation_bounds → ∀ S, power_series_order_bound S → filtration_structure_module_map_teichmuller_2.auxiliary_predicate_property S
def condition_set_a : Prop := transfer_structure_congruence.galois_analytic_division_framework → transfer_structure_congruence.diophantine_approximation_and_covering → uniqueness_via_bilinear_form → unit_eigenvalue_condition → exists_torsion_bound → base_data_existence_prop → finite_witness_existence_derivations_valuations_frobenius → cocycle_vanishing → ∀ S, power_series_order_bound S → filtration_structure_module_map_teichmuller_2.subgroup_intersection_property S
def implies_property_galois_descent_and_valuation_bounds_4 : Prop := unit_eigenvalue_condition → local_to_global_polynomial → uniform_torsion_bound_p_adic → filtration_structure_module_map_teichmuller_2.lift_decomposition_property

variable (C : D.galois_descent_data_approximation_admissibility) (l : ℕ) [Fact l.Prime]
def galois_representation_structure_valuation_integrality_spectral (y : vec_2 D.n ℝ) (σ : fixed_weight_structure) (a : sq_matrix D.n ℤ_[l]) : Prop := ∃ u, C.is_Galois_equivariant_pair σ y y u ∧
  ∀ (j : ℕ) i i', (l : ℤ_[l]) ^ j ∣ a i i' - u (l ^ j) i i'
variable {l} in
def divisibility_at_point {n : ℕ} {F : Type} [Field F] [Algebra ℚ_[l] F] (Q : MvPolynomial (Fin n × Fin n) F) (a : sq_matrix n ℤ_[l]) : Prop :=
  MvPolynomial.eval (fun i => algebraMap ℚ_[l] F (a i.1 i.2)) Q = 0
def power_of_vanishing_exponent (S : zeta_measure_structure) : Prop := ∀ D, Top.is_zero_or_monomial D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∀ y k, theta_function_properties_trace_identities_and_valuation_bounds D r₀ y → (S.C D).monotone_predicate_le k y → ∃ c, 0 < c ∧
  ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [Algebra ℚ_[l] F] (Q : MvPolynomial (Fin D.n × Fin D.n) F) (E : filtration_structure_filtration_weight_decomposition) (r : ℕ),
    FiniteDimensional ℚ E → 0 < r → (∀ p (v : rule_entry p) a, ¬ p ∣ r → One v E → galois_representation_structure_valuation_integrality_spectral (S.C D) l y v.σ a → divisibility_at_point Q a) →
    ∀ σ a, stabilizer_of_coloring k σ → galois_representation_structure_valuation_integrality_spectral (S.C D) l y σ a → divisibility_at_point Q (a ^ c)
def implies_power_vanishing : Prop := transfer_structure_congruence.galois_analytic_division_framework → transfer_structure_congruence.diophantine_approximation_and_covering → existence_of_coprime_valuation → unit_eigenvalue_condition → exists_torsion_bound → base_data_existence_prop → submonoid_power_membership → multivariate_polynomial_vanishing_periodic → ∀ S, diophantine_valuation_approximation.existence_with_prime_r0 S → power_of_vanishing_exponent S

end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
