import Proofs.lie_adjugation_intertwining_2
import Proofs.weight_decomposition_proximity_2
import Proofs.number_theoretic_transfer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral
open Matrix NumberField Module
open L (parabolic_automorphism_structure)
open frobenius_lift_framework (rule_entry map_int_to_rat is_clearable_by_scaling OpSubgroupStructure matrix_reduction_relation)
open E (vector_field_and_frame_conditions valuation_det_bounds theta_linear_map transfer_relation_at_N arc_relation_property)
open lie_adjugation_intertwining hiding transcendental_witness field_data weight_data_structure_analytic_structural_axioms
open weight_decomposition_proximity (Val lifting_condition_integrality_embedding_bounded transcendental_witness theta_function_properties_trace_identities_and_valuation_bounds analytic_path_structure weight_space_structure)
open matrix_determinant_diophantine_approximation (map_ofReal_formula exists_good_decomposition_basis_existence_decomposition)
open almost_complex_lattice_automorphic.Top (is_zero_or_monomial good_subspace_with_prime_rank)
variable (S : zeta_measure_structure)

abbrev fixed_weight_structure := RingAut ℂ
abbrev bounded_chart_structure (k : vector_field_and_frame_conditions) : Subgroup fixed_weight_structure := fixingSubgroup fixed_weight_structure (k : Set ℂ)
def opaque_structure_prop (N : Subgroup fixed_weight_structure) : Prop := ∃ k : vector_field_and_frame_conditions, FiniteDimensional ℚ k ∧ bounded_chart_structure k ≤ N
def ramification_controlled_set (r : ℕ) (N : Subgroup fixed_weight_structure) : Prop := ∀ (q : ℕ) (O : ValuationSubring ℂ) σ, q.Prime → ¬ q ∣ r → O.valuation (q : ℂ) < 1 →
  matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_ring_contraction O σ → σ ∈ N
def bounded_conjugate_existence : Prop := ∃ c : ℕ, ∀ (N : Subgroup fixed_weight_structure) (τ : fixed_weight_structure) (r : ℕ) (𝓑 : Finset ℕ), opaque_structure_prop N → (∀ σ ∈ N, τ * σ * τ⁻¹ ∈ N) → 0 < r → ramification_controlled_set r N →
  ∃ (p : ℕ) (v : rule_entry p), diophantine_valuation_approximation.has_relatively_compact_range v ∧ ¬ p ∣ r ∧ p ∉ 𝓑 ∧ τ⁻¹ * v.σ ∈ N ∧ (p : ℝ) ≤ (N.index + Real.log r + 𝓑.card + 2) ^ c
def galois_discriminant_condition : Prop := ∀ (k : vector_field_and_frame_conditions) [NumberField k], (bounded_chart_structure k).index = finrank ℚ k ∧ ramification_controlled_set (discr k).natAbs (bounded_chart_structure k)
def local_root_existence_valuation_integrality_spectral : Prop := ∀ (l : ℕ) [Fact l.Prime] (w : rule_entry l) (F : vector_field_and_frame_conditions) [NumberField F], ∃ v : transcendental_witness l, (∃ τ, v.direct_sum_decomposition τ ∧ weight_decomposition_proximity.is_vanishing_on_set F τ w.σ) ∧
  (w.σ ∈ bounded_chart_structure F → ¬ (l : ℤ) ∣ discr F → (∀ z ∈ F, z ∈ v.κ.range) ∧ ∀ (m : ℕ) (u : ℂ), ∀ ζ ∈ F, 0 < m → u ^ m = l → ζ ^ m = 1 →
    ∃ τ, v.direct_sum_decomposition τ ∧ τ u = ζ * u)
def main_axiom_system : Prop := ∀ (p : ℕ) (z : ℂ), p.Prime → IsAlgebraic ℚ z → (∀ (l : ℕ) [Fact l.Prime] (v : transcendental_witness l), l ≠ p → v.ν z ≤ 1) →
  ∃ j : ℕ, IsIntegral ℤ ((p : ℂ) ^ j * z)
def spectral_torsion_free {n : ℕ} (g : sq_matrix n ℂ) : Prop := ∀ z ∈ Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ g}, IsOfFinOrder z → z = 1
def gaussian_lipschitz_bound : Prop := ∀ n, (∀ (l : ℕ) [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (g : sq_matrix n ℚ_[l]), abs_val_le_pow (‖(l : ℚ_[l])‖ ^ 2) (g - 1) → spectral_torsion_free (g.map i)) ∧
  (∀ (l : ℕ) [Fact l.Prime] (v : transcendental_witness l) (g : sq_matrix n ℂ), lifting_condition_integrality_embedding_bounded v.toVal (v.ν l ^ 2) (g - 1) → spectral_torsion_free g) ∧
  ∀ (g : sq_matrix n ℂ) (m : ℕ), IsUnit g → spectral_torsion_free g → 0 < m → g ∈ Algebra.adjoin ℂ {g ^ m}
def bounded_index_subgroup_existence : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ), ∃ c : ℕ, ∀ (G : Type) [Group G]
  (ϱ : G →* Matrix κ κ ℚ_[l]) (i : ℚ_[l] →+* ℂ) (Q : Fin s → MvPolynomial (κ × κ) ℂ) (G₂ : Subgroup G) (g₀ : G),
  (∀ g a b, ‖(ϱ g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → G₂.Normal → G₂.index ≠ 0 →
  (∀ j, (Q j).totalDegree ≤ d ∧ ∃ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0) →
  ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (ε : ℝ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧ 0 < ε ∧
    (∀ g ∈ G₂, (∀ a b, ‖(ϱ g - 1) a b‖ < ε) → g ∈ N) ∧ ∀ g ∈ N, ∀ j, MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (Q j) ≠ 0

structure galois_representation_structure_valuation_integrality_spectral {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (k : vector_field_and_frame_conditions) (y : vec_2 D.n ℝ) where
  ϱ : ∀ (l : ℕ) [Fact l.Prime], bounded_chart_structure k →* sq_matrix D.n ℚ_[l]
  ex : ∀ σ : bounded_chart_structure k, ∃ u, C.is_Galois_equivariant_pair σ.1 y y u
  lim : ∀ (σ : bounded_chart_structure k) u, C.is_Galois_equivariant_pair σ.1 y y u → ∀ (l : ℕ) [Fact l.Prime], unitary_condition D.L (ϱ l σ) ∧ ∀ N : ℕ, 0 < N →
    abs_val_le_pow ‖(N : ℚ_[l])‖ (ϱ l σ - theta_linear_map (map_int_to_rat (u N)))
  cocycle_ray_open : ∀ N : ℕ, 0 < N → ∃ k' : vector_field_and_frame_conditions, FiniteDimensional ℚ k' ∧ ∀ σ ∈ bounded_chart_structure k', ∃ u, C.is_Galois_equivariant_pair σ y y u ∧ congruent_mod_n N (u N) 1
def galois_representation_existence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) k y, C.monotone_predicate_le k y → Nonempty (galois_representation_structure_valuation_integrality_spectral C k y)
def approx_norm {n l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (ε : sq_matrix n ℂ) (g : sq_matrix n ℚ_[l]) : ℕ := matrix_spectrum_cardinality (ε * g.map i + (1 - ε))
def integrality_transfer_through_injective_map (D : data_bundle_almost_complex_lattice_automorphic) (s : sq_matrix D.n ℂ) : Subalgebra ℂ (sq_matrix D.n ℂ) := Algebra.adjoin ℂ (insert s (map_ofReal_formula '' W.commutant_of_lie_element D))
def PerfectoidData (D : data_bundle_almost_complex_lattice_automorphic) (V : nat_le_mul_class D.n) (a : vec_2 D.n ℂ) : Prop := a ∈ top_divides_y0 D.L (cons_bit V) ∧ (minpoly ℂ (ad D.L ℂ a)).Separable ∧
  ∀ b ∈ cons_bit V, ad D.L ℂ a *ᵥ b = 0 → ad D.L ℂ b ∈ integrality_transfer_through_injective_map D (ad D.L ℂ a)
def idempotent_valuation_condition {n : ℕ} (v : Val ℂ) (d : ℕ) (𝒜 : Subalgebra ℂ (sq_matrix n ℂ)) : Prop := ∀ π ∈ 𝒜, π * π = π → lifting_condition_integrality_embedding_bounded v 1 ((d : ℂ) • π)
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {k : vector_field_and_frame_conditions} {y : vec_2 D.n ℝ} (R : galois_representation_structure_valuation_integrality_spectral C k y)
def galois_representation_structure_valuation_integrality_spectral.differential_matrix_data (N : ℕ) (σ τ : bounded_chart_structure k) : Prop := ∀ (l : ℕ) [Fact l.Prime], abs_val_le_pow ‖(N : ℚ_[l])‖ (R.ϱ l σ - R.ϱ l τ)
def galois_representation_structure_valuation_integrality_spectral.Top (i : ℚ_[3] →+* ℂ) (σ : bounded_chart_structure k) : Prop := R.differential_matrix_data 9 σ 1 ∧ ∀ ε, unit_coefficient_in_valuation_ring D ε → ∀ τ, R.differential_matrix_data 9 τ 1 → approx_norm i ε (R.ϱ 3 τ) ≤ approx_norm i ε (R.ϱ 3 σ)
def galois_representation_structure_valuation_integrality_spectral.equidistribution_structure (σ : bounded_chart_structure k) (p d : ℕ) : Prop := 0 < d ∧ ∀ (l : ℕ) [Fact l.Prime] (v : transcendental_witness l) a, l ≠ p → auxiliary_structure_hypotheses_transcendence_flatness_framework D.L (R.ϱ l σ) a →
  idempotent_valuation_condition v.toVal d (integrality_transfer_through_injective_map D (ad D.L ℂ (v.κ ∘ a))) ∧ ∀ U, valuation_det_bounds D U y → PerfectoidData D (closure_transfer_across_spans D U) (v.κ ∘ a)
end
def uniform_bounded_prime_existence : Prop := ∀ D D', is_zero_or_monomial D → is_zero_or_monomial D' → ∃ c : ℕ, ∀ y y' k η (R : galois_representation_structure_valuation_integrality_spectral (S.C D) k y) (R' : galois_representation_structure_valuation_integrality_spectral (S.C D') k y') i (N r : ℕ) (s : bounded_chart_structure k),
  (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η → (S.C D').monotone_predicate_le k y' → (S.C D').bounded_growth_embeddings k y' η → 0 < N → 0 < r → ramification_controlled_set r (bounded_chart_structure k) →
  R.differential_matrix_data 9 s 1 → R'.differential_matrix_data 9 s 1 → ∃ (p : ℕ) (v : rule_entry p) (σ : bounded_chart_structure k), diophantine_valuation_approximation.has_relatively_compact_range v ∧ v.σ = σ ∧ ¬ p ∣ r ∧ R.Top i σ ∧ R'.Top i σ ∧
    R.differential_matrix_data N σ s ∧ R'.differential_matrix_data N σ s ∧ (p : ℝ) ≤ (finrank ℚ k + η + N + Real.log r + 2) ^ c

def contraction_like_map {n l : ℕ} [Fact l.Prime] (p : ℕ) (w : ℕ → gl_int n) (W : sq_matrix n ℚ_[l]) : Prop := ∀ M, OpSubgroupStructure p M → abs_val_le_pow ‖(M : ℚ_[l])‖ (W - theta_linear_map (map_int_to_rat (w M).1))
def existence_of_l_adic_element : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) k y (R : galois_representation_structure_valuation_integrality_spectral C k y) (σ : bounded_chart_structure k) p (v : rule_entry p) r₀ γ c E e x w 𝔱 δ₀ δ, 3 < p →
  C.is_Galois_equivariant_pair σ.1 y y γ → uniform_diophantine_structural_data.germ_data_structure C v r₀ y γ c E e x w 𝔱 δ₀ δ → ∀ (l : ℕ) [Fact l.Prime], l ≠ p → ∃ W, contraction_like_map p w W ∧ unitary_condition D.L W ∧ linear_constraints D W ∧
    W * theta_linear_map δ ^ e = R.ϱ l σ ^ (c * e) * W ∧ ∀ a ∈ 𝔱, R.ϱ l σ *ᵥ W *ᵥ option_elim_nat a = W *ᵥ option_elim_nat a
def bounded_denominator_for_algebraic_element : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ x ∈ D.X, ∀ (η : sq_matrix D.n ℚ) (N N' q : ℕ), parabolic_automorphism_structure D.L η → map_to_real_x η * ad D.L ℝ x = ad D.L ℝ x * map_to_real_x η →
  (∀ ω ∈ W.commutant_of_lie_element D, η * ω = ω * η) → is_clearable_by_scaling (N * q) η → 0 < N' → IsIntegral ℤ ((N' : ℚ) • η) → (minpoly ℚ η).Separable ∧ ∃ d, 0 < d ∧ d ≤ (N + N' + 2) ^ c ∧
    ∀ v : Val ℂ, v.ν q = 1 → idempotent_valuation_condition v d (integrality_transfer_through_injective_map D (map_ofReal_formula η))
def centralizer_and_idempotent_decomposition : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, (∀ 𝔱 δ, D.exists_commute 𝔱 = 𝔱 → Lie.is_good_transform D.L δ → (∀ a ∈ 𝔱, δ *ᵥ a = a) → ∀ ω ∈ W.commutant_of_lie_element D, δ * ω = ω * δ) ∧
  ∃ s : Finset (sq_matrix D.n ℂ), (∀ ε, ε ∈ s ↔ unit_coefficient_in_valuation_ring D ε) ∧ ∑ ε ∈ s, ε = 1 ∧ Submodule.span ℂ s = Submodule.span ℂ (map_ofReal_formula '' W.commutant_of_lie_element D) ∧
    ∀ ε ∈ s, (∀ i j, IsAlgebraic ℚ (ε i j)) ∧ ∀ ε' ∈ s, ε ≠ ε' → ε * ε' = 0
def nonempty_invariant_subspace : Prop := ∀ n (L : structure_alt_jac n) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (T : is_symplectic_form n K), (special_mu_set L).Nonempty →
  (∀ s ∈ T, ∀ s' ∈ T, ad L K s *ᵥ s' = 0) → top_divides_y0 L T ≤ T → Nonempty (weight_space_structure L T)
def separable_element_valuation_bound_valuation_integrality_spectral : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U y a, D.stewart_theorem_identity (closure_transfer_across_spans D U) y → a ∈ top_divides_y0 D.L (cons_bit (closure_transfer_across_spans D U)) → (minpoly ℂ (ad D.L ℂ a)).Separable →
  (∀ ε, unit_coefficient_in_valuation_ring D ε → ∀ b ∈ cons_bit (closure_transfer_across_spans D U), matrix_spectrum_cardinality (ε * ad D.L ℂ (a + b)) ≤ matrix_spectrum_cardinality (ε * ad D.L ℂ a)) → PerfectoidData D (closure_transfer_across_spans D U) a
def refinement_existence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U y, D.stewart_theorem_identity U y → D.stewart_theorem_identity (closure_transfer_across_spans D U) y ∧ D.exists_commute (closure_transfer_across_spans D U) = D.exists_commute U ∧ ∀ e, circuit_element D U e → theta_function_properties_trace_identities_and_valuation_bounds D.L e ∧
  (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ a ∈ top_divides_y0 D.L (cons_bit (closure_transfer_across_spans D U)), ad D.L ℂ a * e = e * ad D.L ℂ a) ∧
  (∀ ω ∈ W.commutant_of_lie_element D, ∃ z : ℂ, e * map_ofReal_formula ω = z • e) ∧ (cons_bit U).map e.mulVecLin = LinearMap.range e.mulVecLin ∧
  ∀ γ ∈ D.tag_of 3, (∀ a ∈ closure_transfer_across_spans D U, map_int_to_rat γ.1 *ᵥ a ∈ closure_transfer_across_spans D U) → map_ofReal_formula (map_int_to_rat γ.1) * e = e * map_ofReal_formula (map_int_to_rat γ.1)
def height_comparison_inequality_valuation_integrality_spectral : Prop := ∀ D U₀, good_subspace_with_prime_rank D U₀ → ∀ y ∈ real_span_lie U₀, ∀ k η (R : galois_representation_structure_valuation_integrality_spectral (S.C D) k y) i σ, (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η → R.Top i σ →
  ∀ (l : ℕ) [Fact l.Prime] (v : transcendental_witness l) ε τ, unit_coefficient_in_valuation_ring D ε → R.differential_matrix_data (l ^ 2) τ 1 → approx_norm v.κ ε (R.ϱ l τ) ≤ approx_norm i ε (R.ϱ 3 σ)
def bounded_conductor_existence : Prop := ∀ D U₀, good_subspace_with_prime_rank D U₀ → ∃ (c N₀ : ℕ) (ζ : ℂ), 0 < N₀ ∧ IsAlgebraic ℚ ζ ∧ ∀ y ∈ real_span_lie U₀, ∀ k η (R : galois_representation_structure_valuation_integrality_spectral (S.C D) k y),
  (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η → ζ ∈ k → ∃ r : ℕ, 0 < r ∧ Real.log r ≤ (finrank ℚ k + η + 2) ^ c ∧
    ∀ p (v : rule_entry p) (σ : bounded_chart_structure k) i, diophantine_valuation_approximation.has_relatively_compact_range v → v.σ = σ → ¬ p ∣ r → R.differential_matrix_data N₀ σ 1 → R.Top i σ → ∃ d ≤ p ^ c, R.equidistribution_structure σ p d
def kernel_decomposition_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U y a, D.stewart_theorem_identity (closure_transfer_across_spans D U) y → transfer_relation_at_N D (closure_transfer_across_spans D U) → PerfectoidData D (closure_transfer_across_spans D U) a →
  let 𝔰 := cons_bit (closure_transfer_across_spans D U) ⊓ LinearMap.ker (ad D.L ℂ a).mulVecLin
  (∀ b, ad D.L ℂ a *ᵥ b = 0 → ∀ s ∈ 𝔰, ad D.L ℂ s *ᵥ b = 0) ∧ ∀ b, (∀ s ∈ 𝔰, ad D.L ℂ s *ᵥ b = 0) → b ∈ 𝔰 ⊔ cons_bit (D.exists_commute (closure_transfer_across_spans D U))
def algebraic_structure_statement : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, 0 < c ∧ ∀ U y a (v : Val ℂ) (d N : ℕ) P, D.stewart_theorem_identity (closure_transfer_across_spans D U) y → transfer_relation_at_N D (closure_transfer_across_spans D U) → PerfectoidData D (closure_transfer_across_spans D U) a →
  idempotent_valuation_condition v d (integrality_transfer_through_injective_map D (ad D.L ℂ a)) → D.projection_structure_step_filtration_projection (closure_transfer_across_spans D U) N P → lifting_condition_integrality_embedding_bounded v (v.ν N) (((c * d ^ 2 : ℕ) : ℂ) • P.map (Int.cast : ℤ → ℂ))

def adic_convergence_implies_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (l : ℕ) [Fact l.Prime] (g : sq_matrix D.n ℚ_[l]) γ (t : vec_2 D.n ℤ), (∀ j : ℕ, abs_val_le_pow (‖(l : ℚ_[l])‖ ^ j) (g - theta_linear_map (map_int_to_rat (γ (l ^ j))))) →
  (∀ a b, g *ᵥ a = a → g *ᵥ b = b → ad D.L ℚ_[l] (option_elim_nat (cast_vec_int_to_rat t)) *ᵥ a = 0 → ad D.L ℚ_[l] (option_elim_nat (cast_vec_int_to_rat t)) *ᵥ b = 0 → ad D.L ℚ_[l] a *ᵥ b = 0) →
  uniform_diophantine_structural_data.structure_morphism l γ t
def adjoin_closure_property : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ y U t B, height_growth_structure D y U t B → transfer_relation_at_N D (closure_transfer_across_spans D U) → filtration_structure_module_map_teichmuller_2.field_data D (closure_transfer_across_spans D U ⊔ complex_analytic_bound D U t) t y ∧
  (∃ N ≤ (B + 2) ^ c, D.valuation_divisibility_property_bounded_integer_matrix_constructions (closure_transfer_across_spans D U ⊔ complex_analytic_bound D U t) N) ∧ D.shift_deriv (closure_transfer_across_spans D U ⊔ complex_analytic_bound D U t) = closure_transfer_across_spans D U ∧
  ∀ x, D.good_sequence_properties (closure_transfer_across_spans D U ⊔ complex_analytic_bound D U t) x → x ∈ D.shifted_set (closure_transfer_across_spans D U) y
def good_data_existence {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (y : vec_2 D.n ℝ) (U : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) {p : ℕ} (v : rule_entry p) (E : ℕ) (x : vec_2 D.n ℝ) (w : ℕ → gl_int D.n)
    (𝔱 : nat_le_mul_class D.n) (δ₀ : sq_matrix D.n ℚ) : Prop := 3 < p ∧ ∃ r₀ γ c e δ, C.is_Galois_equivariant_pair v.σ y y γ ∧ uniform_diophantine_structural_data.germ_data_structure C v r₀ y γ c E e x w 𝔱 δ₀ δ ∧
  frobenius_lift_framework.Sub p E (closure_transfer_across_spans D U ⊔ complex_analytic_bound D U t) t y x γ w 𝔱
def good_matrix_product_closure : Prop := ∀ D U₀, good_subspace_with_prime_rank D U₀ → exists_good_decomposition_basis_existence_decomposition D → ∃ c N₀ : ℕ, 0 < N₀ ∧ ∀ y ∈ real_span_lie U₀, ∀ k η U t (B : ℕ), (S.C D).monotone_predicate_le k y → (S.C D).bounded_growth_embeddings k y η →
  height_growth_structure D y U t B → let X : ℝ := finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : vector_field_and_frame_conditions), 0 < r ∧ Real.log r ≤ X ^ c ∧ FiniteDimensional ℚ k₁ ∧ finrank ℚ ↥(k ⊔ k₁) ≤ c * finrank ℚ k ∧ ramification_controlled_set r (bounded_chart_structure k₁) ∧
    ∀ k' (R : galois_representation_structure_valuation_integrality_spectral (S.C D) k' y) p (v : rule_entry p) (σ : bounded_chart_structure k') d, k₁ ≤ k' → diophantine_valuation_approximation.has_relatively_compact_range v → v.σ = σ → ¬ p ∣ r → R.differential_matrix_data N₀ σ 1 → R.equidistribution_structure σ p d →
      ∃ E x w 𝔱 δ₀, good_data_existence (S.C D) y U t v E x w 𝔱 δ₀ ∧ (E : ℝ) ≤ (X + p) ^ c
def idempotent_transfer_lemma : Prop := ∀ n n' (L : structure_alt_jac n) (L' : structure_alt_jac n') T (_ : weight_space_structure L T) (e : sq_matrix n ℂ) e' ψ δ (𝒜 : Subalgebra ℂ (sq_matrix n' ℂ)),
  (transpose_relation L ℂ).det ≠ 0 → analytic_path_structure L L' e e' ψ → (∀ s ∈ T, ad L ℂ s * e = e * ad L ℂ s ∧ δ *ᵥ s = s ∧ ad L' ℂ (ψ *ᵥ s) ∈ 𝒜) → parabolic_automorphism_structure L δ →
  ∀ π ∈ Algebra.adjoin ℂ {δ}, π * π = π → ∃ π' ∈ 𝒜, π' * π' = π' ∧ ψ * π = π' * ψ

section
variable {n : ℕ} (L : structure_alt_jac n) (e : sq_matrix n ℂ)
def good_element_condition_valuation_integrality_spectral_2 (g : sq_matrix n ℂ) : Prop := IsUnit g ∧ g * e = e * g ∧ ∀ x, g * ad L ℂ (e *ᵥ x) * e = ad L ℂ (g *ᵥ e *ᵥ x) * g * e
def admissible_automorphism : Submonoid (sq_matrix n ℂ) := .closure {g | good_element_condition_valuation_integrality_spectral_2 L e g ∧ spectral_torsion_free g}
variable (𝔰 s_etale_lifting : is_symplectic_form n ℂ)
def finite_type_cartan_matrix : Prop := (∀ b, b ∈ 𝔰 ↔ e *ᵥ b = b ∧ ∀ s ∈ 𝔰, ad L ℂ s *ᵥ b = 0) ∧ ∀ s ∈ 𝔰, (minpoly ℂ (ad L ℂ s * e)).Separable
def e_is_idempotent : Set (vec_2 n ℂ) := {ν ∈ 𝔰 | ∀ z ∈ spectrum ℂ (ad L ℂ ν * e), ∃ q : ℚ, z = q}
def def_root_group_frobenius : Set (sq_matrix n ℂ) := {g ∈ admissible_automorphism L e | 𝔰.map g.mulVecLin = 𝔰}
def galois_action_condition_valuation_integrality_spectral (τ : fixed_weight_structure) (ω g : sq_matrix n ℂ) : Prop := 𝔰.map g.mulVecLin = s_etale_lifting ∧ ∀ ν ∈ e_is_idempotent L e 𝔰, τ ∘ (g *ᵥ ν) = g *ᵥ ω *ᵥ ν
def good_eta_pair (K : vector_field_and_frame_conditions) : Prop := ∀ ω ∈ def_root_group_frobenius L e 𝔰, ∃ τ ∈ bounded_chart_structure K, galois_action_condition_valuation_integrality_spectral L e 𝔰 𝔰 τ ω 1
end
def uniform_bound_scheme_valuation_integrality_spectral_2 (P : ℕ → ∀ {n : ℕ}, structure_alt_jac n → sq_matrix n ℂ → is_symplectic_form n ℂ → Prop) : Prop := ∀ n, ∃ c, ∀ (L : structure_alt_jac n) e 𝔰, (transpose_relation L ℂ).det ≠ 0 → theta_function_properties_trace_identities_and_valuation_bounds L e →
  finite_type_cartan_matrix L e 𝔰 → P c L e 𝔰
def problem_valid : Prop := uniform_bound_scheme_valuation_integrality_spectral_2 fun c _ L e 𝔰 => (∃ s : Finset _, s.card ≤ c ∧ ↑s ⊆ def_root_group_frobenius L e 𝔰 ∧ ∀ ω ∈ def_root_group_frobenius L e 𝔰, ∃ ω' ∈ s, ∀ b ∈ 𝔰, ω *ᵥ b = ω' *ᵥ b) ∧
  (∀ ν ∈ 𝔰, ν ≠ 0 → 𝔰 ≤ Submodule.span ℂ ((· *ᵥ ν) '' def_root_group_frobenius L e 𝔰)) ∧ 𝔰 ≤ Submodule.span ℂ (e_is_idempotent L e 𝔰)
def galois_transfer_property : Prop := uniform_bound_scheme_valuation_integrality_spectral_2 fun _ _ L e 𝔰 => ∀ s_etale_lifting K a a', good_element_condition_valuation_integrality_spectral_2 L e a → good_element_condition_valuation_integrality_spectral_2 L e a' →
  (∀ ω ∈ def_root_group_frobenius L e 𝔰, ∃ τ ∈ bounded_chart_structure K, ∃ g ∈ admissible_automorphism L e, galois_action_condition_valuation_integrality_spectral L e 𝔰 s_etale_lifting τ ω (a' * g * a)) → good_eta_pair L e s_etale_lifting K
def growth_bounds_and_global_properties : Prop := uniform_bound_scheme_valuation_integrality_spectral_2 fun _ _ L e 𝔰 => ∀ ω ∈ def_root_group_frobenius L e 𝔰, ∃ (m : ℕ) (ζ : ℂ) (h : _), 0 < m ∧ ζ ^ m = 1 ∧ e *ᵥ h = h ∧ (∀ b, e *ᵥ b ∈ of_lb_and L h) ∧
  ∀ g : sq_matrix _ ℂ, (∀ k, ∀ b ∈ wt L h k, e *ᵥ b = b → g *ᵥ b = ζ ^ k • b) → ∀ b ∈ 𝔰, g *ᵥ b = ω *ᵥ b
def p_adic_approximation_property_valuation_integrality_spectral : Prop := uniform_bound_scheme_valuation_integrality_spectral_2 fun _ n L e 𝔰 => ∀ ω ∈ def_root_group_frobenius L e 𝔰, ∀ (K : vector_field_and_frame_conditions) (r : ℕ), FiniteDimensional ℚ K → 0 < r → (∀ i j, e i j ∈ K) →
  (∀ ν ∈ e_is_idempotent L e 𝔰, ∀ i, ν i ∈ K) → ∃ (l : ℕ) (_ : Fact l.Prime) (v : transcendental_witness l) (τ : fixed_weight_structure) (a : vec_2 n ℚ_[l]) (s_etale_lifting : _), ¬ l ∣ r ∧
    (∀ z ∈ K, z ∈ v.κ.range) ∧ v.direct_sum_decomposition τ ∧ v.κ ∘ a ∈ s_etale_lifting ∧ (∀ b, e *ᵥ b = b → ad L ℂ (v.κ ∘ a) *ᵥ b = 0 → b ∈ s_etale_lifting) ∧
    ∃ g ∈ admissible_automorphism L e, galois_action_condition_valuation_integrality_spectral L e 𝔰 s_etale_lifting τ ω g

section
variable {n l : ℕ} [Fact l.Prime] (L : structure_alt_jac n)
def proj_second_component (a : vec_2 n ℚ_[l]) : is_symplectic_form n ℚ_[l] := LinearMap.ker (ad L ℚ_[l] a).mulVecLin
def close_to_one_condition (V : is_symplectic_form n ℚ_[l]) (v : sq_matrix n ℚ_[l]) : Prop := parabolic_automorphism_structure L v ∧ abs_val_le_pow (‖(l : ℚ_[l])‖ ^ 2) (v - 1) ∧
  v - 1 ∈ NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V)
def flow_relation (a : vec_2 n ℚ_[l]) : Prop := ‖a‖ ≤ 1 ∧ (∀ b ∈ proj_second_component L a, ad L ℚ_[l] b ∈ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a}) ∧ ∃ f : Polynomial ℤ,
  f.Monic ∧ Polynomial.aeval (ad L ℚ_[l] a) f = 0 ∧ (f.map (Int.castRingHom (ZMod l))).Separable
def good_pair_structure_good_pair_approximation (π : sq_matrix n ℚ_[l]) (V : is_symplectic_form n ℚ_[l]) : Prop := abs_val_le_pow 1 π ∧ π * π = π ∧ πᵀ * transpose_relation L ℚ_[l] = transpose_relation L ℚ_[l] * π ∧
  LinearMap.range π.mulVecLin = V ∧ Lie.Sub L V
def respects_quadratic_scaling (c : ℕ) (V T : is_symplectic_form n ℚ_[l]) (g : sq_matrix n ℚ_[l]) : Prop := ∀ x ∈ V, ∃ x₀ ∈ V ⊓ T, ‖x - x₀‖ ≤ (l : ℝ) ^ c * ‖g *ᵥ x - x‖
def global_lift_condition (l : ℕ) [Fact l.Prime] (U : nat_le_mul_class n) : is_symplectic_form n ℚ_[l] := Submodule.span ℚ_[l] (option_elim_nat '' (U : Set (vec_2 n ℚ)))
end
def for_all_lie_algebras (P : ∀ {n : ℕ} (_ : structure_alt_jac n) (l : ℕ) [Fact l.Prime], Prop) : Prop := ∀ n (L : structure_alt_jac n) (l : ℕ) [Fact l.Prime],
  (special_mu_set L).Nonempty → P L l
def main_existence_statement_valuation_integrality_spectral_3 : Prop := for_all_lie_algebras fun L l _ => ∀ (V : is_symplectic_form _ ℚ_[l]) (b : ℝ), ∀ a ∈ V, ∀ a' ∈ V, Lie.Sub L V → 1 ≤ b → ‖a‖ ≤ 1 →
  (∀ x ∈ V ⊓ proj_second_component L a, V ⊓ proj_second_component L a ≤ proj_second_component L x) →
  (∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ x - ad L ℚ_[l] a *ᵥ z ∈ proj_second_component L a) → b ^ 4 * ‖a' - a‖ ≤ ‖(l : ℚ_[l])‖ ^ 3 →
  ∃ v, close_to_one_condition L V v ∧ (V ⊓ proj_second_component L a).map v.mulVecLin = V ⊓ proj_second_component L a'
def heat_kernel_expansion : Prop := for_all_lie_algebras fun L l _ => ∀ (G : Type) [Group G] (ϱ : G →* sq_matrix _ ℚ_[l]) (G₀ : Subgroup G), (∀ g, unitary_condition L (ϱ g)) → G₀.index ≠ 0 →
  ∀ x ∈ Submodule.span ℚ_[l] {a | ∃ g, auxiliary_structure_hypotheses_transcendence_flatness_framework L (ϱ g) a}, ∀ ε > 0, ∃ g₀ ∈ G₀, ∃ δ > 0, ∀ g, unitary_condition L g → abs_val_le_pow δ (g - ϱ g₀) →
    ∃ (a : _) (c : ℚ_[l]), auxiliary_structure_hypotheses_transcendence_flatness_framework L g (c • a) ∧ c ≠ 0 ∧ ‖a - x‖ < ε
def submodule_image_existence : Prop := for_all_lie_algebras fun L l _ => ∀ (a : vec_2 _ ℚ_[l]) π V T' g g' (c : ℕ), flow_relation L a → good_pair_structure_good_pair_approximation L π V → a ∈ top_divides_y0 L V → respects_quadratic_scaling c V (proj_second_component L a) g →
  abs_val_le_pow (‖(l : ℚ_[l])‖ ^ (c + 3)) (g - g') → T' ≤ V → (∀ x ∈ T', g' *ᵥ x = x ∧ T' ≤ proj_second_component L x) →
  finrank ℚ_[l] ↥(V ⊓ proj_second_component L a) ≤ finrank ℚ_[l] T' → ∃ v, close_to_one_condition L V v ∧ (V ⊓ proj_second_component L a).map v.mulVecLin = T'
def nilpotent_element_existence_valuation_integrality_spectral : Prop := for_all_lie_algebras fun {n} L l _ => n < l → ‖(transpose_relation L ℚ_[l]).det‖ = 1 → ∀ π (V : is_symplectic_form _ ℚ_[l]), good_pair_structure_good_pair_approximation L π V → (∃ x ∈ V, ¬ V ≤ proj_second_component L x) →
  ∃ x ∈ V, ∃ z ∈ V, ad L ℚ_[l] x *ᵥ z ≠ 0 ∧ IsNilpotent (ad L ℚ_[l] (ad L ℚ_[l] x *ᵥ z))
def conjugation_separation : Prop := for_all_lie_algebras fun {n} L l _ => 2 * n < l → ‖(transpose_relation L ℚ_[l]).det‖ = 1 → ∀ (a : vec_2 _ ℚ_[l]) π V g s, flow_relation L a → good_pair_structure_good_pair_approximation L π V →
  a ∈ top_divides_y0 L V → unitary_condition L g → unitary_condition L s → (∀ x ∈ proj_second_component L a, g *ᵥ x = x ∧ s *ᵥ x = x) → respects_quadratic_scaling 0 ⊤ (proj_second_component L a) s → ¬ respects_quadratic_scaling (2 * n) V (proj_second_component L a) g →
  ∃ Z ∈ V, IsNilpotent (ad L ℚ_[l] Z) ∧ let u := IsNilpotent.exp (ad L ℚ_[l] Z)
    abs_val_le_pow (l ^ n) u ∧ abs_val_le_pow (l ^ n) u⁻¹ ∧ abs_val_le_pow 1 (u⁻¹ * g * u) ∧ ¬ abs_val_le_pow 1 (u⁻¹ * s * u)

structure kernel_structure_data_valuation_integrality_spectral (D : data_bundle_almost_complex_lattice_automorphic) (𝔱 : nat_le_mul_class D.n) (B : ℕ) (a : vec_2 D.n ℤ) (f : Polynomial ℤ) (d : ℕ) : Prop where
  ker : ∀ b, (b ∈ 𝔱 ↔ ad D.L ℚ (cast_vec_int_to_rat a) *ᵥ b = 0) ∧ (b ∈ 𝔱 → ad D.L ℚ b ∈ Algebra.adjoin ℚ {ad D.L ℚ (cast_vec_int_to_rat a)})
  to_mvpolynomial : f.Monic ∧ f.natDegree ≤ D.n + 1 ∧ f.eval 0 = 0 ∧ Polynomial.aeval (ad D.L ℤ a) f = 0 ∧ ∀ z ∈ f.rootSet ℂ, ‖z‖ ≤ B
  gcd_in_span_bound : 0 < d ∧ d ≤ B ∧ (d : Polynomial ℤ) ∈ Ideal.span {f, f.derivative}
def bounded_growth_subalgebra : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ 𝔱 x δ N, D.good_sequence_properties 𝔱 x → D.exists_commute 𝔱 = 𝔱 → D.Hom D δ → is_clearable_by_scaling N δ → (∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) →
  ∃ a f d, kernel_structure_data_valuation_integrality_spectral D 𝔱 ((N + 2) ^ c) a f d
def kernel_rank_uniqueness : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) 𝔱 B a f d hecke_witness B' a' f' d', kernel_structure_data_valuation_integrality_spectral D 𝔱 B a f d → kernel_structure_data_valuation_integrality_spectral D hecke_witness B' a' f' d' → finrank ℚ 𝔱 = finrank ℚ hecke_witness
def etale_and_subring {n : ℕ} (e : sq_matrix n ℂ) (𝔱 : nat_le_mul_class n) : is_symplectic_form n ℂ := (cons_bit 𝔱).map e.mulVecLin
def step_2_commutator_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U y e 𝔱 B a f d, D.stewart_theorem_identity U y → circuit_element D U e → kernel_structure_data_valuation_integrality_spectral D 𝔱 B a f d → 𝔱 ≤ closure_transfer_across_spans D U ⊔ D.exists_commute U →
  Nonempty (weight_space_structure D.L (cons_bit 𝔱)) ∧ finite_type_cartan_matrix D.L e (etale_and_subring e 𝔱) ∧ etale_and_subring e 𝔱 ≤ cons_bit 𝔱 ∧ etale_and_subring e 𝔱 = etale_and_subring e (𝔱 ⊓ closure_transfer_across_spans D U) ∧
    let F := IntermediateField.adjoin ℚ (f.rootSet ℂ); (∀ i j, e i j ∈ F) ∧ ∀ ν ∈ e_is_idempotent D.L e (etale_and_subring e 𝔱), ∀ i, ν i ∈ F
def global_element_property : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ 𝔱 x B a f d, D.good_sequence_properties 𝔱 x → kernel_structure_data_valuation_integrality_spectral D 𝔱 B a f d → ∃ d', 0 < d' ∧ d' ≤ (B + 2) ^ c ∧
  ∀ (l : ℕ) [Fact l.Prime] (N : ℕ), ¬ l ∣ d' → 0 < N → N.Coprime l → ∃ (s : sq_matrix D.n ℚ) (q : ℕ) (A : sq_matrix D.n ℤ), D.Hom D s ∧
    (∀ b ∈ 𝔱, s *ᵥ b = b) ∧ q.Coprime (l * N) ∧ is_clearable_by_scaling q s ∧ (q : ℚ) • (s - 1) = (N : ℚ) • map_int_to_rat A ∧ respects_quadratic_scaling 0 ⊤ (global_lift_condition l 𝔱) (theta_linear_map s)
def T_valuation_property_template (Q : ℕ → ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {k y}, galois_representation_structure_valuation_integrality_spectral C k y → nat_le_mul_class D.n → vec_2 D.n ℤ → ℕ → Prop) : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ,
  ∀ k y (R : galois_representation_structure_valuation_integrality_spectral (S.C D) k y) U t B, (S.C D).monotone_predicate_le k y → height_growth_structure D y U t B → Q c R U t B
def spectral_data_statement : Prop := T_valuation_property_template S fun c D C k y R U t B => ∀ p (v : rule_entry p) (σ : bounded_chart_structure k) E x w 𝔱 δ₀, v.σ = σ → good_data_existence C y U t v E x w 𝔱 δ₀ →
  ∃ (d : ℕ) (𝓑 : Finset ℕ), 0 < d ∧ d ≤ (B + E + 2) ^ c ∧ 2 ^ 𝓑.card ≤ E ∧ ∀ (l : ℕ) [Fact l.Prime] W, ¬ l ∣ d * p → l ∉ 𝓑 →
    contraction_like_map p w W → respects_quadratic_scaling c (global_lift_condition l (closure_transfer_across_spans D U)) ((global_lift_condition l 𝔱).map W.mulVecLin) (R.ϱ l σ)
def local_data_structure_local_embedding_approximation_2 {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {k y} (R : galois_representation_structure_valuation_integrality_spectral C k y) (U : nat_le_mul_class D.n) (t : vec_2 D.n ℤ) (e : sq_matrix D.n ℂ) (K : vector_field_and_frame_conditions) (N : ℕ) (s : bounded_chart_structure k) : Prop :=
  0 < N ∧ ∀ p (v : rule_entry p) (σ : bounded_chart_structure k) E x w 𝔱 δ₀, v.σ = σ → ¬ p ∣ N → R.differential_matrix_data N σ s → good_data_existence C y U t v E x w 𝔱 δ₀ → good_eta_pair D.L e (etale_and_subring e 𝔱) K
def spectral_character_approximation : Prop := T_valuation_property_template S fun _ D _ k _ R U t _ => ∀ e (K : vector_field_and_frame_conditions) (G₀ : Subgroup (bounded_chart_structure k)), circuit_element D U e → FiniteDimensional ℚ K → G₀.index ≠ 0 →
  ∃ N, ∃ s ∈ G₀, local_data_structure_local_embedding_approximation_2 R U t e K N s
def subfield_integral_element : Prop := ∀ f : ℕ, T_valuation_property_template S fun c D C k y R U t B => ∀ e (K : vector_field_and_frame_conditions) [NumberField K] p (v : rule_entry p) (σ : bounded_chart_structure k) (E : ℕ) x w 𝔱 δ₀, circuit_element D U e →
  finrank ℚ K ≤ f → v.σ = σ → good_data_existence C y U t v E x w 𝔱 δ₀ → good_eta_pair D.L e (etale_and_subring e 𝔱) K →
  ∃ N, local_data_structure_local_embedding_approximation_2 R U t e K N σ ∧ (N : ℝ) ≤ (B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2) ^ c
def secondary_theorem_hypotheses : Prop := ∀ D' : data_bundle_almost_complex_lattice_automorphic, T_valuation_property_template S fun c D C k y R U t _ => ∀ y' (R' : galois_representation_structure_valuation_integrality_spectral (S.C D') k y') U' β e e' ψ (K : vector_field_and_frame_conditions) p (v : rule_entry p) (σ : bounded_chart_structure k)
  (E d m : ℕ) x w 𝔱 δ₀, valuation_det_bounds D' U' y' → paired_relation_structure ψ U U' β e e' → v.σ = σ → good_data_existence C y U t v E x w 𝔱 δ₀ → good_eta_pair D.L e (etale_and_subring e 𝔱) K → R'.equidistribution_structure σ p d →
  0 < m → (∀ (l : ℕ) [Fact l.Prime] (j : ℕ), ∀ a ∈ U, R'.ϱ l σ ^ (m * j) *ᵥ option_elim_nat (β *ᵥ a) = mod_p_map β *ᵥ R.ϱ l σ ^ (m * j) *ᵥ option_elim_nat a) →
  ∀ M, OpSubgroupStructure p M → ∃ x' hecke_witness δ, minpoly ℚ δ = minpoly ℚ δ₀ ∧ toroidal_decomposition_data D y U t ((E + d) ^ c) x' hecke_witness δ ∧ orthogonal_idempotent_decomposition_spectral_decomposition_core ψ p ((E + d) ^ c) δ ∧ irreducible_set_property D K e hecke_witness ∧
    matrix_reduction_relation C v ((E + d) ^ c) M x' y ∧ matrix_reduction_relation C v ((E + d) ^ c) M y x'

def ext_implies_uniform_bounded_prime_existence : Prop := Ext S → uniform_bounded_prime_existence S
def ext_implies_p_adic_membership_gives_bounded_conductor : Prop := Ext S → p_adic_membership_claim S → bounded_conductor_existence S
def prop_d_via_conjunction_transfer : Prop := Ext S → eigenspace_decomposition_condition → good_matrix_product_closure S
def hypothesis_implies_d : Prop := local_unipotent_approximation → eigenspace_decomposition_condition → spectral_data_statement S
def hypothesis_implies_e : Prop := arc_relation_property → p_adic_membership_claim S → eigenspace_decomposition_condition → spectral_character_approximation S
def hypothesis_implies_f : Prop := arc_relation_property → eigenspace_decomposition_condition → spectral_data_statement S → subfield_integral_element S
def hypothesis_implies_g : Prop := uniform_diophantine_structural_data.valuation_subring_condition_uniform_diophantine_structural_data S → eigenspace_decomposition_condition → secondary_theorem_hypotheses S
def bounded_communicator_or_core_implication : Prop := eigenspace_decomposition_condition → uniform_bounded_prime_existence S → bounded_conductor_existence S → bad_reduction_condition S
def hypothesis_chain_implies_final : Prop := uniform_bounded_prime_existence S → bounded_conductor_existence S → good_matrix_product_closure S → spectral_character_approximation S → subfield_integral_element S → secondary_theorem_hypotheses S → main_existence_statement_lie_adjugation_intertwining S
theorem min_add_x (a : ext_implies_uniform_bounded_prime_existence S) (b : ext_implies_p_adic_membership_gives_bounded_conductor S) (c : prop_d_via_conjunction_transfer S) (d : hypothesis_implies_d S) (e : hypothesis_implies_e S) (f : hypothesis_implies_f S) (g : hypothesis_implies_g S) (h : bounded_communicator_or_core_implication S)
    (i : hypothesis_chain_implies_final S) (x : Ext S) (r : p_adic_membership_claim S) (t : eigenspace_decomposition_condition) : bad_reduction_condition S ∧ main_existence_statement_lie_adjugation_intertwining S :=
  ⟨h t (a x) (b x r), i (a x) (b x r) (c x t) (e x.ar.2.1 r t) (f x.ar.2.1 t (d x.ar.2.2.2.2.2.2.2 t)) (g x.span_of_algebra_map_image.2.2.2.2.1 t)⟩
end almost_complex_lattice_automorphic.valuation_integrality_spectral
