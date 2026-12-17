import Proofs.frobenius_lift_solutions

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic
open frobenius_lift_framework (rule_entry OpSubgroupStructure Eqv map_int_to_rat)

variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p}
def unit_norm_condition_p_adic_valuation_galois_2 {n : ℕ} (N : ℕ) (a : sq_matrix n (contraction_like_map p)) : Prop := 0 < N ∧ IsUnit a ∧ p_adic_approximation_p_adic_valuation_galois_2 1 ((N : contraction_like_map p) • a) 0 ∧ p_adic_approximation_p_adic_valuation_galois_2 1 ((N : contraction_like_map p) • a⁻¹) 0
def good_tuple_structure_polynomial_representation_and_determinant_solvers (P : triplet_structure e) (η : sq_matrix D.n (contraction_like_map p)) (j : sq_matrix e.s.N e.K) : Prop := η ∈ e.good_p_adic_elements ∧ j ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ ∧ approx_pair_polynomial_approximation_bounds_2 (P.mul_preservation η) (P.apply_group_element_at_index j)
def symplectic_structure (f : ℕ) (P : triplet_structure e) (γ : sq_matrix D.n (contraction_like_map p)) : Prop := γ ∈ e.good_p_adic_elements ∧ ∃ P', compatible_data (e.v.σ ^ f) P P' ∧ approx_pair_polynomial_approximation_bounds_2 P' (P.mul_preservation γ)
def normalized_ratio_power (P : triplet_structure e) (γ : sq_matrix D.n (contraction_like_map p)) : Prop := γ ∈ transfer_structure_congruence D p ∧ ∃ y' u u' E, C.is_Galois_equivariant_pair e.v.σ P.y y' u ∧ structure_good_function u u' ∧
  approximable_by_witness ⟨y', u' * P.a, E⟩ (P.mul_preservation γ)
def uniform_liftability (S : zeta_measure_structure) : Prop := ∀ D, Top.is_zero_or_monomial D → ∃ (g : local_data_structure_weight_decomposition_proximity D (S.C D)) (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ (p : ℕ) [Fact p.Prime] (v : rule_entry p),
  c < p → diophantine_valuation_approximation.has_relatively_compact_range v → v.σ ζ = ζ → ∃ e : p_adic_data_structure D (S.C D) p, e.v = v ∧ e.tolocal_data_structure_weight_decomposition_proximity = g
def lift_uniqueness_condition : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {_ _ p _} e _ => ∀ M, ∀ a ∈ e.𝒜 M, (∃ φ, matrix_degree_bounded.Lift a φ) ∧ ∀ φ, matrix_degree_bounded.Lift a φ →
  (e.prod_pow_units a φ).base_change_data p e.H e.μ ⊤ ∧ ∀ φ', matrix_degree_bounded.Lift a φ' → ∀ (A : Type) [CommRing A] (ψ : A →+* A) x G, p_adic_complete_regular p A → Lift p ψ →
    is_eisenstein_conjugate p e.H (e.prod_pow_units a φ) ψ x G → is_eisenstein_conjugate p e.H (e.prod_pow_units a φ') ψ x G
def ring_structure_axiom : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D C p _} e c => (∀ S ∈ ({transfer_structure_congruence D p, e.good_p_adic_elements} ∪ {S | ∃ M, S = unit_approximation_set D p M} : Set (Set _)), 1 ∈ S ∧
    ∀ a ∈ S, IsUnit a ∧ a⁻¹ ∈ S ∧ ∀ b ∈ S, a * b ∈ S) ∧ e.good_p_adic_elements ⊆ transfer_structure_congruence D p ∧
  (∀ a ∈ transfer_structure_congruence D p, (∃ N, unit_norm_condition_p_adic_valuation_galois_2 N a) ∧ ∃ d α, Nat.Coprime d p ∧ matrix_degree_bounded.multiplier_structure D D d α ∧ (semiconj_map p α)⁻¹ * a ∈ unit_approximation_set D p 3) ∧
  (∀ y y' u, C.is_Galois_equivariant_pair e.v.σ y y' u → ∃ u' ∈ unit_approximation_set D p 3, structure_good_function u u') ∧
  ∀ (q : {q : Nat.Primes // q.1 ≠ p}) (h : vec_2 D.n ℚ_[q.1.1]), uniform_diophantine_structural_data.bounded_representation_data D q.1.1 h → ∃ τ ∈ e.good_p_adic_elements,
    (∀ q', q' ≠ q → τ.map (· q') = 1) ∧ ∀ (x : vec_2 D.n ℚ_[q.1.1]) (i : ℤ), ad D.L _ h *ᵥ x = (i : ℚ_[q.1.1]) • x →
      τ.map (· q) *ᵥ x = (q.1.1 : ℚ_[q.1.1]) ^ (c * i) • x
def self_referential_property : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => (∀ P : triplet_structure e, P.base_change_data → approximable_by_witness P P ∧ (∃ E c x, shift_le_x (⟨P.y, P.a, E⟩ : triplet_structure e) c x 1) ∧
    (∃ Q b, approximable_by_witness P Q ∧ structure_special_element_closure_congruence Q 1 b) ∧ ∀ k ∈ unit_approximation_set D p 3, approximable_by_witness P (P.mul_preservation k) → k = 1) ∧
  (∀ P Q : triplet_structure e, (Eq P Q → Eq Q P) ∧ (approximable_by_witness P Q → approximable_by_witness Q P ∧ (∀ T, approximable_by_witness Q T ∨ Eq Q T → approximable_by_witness P T) ∧
    ∀ η ∈ transfer_structure_congruence D p, approximable_by_witness (P.mul_preservation η) (Q.mul_preservation η))) ∧
  ∀ (P : triplet_structure e) c x h, shift_le_x P c x h → (∀ η ∈ e.good_p_adic_elements, ∃ c' x' h', shift_le_x (P.mul_preservation η) c' x' h') ∧ (∀ Q c' x' h', approximable_by_witness P Q → shift_le_x Q c' x' h' →
      ∃ x'' h'', shift_le_x Q c x'' h'' ∧ ∀ f, e.v.ν (x'' f - x f).1 < 1) ∧ (∀ x', (∀ f, e.v.ν (x' f - x f).1 < 1) → ∀ h',
      ∃ Q, approximable_by_witness P Q ∧ shift_le_x Q c x' h') ∧ (∀ Q, approximable_by_witness P Q → shift_le_x Q c x h → Eq P Q) ∧
    ∀ η ∈ e.good_p_adic_elements, ∀ c' x' h', shift_le_x (P.mul_preservation η) c' x' h' → ∃ k ∈ algebraic_group_decomposition.G e.H ⊤ e.w.V.toSubring, strict_weight_vanishing e.H e.μ k ∧ h = h' * k
def coherence_axiom : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {_ _ p _} e _ => (∀ P Q : triplet_structure e, approx_pair_polynomial_approximation_bounds_2 P Q → approx_pair_polynomial_approximation_bounds_2 Q P ∧ (∀ T, approx_pair_polynomial_approximation_bounds_2 Q T ∨ Eq Q T → approx_pair_polynomial_approximation_bounds_2 P T) ∧
    (∀ η ∈ e.good_p_adic_elements, approx_pair_polynomial_approximation_bounds_2 (P.mul_preservation η) (Q.mul_preservation η)) ∧ (∀ g, approx_pair_polynomial_approximation_bounds_2 (P.apply_group_element_at_index g) (Q.apply_group_element_at_index g)) ∧
    ∀ c x h c' x' h', shift_le_x P c x h → shift_le_x Q c' x' h' → IsUnit h → strict_weight_vanishing e.H e.μ (h⁻¹ * h') → Eq P Q) ∧
  ∀ (P : triplet_structure e) h b, structure_special_element_closure_congruence P h b → approx_pair_polynomial_approximation_bounds_2 P P ∧ (∃ k ∈ algebraic_group_decomposition.G e.H ⊤ e.W.toSubring, h⁻¹ * b * h.map e.σ = k * e.H.nat_poly_bound_growth_bound_predicates e.μ e.ϖ) ∧
    (∀ η ∈ e.good_p_adic_elements, ∃ h', structure_special_element_closure_congruence (P.mul_preservation η) h' b ∧ e.equivalence_mod_G h h') ∧
    (∀ g ∈ algebraic_group_decomposition.G e.H ⊤ ⊤, structure_special_element_closure_congruence (P.apply_group_element_at_index g) (g * h) (g * b * (g.map e.σ)⁻¹)) ∧
    (∀ Q h' b', structure_special_element_closure_congruence Q h' b' → (approx_pair_polynomial_approximation_bounds_2 P Q → b = b' ∧ e.equivalence_mod_G h h') ∧ (approximable_by_witness P Q → ∃! g, g ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ ∧ approx_pair_polynomial_approximation_bounds_2 P (Q.apply_group_element_at_index g))) ∧
    ∀ Z, main_arithmetic_geometry_results e.H e.μ ⊤ Z → (∀ i, e.v.ν (Z i) ^ (p - 1) < (p : ℝ)⁻¹) →
      ∃ Q c x h', approx_pair_polynomial_approximation_bounds_2 P Q ∧ shift_le_x Q c x h' ∧ strict_weight_vanishing e.H e.μ (h'⁻¹ * (e.C h * ex e.H Z))
def equivariant_polynomial_functor_property : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun e _ => ∀ (f : ℕ) (P : triplet_structure e), (∀ c x h, shift_le_x P c x h → ∃ P', compatible_data (e.v.σ ^ f) P P') ∧
  ∀ P', compatible_data (e.v.σ ^ f) P P' → (∀ Q Q', compatible_data (e.v.σ ^ f) Q Q' → (Eq P Q → Eq P' Q') ∧ (approximable_by_witness P Q → approximable_by_witness P' Q') ∧ (approx_pair_polynomial_approximation_bounds_2 P Q → approx_pair_polynomial_approximation_bounds_2 P' Q')) ∧
    (∀ η ∈ e.good_p_adic_elements, compatible_data (e.v.σ ^ f) (P.mul_preservation η) (P'.mul_preservation η)) ∧
    (∀ g, compatible_data (e.v.σ ^ f) (P.apply_group_element_at_index g) (P'.apply_group_element_at_index (g.map (e.σ ^ f : e.K ≃+* e.K)))) ∧
    (∀ P'', compatible_data e.v.σ P' P'' → compatible_data (e.v.σ ^ (f + 1)) P P'') ∧
    ∀ h b, structure_special_element_closure_congruence P h b → structure_special_element_closure_congruence P' (h.map (e.σ ^ f : e.K ≃+* e.K)) (b.map (e.σ ^ f : e.K ≃+* e.K))
def telescoping_average_bound : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e c => ∀ (M N : ℕ) γ θ (ι : Type) (s : Finset ι) (P : ι → triplet_structure e) (a : ι → sq_matrix D.n (contraction_like_map p)),
  OpSubgroupStructure p M → (M * N * p) ^ c < s.card → θ ∈ transfer_structure_congruence D p → (∀ i ∈ s, normalized_ratio_power (P i) γ ∧ approximable_by_witness (P i) ((P i).mul_preservation θ) ∧
    a i ∈ transfer_structure_congruence D p ∧ unit_norm_condition_p_adic_valuation_galois_2 1 ((a i)⁻¹ * γ * a i) ∧ unit_norm_condition_p_adic_valuation_galois_2 N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ unit_approximation_set D p M,
      let η := a i * κ * (a j)⁻¹
      η ∈ e.good_p_adic_elements ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ approximable_by_witness ((P i).mul_preservation η) (P j)
def extension_existence_property : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun e _ => ∀ Λ (P : triplet_structure e) h b h', structure_special_element_closure_congruence P h b → e.equivalence_mod_G h h' → h' ∈ algebraic_group_decomposition.G e.H Λ ⊤ →
  (∃ k ∈ algebraic_group_decomposition.G e.H Λ e.W.toSubring, h'⁻¹ * b * h'.map e.σ = k * e.H.nat_poly_bound_growth_bound_predicates e.μ e.ϖ) → ∃ Δ : uniformizer_structure Λ P, Δ.h = h'

def is_maximal_toroidal_subalgebra (D : data_bundle_almost_complex_lattice_automorphic) (𝔱 : nat_le_mul_class D.n) (x : vec_2 D.n ℝ) : Prop := D.good_sequence_properties 𝔱 x ∧ ∀ b, b ∈ 𝔱 ↔ ∀ a ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0
def is_toroidal_homomorphism (D : data_bundle_almost_complex_lattice_automorphic) (𝔱 : nat_le_mul_class D.n) (δ : sq_matrix D.n ℚ) : Prop := D.Hom D δ ∧ δ.det ≠ 0 ∧ ∀ a ∈ 𝔱, δ *ᵥ a = a
def auxiliary_predicate_property (S : zeta_measure_structure) : Prop := ∀ D, Top.is_zero_or_monomial D → ∃ (c : ℕ) (ζ : ℂ), 0 < c ∧ IsAlgebraic ℚ ζ ∧ ∀ p (v : rule_entry p) x 𝔱 (f : ℕ) u,
  c < p → v.σ ζ = ζ → c ∣ f → is_maximal_toroidal_subalgebra D 𝔱 x →
  (S.C D).is_Galois_equivariant_pair (v.σ ^ f) x x u → ∃ δ, is_toroidal_homomorphism D 𝔱 δ ∧ IsIntegral ℤ ((p : ℚ) ^ f • δ) ∧ ∀ M, OpSubgroupStructure p M → Eqv p M δ (map_int_to_rat (u M))
def lift_decomposition_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (r₀ : ℕ), 0 < r₀ → ∃ c : ℕ, 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] x 𝔱 δ' (g : sq_matrix D.n (contraction_like_map p)) (f : ℕ),
  0 < f → is_maximal_toroidal_subalgebra D 𝔱 x → is_toroidal_homomorphism D 𝔱 δ' → Lie.is_good_transform D.L g → (∀ a ∈ 𝔱, (g *ᵥ fun i _ => (a i : ℚ_[_])) = fun i _ => (a i : ℚ_[_])) →
  g ^ f = semiconj_map p δ' → ∃ δ, is_toroidal_homomorphism D 𝔱 δ ∧ δ ^ f = δ' ^ c ∧ ∀ q, q.1.1 ∣ r₀ → (semiconj_map p δ).map (· q) = (g ^ c).map (· q)
def subgroup_intersection_property (S : zeta_measure_structure) : Prop := ∀ D, Top.is_zero_or_monomial D → ∀ x k, (S.C D).monotone_predicate_le k x → D.matrix_entrywise_bounded_analytic x → ∀ (l : ℕ), l.Prime → ∃ m : ℕ, ∀ j ≥ m,
  ∀ a, cast_vec_int_to_rat a ∈ D.minimal_sub_object x → ∃ σ u, (∀ b ∈ k, σ b = b) ∧ (S.C D).is_Galois_equivariant_pair σ x x u ∧
    congruent_mod_n (l ^ (2 * j - m)) (u (l ^ (2 * j))) (1 + (l : ℤ) ^ j • ad D.L ℤ a)

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
