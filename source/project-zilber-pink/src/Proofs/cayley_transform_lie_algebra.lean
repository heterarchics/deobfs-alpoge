import Proofs.p_adic_galois_framework
import Proofs.galois_descent_valuation_6
import Proofs.semisimple_lie_structure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_algebra_padic_definitions
open Matrix Complex Polynomial
open p_adic_galois_framework (hermitian_complex_structure structure_special_element_closure_congruence pos_sqrt_matrix shifted_lattice_map ev specialization_condition_p_adic_galois_framework)
open expressible_by_small_shifted_circuit (stabilizer_of_coloring One scaling_factor_existence)
open frobenius_lift_framework (rule_entry)
open Lie (commutator_x is_good_transform)
open NormedSpace (exp)

def compatible_data {V : Type} [Sub V] (B : V → V → V) : V → V → Prop := Relation.ReflTransGen fun x y => B x y = y - x ∨ B x y = x - y
variable {n m : ℕ}
abbrev le_pow_base_bound (α : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℂ := α.map Rat.cast
def filter_mul_step (y : vec_2 n ℝ) : vec_2 n ℂ := -I • unit_conjugate y
def over_implies (A : sq_matrix n ℂ) (z : ℂ) : sq_matrix n ℂ := 1 + (z - 1) • (2 : ℂ)⁻¹ • (A ^ 2 + A) + (z⁻¹ - 1) • (2 : ℂ)⁻¹ • (A ^ 2 - A)
def e_map_i_idempotent (Q : hermitian_complex_structure n ℂ) (A : sq_matrix n ℂ) : ℂ := MvPolynomial.eval (fun i => A i.1 i.2) Q
def reduce_mod_p_to_complex {p : ℕ} [Fact p.Prime] (j : ℚ_[p] →+* ℂ) (a : sq_matrix n ℤ_[p]) : sq_matrix n ℂ := (pos_sqrt_matrix a).map j
def spectral_torsion_free (g : sq_matrix n ℂ) : Prop := ∀ z ∈ Subgroup.closure {z : ℂˣ | z.1 ∈ spectrum ℂ g}, IsOfFinOrder z → z = 1
section
variable (L : structure_alt_jac n)
def ad_cubed_eq_ad (x : vec_2 n ℂ) : Prop := ad L ℂ x ^ 3 = ad L ℂ x
def admissible_automorphism : Submonoid (sq_matrix n ℂ) := .closure (Set.range fun a => exp (ad L ℂ a))
def definable_by_bounded_degree_polynomials {r : ℕ} (e f : Fin r → vec_2 n ℂ) (σ : ℂ ≃+* ℂ) (a : vec_2 n ℂ) : Prop := ∀ i, commutator_x L ℂ a (σ ∘ e i) = 0 ∧ commutator_x L ℂ a (σ ∘ f i) = 0
structure lie_algebra_data (μ : vec_2 n ℂ) (k : ℕ) {d : ℕ} (R : sq_matrix d (hermitian_complex_structure n ℂ)) (lifted_derivation_apply : vec_2 n ℂ →ₗ[ℂ] sq_matrix d ℂ) : Prop where
  mul : ∀ g ∈ admissible_automorphism L, ∀ h, R.map (e_map_i_idempotent · (g * h)) = R.map (e_map_i_idempotent · g) * R.map (e_map_i_idempotent · h)
  lie : ∀ a b, lifted_derivation_apply (commutator_x L ℂ a b) = lifted_derivation_apply a * lifted_derivation_apply b - lifted_derivation_apply b * lifted_derivation_apply a
  ex : ∀ a, R.map (e_map_i_idempotent · (exp (ad L ℂ a))) = exp (lifted_derivation_apply a)
  wt : ∀ (P P' : sq_matrix n ℂ) a x (q : ℂ[X]) h, P' * P = 1 → P * diagonal a * P' ∈ admissible_automorphism L → ad L ℂ h = P * diagonal x * P' →
    (∀ J : Fin k → Fin n, q.eval (∏ s, a (J s)) = ∑ s, x (J s)) → aeval (R.map (e_map_i_idempotent · (P * diagonal a * P'))) q = lifted_derivation_apply h
  top : (k : ℂ) ∈ spectrum ℂ (lifted_derivation_apply μ) ∧ ∀ x, ad_cubed_eq_ad L x → (ad L ℂ x ^ 2).trace = (ad L ℂ μ ^ 2).trace → (k : ℂ) ∈ spectrum ℂ (lifted_derivation_apply x) →
    compatible_data (commutator_x L ℂ) μ x
end

def unit_congruence_implies_property : Prop := ∀ (n p : ℕ) [Fact p.Prime] (j : ℚ_[p] →+* ℂ) (a : sq_matrix n ℤ_[p]), (∀ i i', (2 * p : ℤ_[p]) ∣ (a - 1) i i') → spectral_torsion_free (reduce_mod_p_to_complex j a)
def auxiliary_condition_b : Prop := ∀ (n p : ℕ) [Fact p.Prime] (j : ℚ_[p] →+* ℂ) (𝒮 : Set (sq_matrix n ℤ_[p])) (Q : hermitian_complex_structure n ℂ), (∀ a ∈ 𝒮, e_map_i_idempotent Q (reduce_mod_p_to_complex j a) = 0) →
  (∀ a, (∀ m : ℕ, ∃ b ∈ 𝒮, ∀ i i', (p : ℤ_[p]) ^ m ∣ a i i' - b i i') → e_map_i_idempotent Q (reduce_mod_p_to_complex j a) = 0) ∧
  ∀ Θ, (∀ Q', (∀ a ∈ 𝒮, ev (RingHom.id _) Q' (pos_sqrt_matrix a) = 0) → shifted_lattice_map j Q' Θ) → ∀ t : ℂ, e_map_i_idempotent Q (exp (t • Θ)) = 0
def dual_galois_extension_property : Prop := ∀ (n : ℕ) (Φ : ℕ ⊕ ℕ → MvPolynomial (Fin n) ℂ) (𝔞 : Ideal (MvPolynomial (Fin n) ℂ)) (c : ℕ ⊕ ℕ → ℂ),
  (∀ j, Φ (.inl j) = ∑ i, .X i ^ j) → (∀ F, MvPolynomial.aeval Φ F ∈ 𝔞 → MvPolynomial.eval c F = 0) →
  ∃ x, (∀ f ∈ 𝔞, MvPolynomial.eval x f = 0) ∧ ∀ s, MvPolynomial.eval x (Φ s) = c s
def lie_bound_existence : Prop := ∀ r (A : Matrix (Fin r) (Fin r) ℤ), Lie.finite_type_cartan_matrix A → ¬ (Aᵀ = A ∧ 2 ≤ r) → ∃ μ₀, ∀ μ, Lie.dominant_weight_condition A μ → μ ≠ 0 → Lie.W_x_T_l A μ μ₀

def group_action_symmetry_axiom : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, (∀ g ∈ admissible_automorphism D.L, is_good_transform D.L g ∧ g⁻¹ ∈ admissible_automorphism D.L ∧ ∀ x, ad_cubed_eq_ad D.L x → compatible_data (commutator_x D.L ℂ) x (g *ᵥ x)) ∧
  (∀ y ∈ D.X, ad_cubed_eq_ad D.L (filter_mul_step y) ∧ compatible_data (commutator_x D.L ℂ) (filter_mul_step D.y₀) (filter_mul_step y)) ∧ ∀ x x', compatible_data (commutator_x D.L ℂ) x x' → compatible_data (commutator_x D.L ℂ) x' x ∧ (ad_cubed_eq_ad D.L x → ad_cubed_eq_ad D.L x')
def existence_axiom : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) μ, ad_cubed_eq_ad D.L μ → ∃ k d R lifted_derivation_apply, lie_algebra_data D.L μ k (d := d) R lifted_derivation_apply
def invariance_axiom : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) g, is_good_transform D.L g → spectral_torsion_free g → g ∈ admissible_automorphism D.L
def list_extension_existence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (d : ℕ) (lifted_derivation_apply : vec_2 D.n ℂ →ₗ[ℂ] sq_matrix d ℂ) x x', (∀ a b, lifted_derivation_apply (commutator_x D.L ℂ a b) = lifted_derivation_apply a * lifted_derivation_apply b - lifted_derivation_apply b * lifted_derivation_apply a) →
  (∀ Q, p_adic_galois_framework.structure_involution_properties D Q → MvPolynomial.aeval x Q = MvPolynomial.aeval x' Q) → ∀ t : ℂ, (exp (t • lifted_derivation_apply x)).trace = (exp (t • lifted_derivation_apply x')).trace
def adjoint_existence : Prop := ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) α, (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) → Function.Injective α.mulVec →
  Top.complex_structure_matrix D' (LinearMap.range α.mulVecLin) → ∃ β : Matrix (Fin D.n) (Fin D'.n) ℂ, β * le_pow_base_bound α = 1 ∧
    ∀ x, β * ad D'.L ℂ x = ad D.L ℂ (β *ᵥ x) * β
def jet_uniqueness_up_to_twist : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) E r A (P : Lie.root_data_structure D.L D.y₀ E (r := r) A ⊤), ¬ (Aᵀ = A ∧ 2 ≤ r) → ∀ x x', ad_cubed_eq_ad D.L x → ad_cubed_eq_ad D.L x' →
  (∀ σ, definable_by_bounded_degree_polynomials D.L P.e P.f σ x ↔ definable_by_bounded_degree_polynomials D.L P.e P.f σ x') → compatible_data (commutator_x D.L ℂ) x x'
def main_implication_chain_one_lie_algebra_padic_definitions : Prop := lie_adjoint_and_bilinear_forms.rational_point_approximation_bound → group_action_symmetry_axiom → lie_bound_existence → jet_uniqueness_up_to_twist
def embedding_with_submodule_structure : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) E r A (P : Lie.root_data_structure D.L D.y₀ E (r := r) A ⊤), Lie.matrix_entrywise_bounded_analytic E → D.y₀ ≠ 0 → Lie.Ab A (Set.range P.μ) →
  ∃ (D' : data_bundle_almost_complex_lattice_automorphic) (α : _), Top.morphism_data_spectral_diophantine_framework D D' α 0 ∧ Function.Injective α.mulVec ∧ Nonempty (Top.main_hypothesis_bundle_derivation_property_equivalence D' E) ∧ Lie.finite_dg_structure D'.L ∧
    (∀ σ, ∃ K : Submodule ℂ (vec_2 D'.n ℂ), (∀ x, ∀ y ∈ K, commutator_x D'.L ℂ x y ∈ K) ∧ ∀ a, le_pow_base_bound α *ᵥ a ∈ K ↔ definable_by_bounded_degree_polynomials D.L P.e P.f σ a) ∧
    ∀ c, ad D'.L ℂ c * le_pow_base_bound α = 0 → (∀ b, ad D'.L ℂ b * le_pow_base_bound α = 0 → commutator_x D'.L ℂ c b = 0) → c = 0
def adjoint_transfer_property (D D' : data_bundle_almost_complex_lattice_automorphic) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := ∀ x h h', ad_cubed_eq_ad D'.L (le_pow_base_bound α *ᵥ x) → compatible_data (commutator_x D'.L ℂ) (le_pow_base_bound α *ᵥ x) h' →
  ad D'.L ℂ h' * le_pow_base_bound α = le_pow_base_bound α * ad D.L ℂ h → (∀ b, ad D'.L ℂ b * le_pow_base_bound α = 0 → commutator_x D'.L ℂ h' b = 0) → compatible_data (commutator_x D.L ℂ) x h
def homomorphism_with_transfer : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, D.stewart_theorem_identity ⊤ D.y₀ → ∃ D' α U₀, D.Hom D' α ∧ Function.Injective α.mulVec ∧ Top.good_subspace_with_prime_rank D' U₀ ∧
  (∀ x, α *ᵥ x ∈ U₀) ∧ adjoint_transfer_property D D' α
def main_implication_chain_two_lie_algebra_padic_definitions : Prop := Lie.main_structural_properties → Lie.coefficient_valuation_transfer → Lie.abelian_or_exceptional_root_system → Top.prime_field_extension → Top.ultrafilter_limit_structure_probabilistic_independence_bounds_3 → group_action_symmetry_axiom → adjoint_existence → jet_uniqueness_up_to_twist → embedding_with_submodule_structure → homomorphism_with_transfer

def subdomain_correspondence_axiom : Prop := (∀ (D : data_bundle_almost_complex_lattice_automorphic) U y, D.stewart_theorem_identity U y → ∃ (D₁ : data_bundle_almost_complex_lattice_automorphic) (α : _), transfer_structure_congruence.respects_quadratic_scaling D₁ D ⊤ α D₁.y₀ y ∧ Function.Injective α.mulVec ∧
    U = LinearMap.range α.mulVecLin) ∧ ∀ (D₁ D : data_bundle_almost_complex_lattice_automorphic) (C₁ : D₁.galois_descent_data_approximation_admissibility) (C : D.galois_descent_data_approximation_admissibility) α y₁ y, transfer_structure_congruence.respects_quadratic_scaling D₁ D ⊤ α y₁ y →
  (∀ σ u₁ u, C₁.is_Galois_equivariant_pair σ y₁ y₁ u₁ → C.is_Galois_equivariant_pair σ y y u → canonical_submodule_pair u₁ u α α) ∧
  ∀ k, (Function.Injective α.mulVec → C.monotone_predicate_le k y → ∃ k', k ≤ k' ∧ C₁.monotone_predicate_le k' y₁) ∧
    (D₁.Hom D α → y = map_to_real_x α *ᵥ y₁ → C₁.monotone_predicate_le k y₁ → ∃ k', k ≤ k' ∧ C.monotone_predicate_le k' y)
def density_of_submonoid_orbit : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) k y (l : ℕ) [Fact l.Prime], C.monotone_predicate_le k y → ∃ ρ : (ℂ ≃+* ℂ) → sq_matrix D.n ℤ_[l],
  (∀ σ, stabilizer_of_coloring k σ → (∀ a, structure_special_element_closure_congruence C σ y y a ↔ a = ρ σ) ∧ is_good_transform D.L (ρ σ) ∧ (∀ i : ℕ, ρ (σ ^ i) = ρ σ ^ i) ∧
    ∀ u, C.is_Galois_equivariant_pair σ y y u → ∀ j i i', (l : ℤ_[l]) ^ j ∣ ρ σ i i' - u (l ^ j) i i') ∧
  ∀ (k' : Top.filtration_structure_filtration_weight_decomposition) (r m : ℕ) σ, FiniteDimensional ℚ k' → k ≤ k' → 0 < r → stabilizer_of_coloring k' σ → ∃ (q : ℕ) (v : rule_entry q), ¬ q ∣ r ∧ One v k' ∧
    ∀ i i', (l : ℤ_[l]) ^ m ∣ ρ σ i i' - ρ v.σ i i'
def integral_congruence_property (S : zeta_measure_structure) : Prop := ∀ D, Top.is_zero_or_monomial D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∀ y k, uniform_diophantine_structural_data.theta_function_properties_trace_identities_and_valuation_bounds D r₀ y → (S.C D).monotone_predicate_le k y →
  ∃ (c r : ℕ) (k' : Top.filtration_structure_filtration_weight_decomposition), 0 < r ∧ FiniteDimensional ℚ k' ∧ ∀ q (v : rule_entry q), ¬ q ∣ r → One v k' → ∃ (e N : ℕ) (δ : sq_matrix D.n ℚ),
    0 < e ∧ 0 < N ∧ is_good_transform D.L (le_pow_base_bound δ) ∧ (minpoly ℚ δ).Separable ∧ (∀ b ∈ scaling_factor_existence δ, ‖b‖ = 1 ∧ IsIntegral ℤ (q ^ c * b)) ∧
    ∀ (l : ℕ) [Fact l.Prime] (j : ℚ_[l] →+* ℂ) a, l ≠ q → structure_special_element_closure_congruence (S.C D) v.σ y y a → ∃ W ∈ admissible_automorphism D.L, W * le_pow_base_bound δ ^ e = reduce_mod_p_to_complex j a ^ N * W
def main_implication_chain_three_lie_algebra_padic_definitions : Prop := transfer_structure_congruence.diophantine_approximation_and_covering → expressible_by_small_shifted_circuit.unit_eigenvalue_condition → expressible_by_small_shifted_circuit.exists_torsion_bound → expressible_by_small_shifted_circuit.base_data_existence_prop → unit_congruence_implies_property → invariance_axiom → ∀ S, diophantine_valuation_approximation.existence_with_prime_r0 S → integral_congruence_property S
def radius_growth_property (S : zeta_measure_structure) : Prop := ∀ D, Top.is_zero_or_monomial D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∀ y k, uniform_diophantine_structural_data.theta_function_properties_trace_identities_and_valuation_bounds D r₀ y → (S.C D).monotone_predicate_le k y →
  ∀ (l : ℕ) [Fact l.Prime] (j : ℚ_[l] →+* ℂ), ∃ h, compatible_data (commutator_x D.L ℂ) (filter_mul_step y) h ∧ ∀ Q,
    (∀ σ a, stabilizer_of_coloring k σ → structure_special_element_closure_congruence (S.C D) σ y y a → e_map_i_idempotent Q (reduce_mod_p_to_complex j a) = 0) → ∀ z, z ≠ 0 → e_map_i_idempotent Q (over_implies (ad D.L ℂ h) z) = 0
def main_hypothesis_bundle_lie_algebra_padic_definitions : Prop := expressible_by_small_shifted_circuit.exists_torsion_bound → expressible_by_small_shifted_circuit.finite_torsion_subsets_from_roots → unit_congruence_implies_property → auxiliary_condition_b → dual_galois_extension_property → group_action_symmetry_axiom → existence_axiom → invariance_axiom → list_extension_existence → density_of_submonoid_orbit → ∀ S, integral_congruence_property S → specialization_condition_p_adic_galois_framework S → radius_growth_property S
def conjugation_vanishing_property (S : zeta_measure_structure) : Prop := ∀ D y k, (S.C D).monotone_predicate_le k y → ∀ (l : ℕ) [Fact l.Prime] (j : ℚ_[l] →+* ℂ), ∃ (s : ℕ) (Z : Fin s → vec_2 D.n ℂ)
  (g : sq_matrix D.n ℂ), (∀ i, Z i ∈ Submodule.span ℂ (unit_conjugate '' (real_span_lie (D.minimal_sub_object y) : Set (vec_2 D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
  g = (List.ofFn fun i => D.e2 (Z i)).prod ∧ ∀ (A : sq_matrix D.n ℚ) (Q : hermitian_complex_structure D.n ℂ), (∀ a, A *ᵥ a ∈ D.shift_deriv (D.minimal_sub_object y)) →
    (∀ σ a, stabilizer_of_coloring k σ → structure_special_element_closure_congruence (S.C D) σ y y a → e_map_i_idempotent Q (reduce_mod_p_to_complex j a * le_pow_base_bound A) = 0) →
    ∀ z : ℂ, z ≠ 0 → e_map_i_idempotent Q (g * (1 + (z - 1) • D.filter_add_step y + (z⁻¹ - 1) • D.pm y) * g⁻¹ * le_pow_base_bound A) = 0
def main_theorem_statement_lie_algebra_padic_definitions : Prop := transfer_structure_congruence.step_2_commutator_property → transfer_structure_congruence.diophantine_approximation_and_covering → ring_homomorphism_properties → uniform_diophantine_structural_data.prime_existence_in_cover → group_action_symmetry_axiom → subdomain_correspondence_axiom → density_of_submonoid_orbit → homomorphism_with_transfer → ∀ S, radius_growth_property S → conjugation_vanishing_property S
def property_implies_conclusion : Prop := ∀ S, conjugation_vanishing_property S → uniform_diophantine_structural_data.unipotent_approximation_property S

end almost_complex_lattice_automorphic.lie_algebra_padic_definitions
