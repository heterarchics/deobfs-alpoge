import Proofs.witt_filtration_decomposition
import Proofs.inductive_admissibility_conditions
import Proofs.ad_invariant_decomposition

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition
open almost_complex_lattice_automorphic Matrix MvPolynomial Finset
open almost_complex_lattice_automorphic.Lie (root_data_structure matrix_entrywise_bounded_analytic)
open almost_complex_lattice_automorphic.Top (filtration_structure_filtration_weight_decomposition morphism_data_spectral_diophantine_framework)
open almost_complex_lattice_automorphic.W (integrality_conditions_main irreducibility_and_nonzero theta_functoriality)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation (map_ofReal_formula)
open almost_complex_lattice_automorphic.LT.M (normal_basis_data)
def separable_property (F G : Sc) : Prop := fast_growing_structure F ∧ ∀ R, iterate_99 F R ≤ G R
def local_data_structure_weight_decomposition_proximity (F G : Sc) : Prop := fast_growing_structure F ∧ ∀ R, one_le_pow_2 (iterate_99 F) R ≤ G R
variable (F : Sc)
def lie_bound_existence : Prop := ∀ R (σ : Type) [Fintype σ] [DecidableEq σ], growth_param_conditions R → Fintype.card σ ≤ R → (∀ (𝓔 : Set (MvPolynomial σ ℂ)) x, (∀ P ∈ 𝓔, analytic_path_structure R P) →
  {y | ∀ P ∈ 𝓔, eval y P = 0}.Countable → (∀ P ∈ 𝓔, eval x P = 0) → vector_weight_support (F R) x) ∧
  ∀ (M : Matrix σ σ ℂ) (l : ℂ) x, theta_function_properties_trace_identities_and_valuation_bounds R M → x ≠ 0 → M *ᵥ x = l • x → vanishing_ideal_cone_geometry (F R) l
def sc_algebraic_structure_property : Prop := ∀ R (E : filtration_structure_filtration_weight_decomposition), growth_param_conditions R → bounded_moment_condition R E → FiniteDimensional ℚ E ∧ Module.finrank ℚ E ≤ F R ∧
  (∃ K : normal_basis_data E, K.d ≤ F R ∧ vector_weight_support (F R) K.a ∧ vector_weight_support (F R) K.b) ∧
  (∀ (K : normal_basis_data E) (w : Fin K.d → ℝ), (∀ t, ∀ x ∈ E, (K.s t x).im = 0) → (∀ t, w t ≠ 0) → ∃ x ∈ E, vanishing_ideal_cone_geometry (F R) x ∧ ∀ t, 0 < w t * (K.s t x).re) ∧
  (matrix_entrywise_bounded_analytic E → (∀ E' : filtration_structure_filtration_weight_decomposition, (∀ x, x ∈ E' ↔ x ∈ E ∧ star x = x) → bounded_moment_condition (F R) E') ∧
    (∃ α ∈ E, vanishing_ideal_cone_geometry (F R) α ∧ star α = -α ∧ ∀ σ τ : fixed_weight_structure, σ α = τ α → ∀ x ∈ E, σ x = τ x) ∧
    ∃ θ ∈ E, vanishing_ideal_cone_geometry (F R) θ ∧ IsIntegral ℤ θ ∧ star θ = θ ∧ (∀ σ ρ : fixed_weight_structure, σ θ = ρ θ → LT.A.transcendental_witness E σ ρ) ∧
      ∃ T : Finset fixed_weight_structure, #T ≤ F R ∧ (∀ ρ : fixed_weight_structure, ∃ σ ∈ T, σ θ = ρ θ) ∧ ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ)
def sc_eigenspace_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) 𝔱 y, D.good_sequence_properties 𝔱 y → D.exists_commute 𝔱 = 𝔱 →
  let W := fun (l : vec_2 D.n ℚ → ℂ) (x : vec_2 D.n ℂ) => ∀ a ∈ 𝔱, ad D.L ℂ (unit_conjugate (int_to_rat_coe a)) *ᵥ x = l a • x
  (∀ x, W 0 x ↔ x ∈ cons_bit 𝔱) ∧ ⊤ ≤ Submodule.span ℂ {x | ∃ l, W l x} ∧ ∀ l x, W l x → x ≠ 0 → (∀ a ∈ 𝔱, star (l a) = -l a) ∧
    (x ∉ cons_bit 𝔱 → ∀ x', W l x' → ∃ c : ℂ, x' = c • x)
def sc_nilpotent_element_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R (U : nat_le_mul_class D.n), bounded_by_s_class R D.L → bounded_sum_inductive R U → U ≤ D.exists_commute U → ∀ x ∈ cons_bit U, ad D.L ℂ x ^ 3 = -ad D.L ℂ x → vector_weight_support (F R) x
def equivariant_basis_transfer : Prop := ∀ n m (L : structure_alt_jac n) (L' : structure_alt_jac m) (α : Matrix (Fin m) (Fin n) ℚ) J J' E r (A : main_hypothesis_structure_hypothesis_chains_and_bounded_existence r) U (P : root_data_structure L J E A U),
  (∀ x, α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α) → map_to_real_x α * ad L ℝ J = ad L' ℝ J' * map_to_real_x α → (∀ i, map_ofReal_formula α *ᵥ P.e i ≠ 0) → ∀ U', U.map α.mulVecLin = U' →
  ∃ P' : root_data_structure L' J' E A U', P'.μ = P.μ ∧ (P.normalization_structure → P'.normalization_structure) ∧ ∀ i, P'.e i = map_ofReal_formula α *ᵥ P.e i ∧ P'.f i = map_ofReal_formula α *ᵥ P.f i
def integral_basis_change : Prop := ∀ (D H : data_bundle_almost_complex_lattice_automorphic) R (φ : Matrix (Fin D.n) (Fin H.n) ℚ) y, bounded_by_s_class R D.L → φ.rank = H.n →
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) → bounded_sum_inductive R (LinearMap.range φ.mulVecLin) → vector_weight_support R y → ad D.L ℝ (y - integrality_conditions_main φ H.y₀) * map_to_real_x φ = 0 →
  ∃ (H' : data_bundle_almost_complex_lattice_automorphic) (β : _) (β' : _) (φ' : Matrix (Fin D.n) (Fin H'.n) ℤ), H'.matroid_isomorphism H β ∧ H.matroid_isomorphism H' β' ∧ β * β' = 1 ∧ β' * β = 1 ∧ integrality_conditions_main β H'.y₀ = H.y₀ ∧
    bounded_integral_element_bounded_integrality H' (F R) ∧ theta_function_properties_trace_identities_and_valuation_bounds (F R) φ' ∧ φ'.map (Int.cast : ℤ → ℚ) = φ * β ∧ ∀ x, cast_vec_int_to_rat x ∈ LinearMap.range φ.mulVecLin ↔ ∃ z, x = φ' *ᵥ z
def product_lattice_decomposition : Prop := ∀ R m (H : Fin m → data_bundle_almost_complex_lattice_automorphic), growth_param_conditions R → m ≤ R → (∀ j, bounded_integral_element_bounded_integrality (H j) R) → ∃ D ι π, Top.U.transfer_structure_transfer_structure_and_integral_closure D H ι π ∧ bounded_integral_element_bounded_integrality D (F R) ∧
  ∀ j, neighborhood_structure (F R) (ι j) ∧ neighborhood_structure (F R) (π j)
def nonzero_basepoint_extension : Prop := property_holds_on_set fun D E _ A P R => D.y₀ ≠ 0 → Lie.Ab A (Set.range P.μ) → ∃ D' α, morphism_data_spectral_diophantine_framework D D' α 0 ∧ neighborhood_structure (F R) α ∧ bounded_integral_element_bounded_integrality D' (F R) ∧
  ∃ r', 2 ≤ r' ∧ ∃ P' : root_data_structure D'.L D'.y₀ E (CartanMatrix.A r') ⊤, P'.normalization_structure ∧ (∃ σ, P'.μ σ ≠ 0) ∧ multiplicative_submultiplicative (F R) P'
def bounded_fiber_count_basis_existence_decomposition : Prop := basis_diagonalization F ∧ ∀ D c 𝔱 R, good_trivialization_at_R R D c 𝔱 → {U | matrix_degree_bounded.good_submodule_condition c 𝔱 U}.encard ≤ F R
open almost_complex_lattice_automorphic.matrix_factorization_inductive hiding theta_function_properties_trace_identities_and_valuation_bounds main_hypothesis_bundle_derivations_valuations_frobenius in
def centralizer_conjugation_existence : Prop := conclusion_holds fun {r} A 𝓜 ϖ s E h ν 𝔪 => ∀ R I I' β π, growth_param_conditions R → r ≤ R → #s ≤ R → vector_weight_support R h → partition_data A 𝓜 I I' β → ∃ K K', theta_function_properties_trace_identities_and_valuation_bounds (F R) K ∧
  theta_function_properties_trace_identities_and_valuation_bounds (F R) K' ∧ (∀ I₁, I ⊆ I₁ → kl_pair_conditions E h ν (𝔪 I₁) K K') ∧ (∀ C, main_structure_valuation_subgroup_factorization (𝔪 I) C → C * K = K * C) ∧ type_one_condition ν (𝔪 I) (fun i => p_adic_field_data s (I' i) (π i)) K K' ∧
  ∀ col, full_partition_conditions A 𝓜 ϖ s col I' β π → matrix_factorization_inductive.main_hypothesis_bundle_derivations_valuations_frobenius (fun i => p_adic_field_data s (I' i) (π i)) K'
def bounded_coefficient_data (R : ℕ) (D : data_bundle_almost_complex_lattice_automorphic) : Prop := ∃ g ≤ R, ∃ m ≤ R, ∃ c : automorphic_forms_lie_algebra.group_action_separation_structure D.L D.y₀ g m, (∀ i, neighborhood_structure R (c.ρ i)) ∧ (∀ i, neighborhood_structure R (c.z i)) ∧ vector_weight_support R c.t
def coefficient_data_from_nonempty : Prop := extension_without_nonempty_condition F ∧ ∀ (D : data_bundle_almost_complex_lattice_automorphic) R, bounded_integral_element_bounded_integrality D R → irreducibility_and_nonzero D → (∃ g m, Nonempty (automorphic_forms_lie_algebra.group_action_separation_structure D.L D.y₀ g m)) → bounded_coefficient_data (F R) D
end fast_growing_bounds_algebraic.basis_existence_decomposition
