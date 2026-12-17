import Proofs.cartan_matrix_factorization
import Proofs.matrix_determinant_diophantine
import Proofs.galois_ring_automorphism
import Proofs.normal_basis_data

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_factorization_inductive
open Matrix Complex
open W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element irreducibility_and_nonzero height_growth_structure)
open matrix_determinant_diophantine_approximation (map_ofReal_formula complex_matrix_linear_combination commutes_with_all_tovs algebra_homomorphism_data growth_param_conditions exists_good_structure_data)
open LT.A (fixed_weight_structure transcendental_witness)
open LT.M (normal_basis_data)
abbrev filtration_structure_filtration_weight_decomposition := IntermediateField ℚ ℂ

def lie_algebra_diagonalization_property : Prop := ∀ r (A : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (integer_vector r)), Lie.finite_type_cartan_matrix A → Aᵀ = A → 2 ≤ r → (∀ μ ∈ 𝓜, Lie.dominant_weight_condition A μ) →
  (∃ μ ∈ 𝓜, μ ≠ 0) → ∃ (e : Fin r ≃ Fin r) (f : integer_vector r → integer_vector r), (∀ μ ∈ 𝓜, Lie.W_x_T_l (A.submatrix e e) (μ ∘ e) (f μ)) ∧
    root_system_properties_root_system_killing_form (A.submatrix e e) (f '' 𝓜)

section
variable (D : data_bundle_almost_complex_lattice_automorphic) (J : vec_2 D.n ℝ) (E : filtration_structure_filtration_weight_decomposition) {ι : Type} [Fintype ι] [DecidableEq ι] (h : ι → ℂ) (ν : fixed_weight_structure → ι → ℤ)
  (𝔪 : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation ι)) (ρ : vec_2 D.n ℂ →ₗ[ℂ] algebraic_structure_data_centralizer_adjoin_approximation ι)
structure algebraic_conditions : Prop where
  mem : J ∈ D.X ∧ Lie.matrix_entrywise_bounded_analytic E ∧ theta_function_properties_trace_identities_and_valuation_bounds 𝔪 ∧ ∀ p, h p ∈ E ∧ star (h p) = h p ∧ h p ≠ 0
  lie : ∀ x y, ρ (ad D.L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  matrix_eq_entrywise : ∀ k, entries_in_ring E (ρ (Pi.single k 1))
  ad_L_anticommutes_with : ∀ x, (ρ x)ᴴ * diagonal h + diagonal h * ρ (star x) = 0
  inj : ∀ x, (∀ σ : fixed_weight_structure, ρ (σ ∘ x) = 0) → x = 0
  ran : ∀ x, ρ x ∈ 𝔪
  lift : ∀ X ∈ 𝔪, ∃ x, ρ x = X ∧ ∀ σ : fixed_weight_structure, transcendental_witness E σ (.refl ℂ) ∨ ρ (σ ∘ x) = 0
  eigenvalue_equation_for_P_e : ∀ (σ : fixed_weight_structure) x, ρ (ad D.L ℂ (σ.symm ∘ unit_conjugate J) *ᵥ x) = σ.symm I • (ρ x * digit_weighted_with_piecewise_gamma (ν σ) - digit_weighted_with_piecewise_gamma (ν σ) * ρ x)
variable {D}
def local_data_structure_p_adic_valuation_galois_2 (T : algebraic_structure_data_centralizer_adjoin_approximation ι) (t : sq_matrix D.n ℚ) : Prop := ∀ x, ρ (map_ofReal_formula t *ᵥ x) * T = T * ρ x
def matrix_conjugate (K K' : algebraic_structure_data_centralizer_adjoin_approximation ι) : vec_2 D.n ℂ →ₗ[ℂ] algebraic_structure_data_centralizer_adjoin_approximation ι := LinearMap.mulLeft ℂ K' ∘ₗ LinearMap.mulRight ℂ K ∘ₗ ρ
variable {m : ℕ} (β : Matrix ι (Fin m) ℂ) (ϱ : Fin D.n → sq_matrix m ℚ) (ψ a : sq_matrix m ℚ) (z : sq_matrix m ℝ) (n : fixed_weight_structure → ℤ)
def point_satisfies_conditions (X : algebraic_structure_data_centralizer_adjoin_approximation ι) (c : sq_matrix m ℚ) : Prop := β * map_ofReal_formula c = X * β
def eval2_hom_from_subring (y : vec_2 D.n ℝ) : sq_matrix m ℝ := (2 : ℝ) • ∑ k, y k • over_morphism_component_properties (ϱ k) + z
structure main_structure_graded_algebra_evaluation_complex : Prop where
  matrix_int_to_zmod : algebraic_conditions D J E h ν 𝔪 ρ ∧ ∀ C, main_structure_valuation_subgroup_factorization 𝔪 C → ∃ c : ℂ, C = c • 1
  fr : ∃ (K : normal_basis_data E) (γ : Matrix (Fin m) ι ℂ) (α δ : ℂ), entries_in_ring E β ∧ entries_in_ring E γ ∧
    (∀ t u, β.map (K.s t) * γ.map (K.s u) = if t = u then 1 else 0) ∧ ∑ t, (γ * β).map (K.s t) = 1 ∧
    map_ofReal_formula ψ = ∑ t, (βᴴ * diagonal (δ • h) * β).map (K.s t) ∧ point_satisfies_conditions β (α • 1) a ∧ α ∈ E ∧ δ ∈ E ∧ star α = -α ∧ star δ = -δ ∧
    (∀ σ τ : fixed_weight_structure, σ α = τ α → ∀ x ∈ E, σ x = τ x) ∧ ∀ (σ : fixed_weight_structure) p, 0 < (I * σ (δ * h p)).re * (-1) ^ (n σ + ν σ p)
  t_pow_r_eq : ∀ k, point_satisfies_conditions β (ρ (Pi.single k 1)) (ϱ k)
  integral_matrix_properties : ∀ σ : fixed_weight_structure, (∃ c : ℝ, β.map σ * z.map ofReal = (I * c) • β.map σ) ∧
    β.map σ * (eval2_hom_from_subring ϱ z J).map ofReal = I • digit_weighted_with_piecewise_gamma (fun p => 2 * n σ + 1 - 2 * ν σ p) * β.map σ
  transpose_relation : ∃ q : ℚ, 0 < q ∧ ∀ x, (complex_matrix_linear_combination ϱ x * complex_matrix_linear_combination ϱ x).trace = q * (x ⬝ᵥ transpose_relation D.L ℂ *ᵥ x)
end
def uniform_in_R (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (_ : vec_2 D.n ℝ) (_ : filtration_structure_filtration_weight_decomposition) {ι : Type} [Fintype ι] [DecidableEq ι], (ι → ℂ) → (fixed_weight_structure → ι → ℤ) →
    Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation ι) → (vec_2 D.n ℂ →ₗ[ℂ] algebraic_structure_data_centralizer_adjoin_approximation ι) → Prop) : Prop :=
  ∀ D J E (ι : Type) [Fintype ι] [DecidableEq ι] (h : ι → ℂ) ν 𝔪 ρ, algebraic_conditions D J E h ν 𝔪 ρ → P D J E h ν 𝔪 ρ
def for_all_lie_algebras (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (_ : vec_2 D.n ℝ) (_ : filtration_structure_filtration_weight_decomposition) {ι : Type} [Fintype ι] [DecidableEq ι], (ι → ℂ) → (fixed_weight_structure → ι → ℤ) →
    Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation ι) → (vec_2 D.n ℂ →ₗ[ℂ] algebraic_structure_data_centralizer_adjoin_approximation ι) → ∀ {m : ℕ}, Matrix ι (Fin m) ℂ → (Fin D.n → sq_matrix m ℚ) → sq_matrix m ℚ → sq_matrix m ℚ →
      sq_matrix m ℝ → (fixed_weight_structure → ℤ) → Prop) : Prop := ∀ D J E (ι : Type) [Fintype ι] [DecidableEq ι] (h : ι → ℂ) ν 𝔪 ρ m
  (β : Matrix ι (Fin m) ℂ) ϱ ψ a z n, main_structure_graded_algebra_evaluation_complex J E h ν 𝔪 ρ β ϱ ψ a z n → P D J E h ν 𝔪 ρ β ϱ ψ a z n

def def_main_existence_statement : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) J E r A (P : Lie.root_data_structure D.L J E (r := r) A ⊤) ϖ s col (n : fixed_weight_structure → ℤ), J ∈ D.X → Lie.matrix_entrywise_bounded_analytic E → P.normalization_structure →
  cartan_positive_definite_data A ϖ s col → (∀ σ τ : fixed_weight_structure, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) → n τ = -n σ - 1)) →
  ∃ η : Fin r → ℝ, (∀ i, (η i : ℂ) ∈ E ∧ 0 < η i * (-1) ^ P.μ (.refl ℂ) i) ∧ ∃ ρ m β ϱ ψ a z,
    main_structure_graded_algebra_evaluation_complex (m := m) J E (fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) (fun σ p => p.1 ⬝ᵥ P.μ σ) (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col Finset.univ) ρ β ϱ ψ a z n
def bounded_norm_at_origin_property : Prop := uniform_in_R fun D _ E _ _ _ h _ 𝔪 ρ => (∀ X ∈ 𝔪, entries_in_ring E X → (∃ x, ρ x = X ∧ (∀ k, x k ∈ E) ∧
      ∀ σ : fixed_weight_structure, transcendental_witness E σ (.refl ℂ) ∨ ρ (σ ∘ x) = 0) ∧ (Xᴴ * diagonal h + diagonal h * X = 0 → ∃ x, ρ (unit_conjugate (int_to_rat_coe x)) = X)) ∧
  (∀ ω ∈ commutant_of_lie_element D, ∃ f ∈ E, star f = f ∧ ∀ x, ρ (map_ofReal_formula ω *ᵥ x) = f • ρ x) ∧
  ∀ f ∈ E, star f = f → ∃ ω ∈ commutant_of_lie_element D, ∀ x, ρ (map_ofReal_formula ω *ᵥ x) = f • ρ x
def dependence_transfer_lemma : Prop := uniform_in_R fun D J E _ _ _ h ν 𝔪 ρ => (∀ K K', kl_pair_conditions E h ν 𝔪 K K' → algebraic_conditions D J E h ν 𝔪 (matrix_conjugate ρ K K')) ∧
  ∀ (h_move_result : Fin 2 → _) (U : Fin 2 → _) K K', (∀ i, OpSubgroupStructure E h ν 𝔪 (h_move_result i) (U i)) → kl_pair_conditions E h ν 𝔪 K K' → type_one_condition ν 𝔪 U K K' → irreducibility_and_nonzero D → growth_param_conditions D → exists_good_structure_data D →
    ∃ t, matrix_determinant_diophantine_approximation.involutive_structure D J t ∧ local_data_structure_p_adic_valuation_galois_2 ρ (trace_sequence (U 0)) (t 0) ∧ local_data_structure_p_adic_valuation_galois_2 (matrix_conjugate ρ K K') (trace_sequence (U 1)) (t 1)
def rank_preserving_integrality : Prop := uniform_in_R fun D J E _ _ _ h ν 𝔪 ρ => ∀ h_move_result U t, OpSubgroupStructure E h ν 𝔪 h_move_result U → local_data_structure_p_adic_valuation_galois_2 ρ (trace_sequence U) t → D.matroid_isomorphism D t → integrality_conditions_main t J = J → growth_param_conditions D →
  ∃ H φ c J', algebra_homomorphism_data D t H φ c ∧ integrality_conditions_main φ J' + c = J ∧ growth_param_conditions H ∧ exists_good_structure_data H ∧ algebraic_conditions H J' E h ν h_move_result (ρ ∘ₗ (map_ofReal_formula φ).mulVecLin)
def hypothesis_positive_definite_and_commutation : Prop := for_all_lie_algebras fun D J E _ _ _ h ν 𝔪 ρ m β ϱ ψ a z n =>
  (∀ K K', kl_pair_conditions E h ν 𝔪 K K' → main_structure_graded_algebra_evaluation_complex J E h ν 𝔪 (matrix_conjugate ρ K K') (K' * β) ϱ ψ a z n) ∧ (∀ X, entries_in_ring E X → ∃ c, point_satisfies_conditions β X c) ∧
  (∀ i j, ϱ i * ϱ j - ϱ j * ϱ i = ∑ k, (D.L.c i k j : ℚ) • ϱ k ∧ (ϱ i)ᵀ * ψ + ψ * ϱ i = 0 ∧ a * ϱ i = ϱ i * a) ∧
  (ψᵀ = -ψ ∧ ψ.det ≠ 0 ∧ aᵀ * ψ + ψ * a = 0 ∧ Irreducible (minpoly ℚ a) ∧ zᵀ * over_morphism_component_properties ψ + over_morphism_component_properties ψ * z = 0 ∧
    z ∈ Algebra.adjoin ℝ {over_morphism_component_properties a} ∧ ∃ ω ∈ commutant_of_lie_element D, (∀ i, ∑ k, ω k i • ϱ k = a * a * ϱ i) ∧ commutant_of_lie_element D ⊆ Algebra.adjoin ℚ {ω}) ∧ a ≠ 0 ∧
  (∀ c : sq_matrix m ℚ, c * a = a * c → (∀ i, c * ϱ i = ϱ i * c) → c ∈ Algebra.adjoin ℚ {a}) ∧
  (over_morphism_component_properties ψ * NormedSpace.exp ((Real.pi / 2) • eval2_hom_from_subring ϱ z J)).PosDef
def hypothesis_trace_and_rank_conditions : Prop := for_all_lie_algebras fun D J E _ _ _ h ν 𝔪 ρ m β ϱ ψ a z n => ∀ h_move_result U t e (N N' : ℕ), OpSubgroupStructure E h ν 𝔪 h_move_result U → local_data_structure_p_adic_valuation_galois_2 ρ (trace_sequence U) t →
  D.matroid_isomorphism D t → integrality_conditions_main t J = J → point_satisfies_conditions β (linear_map_lift U) e → (∀ C, (∀ X ∈ 𝔪, X * linear_map_lift U = linear_map_lift U * X → C * X = X * C) → C * linear_map_lift U = linear_map_lift U * C) →
  (∀ σ, ∀ p ∈ U, ν σ p = n σ ∨ ν σ p = n σ + 1) → (∀ X ∈ h_move_result, (X * X * linear_map_lift U).trace * N' = (X * X).trace * N) →
  (e * e = e ∧ eᵀ * ψ = ψ * e ∧ a * e = e * a ∧ ∀ x, t *ᵥ x = x ↔ (∑ k, x k • ϱ k) * e = e * ∑ k, x k • ϱ k) ∧
  (∀ c : sq_matrix m ℚ, c * a = a * c → (∀ x, t *ᵥ x = x → c * ∑ k, x k • ϱ k = (∑ k, x k • ϱ k) * c) → c * e = e * c) ∧
  ∀ y ∈ D.X, integrality_conditions_main t y = y → (eval2_hom_from_subring ϱ z y ^ 2 * over_morphism_component_properties e = -over_morphism_component_properties e ∧ ∀ v, over_morphism_component_properties e *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ (over_morphism_component_properties ψ * eval2_hom_from_subring ϱ z y) *ᵥ v) ∧
    ∀ v ∈ D.pp y, integrality_conditions_main t v = v → ((∑ k, v k • over_morphism_component_properties (ϱ k)) ^ 2 * over_morphism_component_properties e).trace * N' = ((∑ k, v k • over_morphism_component_properties (ϱ k)) ^ 2).trace * N
def adjoin_closure_property : Prop := for_all_lie_algebras fun D _ E _ _ _ h ν 𝔪 ρ m β ϱ _ a _ _ => ∀ U K K' (t : Fin 2 → sq_matrix D.n ℚ) (e : Fin 2 → sq_matrix m ℚ),
  kl_pair_conditions E h ν 𝔪 K K' → main_hypothesis_bundle_derivations_valuations_frobenius U K' → local_data_structure_p_adic_valuation_galois_2 ρ (trace_sequence (U 0)) (t 0) → local_data_structure_p_adic_valuation_galois_2 (matrix_conjugate ρ K K') (trace_sequence (U 1)) (t 1) → point_satisfies_conditions β (linear_map_lift (U 0)) (e 0) →
  point_satisfies_conditions (K' * β) (linear_map_lift (U 1)) (e 1) → ((e 0).rank = (e 1).rank ∧ (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree) ∧
  ∃ p ∈ Algebra.adjoin ℝ {over_morphism_component_properties a}, p ≠ 0 ∧ p * p = p ∧ ∀ (g : Fin 2 → sq_matrix D.n ℝ) (A : Fin 2 → sq_matrix m ℝ),
    (∀ i, g i ∈ height_growth_structure D ∧ g i * over_morphism_component_properties (t i) = over_morphism_component_properties (t i) * g i ∧ IsUnit (A i) ∧ A i * over_morphism_component_properties a = over_morphism_component_properties a * A i ∧
      ∀ j, A i * over_morphism_component_properties (ϱ j) = (∑ l, g i l j • over_morphism_component_properties (ϱ l)) * A i) →
    (over_morphism_component_properties (e 0) * p).rank ≤ (over_morphism_component_properties (e 1) * (A 1)⁻¹ * A 0 * over_morphism_component_properties (e 0) * p).rank + 2
def jet_uniqueness_up_to_twist : Prop := for_all_lie_algebras fun D J E _ _ _ h ν _ ρ _ β ϱ ψ a _ _ => ∀ (H H' : data_bundle_almost_complex_lattice_automorphic) (φ : Matrix (Fin D.n) (Fin H.n) ℚ)
  (φ' : Matrix (Fin D.n) (Fin H'.n) ℚ) J' h_approx_field h_move_result twist_data U U' e, algebraic_conditions H J' E h ν h_move_result (ρ ∘ₗ (map_ofReal_formula φ).mulVecLin) →
  algebraic_conditions H' h_approx_field E h ν twist_data (ρ ∘ₗ (map_ofReal_formula φ').mulVecLin) → submodule_extension_structure h ν h_move_result twist_data U U' → point_satisfies_conditions β (linear_map_lift U) e →
  ∃ e', e' * e = e' ∧ (∀ b ∈ commutes_with_all_tovs ϱ a φ, b * map_ofReal_formula e' = map_ofReal_formula e' * b) ∧ matrix_determinant_diophantine_approximation.good_action_structure ϱ ψ a J φ' e'
def hypothesis_rational_trace_proportionality : Prop := ∀ D, irreducibility_and_nonzero D → growth_param_conditions D → exists_good_structure_data D → ∃ y t m ϱ ψ a z e, matrix_determinant_diophantine_approximation.quaternion_structure (D := D) (m := m) ϱ ψ a y z t e ∧
  (over_morphism_component_properties ψ * NormedSpace.exp ((Real.pi / 2) • eval2_hom_from_subring ϱ z y)).PosDef ∧ ∃ q : ℚ, 0 < q ∧ ∀ i, ∀ y ∈ D.X, integrality_conditions_main (t i) y = y →
    ∀ v ∈ D.pp y, integrality_conditions_main (t i) v = v → ((∑ k, v k • over_morphism_component_properties (ϱ k)) ^ 2 * over_morphism_component_properties (e i)).trace = q * (v ⬝ᵥ transpose_relation D.L ℝ *ᵥ v)
def comprehensive_ten_hypotheses_imply_eleventh : Prop := Lie.conjugate_symmetry_step → lie_algebra_diagonalization_property → theta_abelian_variety_heights → def_main_inductive_step → extension_step_statement → def_main_existence_statement → dependence_transfer_lemma → rank_preserving_integrality → hypothesis_positive_definite_and_commutation → hypothesis_trace_and_rank_conditions → adjoin_closure_property → jet_uniqueness_up_to_twist → hypothesis_rational_trace_proportionality
theorem orbit_set_def (h : hypothesis_rational_trace_proportionality) : matrix_determinant_diophantine_approximation.all_decomposable := fun D a b c =>
  let ⟨y, t, m, ϱ, ψ, a, z, e, d, _⟩ := h D a b c
  ⟨y, t, m, ϱ, ψ, a, z, e, d⟩

end almost_complex_lattice_automorphic.matrix_factorization_inductive
