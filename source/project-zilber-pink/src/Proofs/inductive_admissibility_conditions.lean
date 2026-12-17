import Proofs.integral_closure_basis

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition
open almost_complex_lattice_automorphic Matrix Finset
open almost_complex_lattice_automorphic.matrix_factorization_inductive hiding theta_function_properties_trace_identities_and_valuation_bounds main_hypothesis_bundle_derivations_valuations_frobenius rank_preserving_integrality filtration_structure_filtration_weight_decomposition
open almost_complex_lattice_automorphic.Top (filtration_structure_filtration_weight_decomposition)
open almost_complex_lattice_automorphic.W (integrality_conditions_main)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation (map_ofReal_formula commutes_with_all_tovs)
section
variable (R : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (E : filtration_structure_filtration_weight_decomposition) (h : ι → ℂ) (ν : fixed_weight_structure → ι → ℤ) (𝔪 h_move_result twist_data : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation ι))
def TransferData : Prop := ∃ (k : ℕ) (B : main_hypothesis_structure_hypothesis_chains_and_bounded_existence k) (e : Fin k → algebraic_structure_data_centralizer_adjoin_approximation ι) (c : Fin k → ℂ) (μ : fixed_weight_structure → Fin k → ℤ), (∀ i, theta_function_properties_trace_identities_and_valuation_bounds R (e i)) ∧ 2 ≤ k ∧ Bᵀ = B ∧
  B.PosDef ∧ (∀ S : Set (Fin k), S.Nonempty → (∀ i ∈ S, ∀ j, B i j ≠ 0 → j ∈ S) → S = Set.univ) ∧ (∃ σ, μ σ ≠ 0) ∧
  (∀ i, B i i = 2 ∧ e i ≠ 0 ∧ entries_in_ring E (e i) ∧ (e i)ᴴ * diagonal h + c i • (diagonal h * (e i)ᵀ) = 0 ∧
    (∀ σ, e i * digit_weighted_with_piecewise_gamma (ν σ) - digit_weighted_with_piecewise_gamma (ν σ) * e i = μ σ i • e i) ∧ ∀ j, (i ≠ j → B i j ≤ 0 ∧ e i * (e j)ᵀ = (e j)ᵀ * e i) ∧
      (e j * (e j)ᵀ - (e j)ᵀ * e j) * e i - e i * (e j * (e j)ᵀ - (e j)ᵀ * e j) = B i j • e i) ∧
  IsLeast {W : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation ι) | (∀ X ∈ W, good_tuple_structure_polynomial_representation_and_determinant_solvers X W) ∧ ∀ i, e i ∈ W ∧ (e i)ᵀ ∈ W} h_move_result
def def_G_map_compatibility (U U' : Finset ι) : Prop := submodule_extension_structure h ν h_move_result twist_data U U' ∧ ∃ Ψ : Matrix ι ι (MvPolynomial (ι × ι) ℤ), (∀ p q, spectral_gap_data R (Ψ p q)) ∧
  let G := fun g : algebraic_structure_data_centralizer_adjoin_approximation ι => Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)
  G 1 = 1 ∧ ∀ g : algebraic_structure_data_centralizer_adjoin_approximation ι, g * (1 - linear_map_lift U') = 1 - linear_map_lift U' → (∀ C, main_structure_valuation_subgroup_factorization twist_data C → linear_map_lift U' * C * linear_map_lift U' * g = g * (linear_map_lift U' * C * linear_map_lift U')) →
    g.det = 1 → (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → G g * linear_map_lift U' = g * linear_map_lift U' ∧
      (∀ C, main_structure_valuation_subgroup_factorization twist_data C → C * G g = G g * C) ∧ (∀ W : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation ι), (∀ X ∈ twist_data, good_tuple_structure_polynomial_representation_and_determinant_solvers X W) → ∃ G', G' * G g = 1 ∧
        ∀ X ∈ W, G g * X * G' ∈ W) ∧ ∀ g', g'ᵀ * diagonal h * g = diagonal h → (G g')ᵀ * diagonal h * G g = diagonal h
def eigendecomposition_data (D : data_bundle_almost_complex_lattice_automorphic) (J : vec_2 D.n ℝ) (ρ : vec_2 D.n ℂ →ₗ[ℂ] algebraic_structure_data_centralizer_adjoin_approximation ι) : Prop :=
  bounded_integral_element_bounded_integrality D R ∧ vector_weight_support R J ∧ bounded_moment_condition R E ∧ Fintype.card ι ≤ R ∧ ∀ k, theta_function_properties_trace_identities_and_valuation_bounds R (ρ (Pi.single k 1))
end
variable (F : Sc)
def bounded_le_260_statement : Prop := conclusion_holds fun {r} A 𝓜 _ s E h ν 𝔪 => ∀ R, growth_param_conditions R → r ≤ R → #s ≤ F R ∧ (∀ p ∈ s, ∀ i, |p i| ≤ F R) ∧
  ∀ I I' β, partition_data A 𝓜 I I' β → ∀ i, TransferData R E h ν (𝔪 (I' i))
def def_main_inductive_step : Prop := conclusion_holds fun A 𝓜 ϖ s E h ν 𝔪 => ∀ R I I' β π, growth_param_conditions R → #s ≤ R → vector_weight_support R h → partition_data A 𝓜 I I' β → ∃ K K', theta_function_properties_trace_identities_and_valuation_bounds (F R) K ∧ theta_function_properties_trace_identities_and_valuation_bounds (F R) K' ∧
  (∀ I₁, I ⊆ I₁ → kl_pair_conditions E h ν (𝔪 I₁) K K') ∧ (∀ C, main_structure_valuation_subgroup_factorization (𝔪 I) C → C * K = K * C) ∧ type_one_condition ν (𝔪 I) (fun i => p_adic_field_data s (I' i) (π i)) K K' ∧
  ∀ col, full_partition_conditions A 𝓜 ϖ s col I' β π → matrix_factorization_inductive.main_hypothesis_bundle_derivations_valuations_frobenius (fun i => p_adic_field_data s (I' i) (π i)) K'
def extension_step_statement : Prop := conclusion_holds fun A 𝓜 ϖ s _ h ν 𝔪 => ∀ R I' π n (g : Fin n → _), growth_param_conditions R → #s ≤ R → n ≤ R → matrix_inverse_data A 𝓜 ϖ s I' π g → mask_deterministic A (univ.image g) →
  ∃ U', def_G_map_compatibility (F R) h ν (𝔪 I') (𝔪 (univ.image g)) (p_adic_field_data s I' π) U'
def def_main_existence_statement : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R J E r A (P : Lie.root_data_structure D.L J E (r := r) A ⊤) ϖ (s : Finset (integer_vector r)) col (n : fixed_weight_structure → ℤ), bounded_integral_element_bounded_integrality D R → multiplicative_submultiplicative R P → #s ≤ R →
  (∀ p ∈ s, ∀ i, |p i| ≤ (R : ℕ)) → (∀ σ, |n σ| ≤ R) → J ∈ D.X → Lie.matrix_entrywise_bounded_analytic E → P.normalization_structure → cartan_positive_definite_data A ϖ s col →
  (∀ σ τ : fixed_weight_structure, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) → n τ = -n σ - 1)) →
  ∃ η : Fin r → ℝ, (∀ i, (η i : ℂ) ∈ E ∧ 0 < η i * (-1) ^ P.μ (.refl ℂ) i) ∧ ∃ ρ, ∃ m ≤ F R, ∃ β ϱ ψ a z,
    main_structure_graded_algebra_evaluation_complex (m := m) J E (fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) (fun σ p => p.1 ⬝ᵥ P.μ σ) (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col univ) ρ β ϱ ψ a z n ∧ eigendecomposition_data (F R) E D J ρ ∧
      (vector_weight_support (F R) fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) ∧ theta_function_properties_trace_identities_and_valuation_bounds (F R) β ∧ neighborhood_structure (F R) ψ ∧ neighborhood_structure (F R) a ∧ theta_function_properties_trace_identities_and_valuation_bounds (F R) z
def pair_to_lie_eval : Prop := (uniform_in_R fun D J E _ _ _ _ _ _ ρ => ∀ R U t, eigendecomposition_data R E D J ρ → local_data_structure_p_adic_valuation_galois_2 ρ (trace_sequence U) t → neighborhood_structure (F R) t) ∧
  for_all_lie_algebras fun _ _ _ ι _ _ _ _ _ _ m β _ _ _ _ _ => ∀ R X c, growth_param_conditions R → Fintype.card ι ≤ R → m ≤ R → theta_function_properties_trace_identities_and_valuation_bounds R β → theta_function_properties_trace_identities_and_valuation_bounds R X → point_satisfies_conditions β X c → neighborhood_structure (F R) c
def bounded_quadratic_form_condition_main_reduction_assembly : Prop := uniform_in_R fun D J E _ _ _ h ν 𝔪 ρ => ∀ R h_move_result U t, eigendecomposition_data R E D J ρ → matrix_factorization_inductive.OpSubgroupStructure E h ν 𝔪 h_move_result U → TransferData R E h ν h_move_result → local_data_structure_p_adic_valuation_galois_2 ρ (trace_sequence U) t → D.matroid_isomorphism D t →
  integrality_conditions_main t J = J → matrix_determinant_diophantine_approximation.growth_param_conditions D → ∃ H φ c J', good_decomposition_data_basis_existence_decomposition (F R) D t H φ c ∧ integrality_conditions_main φ J' + c = J ∧ matrix_determinant_diophantine_approximation.growth_param_conditions H ∧ exists_good_structure_data (F R) H ∧
    algebraic_conditions H J' E h ν h_move_result (ρ ∘ₗ (map_ofReal_formula φ).mulVecLin) ∧ eigendecomposition_data (F R) E H J' (ρ ∘ₗ (map_ofReal_formula φ).mulVecLin)
def jet_uniqueness_up_to_twist : Prop := for_all_lie_algebras fun D J E ι _ _ h ν _ ρ m β ϱ ψ a _ _ => ∀ R (H H' : data_bundle_almost_complex_lattice_automorphic) (φ : Matrix (Fin D.n) (Fin H.n) ℚ)
  (φ' : Matrix (Fin D.n) (Fin H'.n) ℚ) J' h_approx_field h_move_result twist_data U U' e, growth_param_conditions R → Fintype.card ι ≤ R → m ≤ R → theta_function_properties_trace_identities_and_valuation_bounds R β →
  algebraic_conditions H J' E h ν h_move_result (ρ ∘ₗ (map_ofReal_formula φ).mulVecLin) → algebraic_conditions H' h_approx_field E h ν twist_data (ρ ∘ₗ (map_ofReal_formula φ').mulVecLin) → def_G_map_compatibility R h ν h_move_result twist_data U U' → point_satisfies_conditions β (linear_map_lift U) e →
  ∃ e', e' * e = e' ∧ (∀ b ∈ commutes_with_all_tovs ϱ a φ, b * map_ofReal_formula e' = map_ofReal_formula e' * b) ∧ good_automorphism_extension (F R) ϱ ψ a J φ' e'
def comprehensive_ten_hypotheses_imply_eleventh : Prop := ∀ F, fast_growing_structure F → bounded_by_power_of_scheme F → conjugate_symmetry_step F → bounded_le_260_statement F → def_main_inductive_step F → extension_step_statement F → def_main_existence_statement F → pair_to_lie_eval F → bounded_quadratic_form_condition_main_reduction_assembly F → jet_uniqueness_up_to_twist F → all_decomposable (iterate_99 F)
end fast_growing_bounds_algebraic.basis_existence_decomposition
