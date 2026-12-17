import Proofs.quadratic_form_transcendence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Filter Topology Metric NumberField
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 lattice_reindexing_linear_maps integer_matrix_properties presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence)
open matrix_quadratic_form_bounds.number_theoretic_transfer (size_bound_class int_to_complex_polynomial zero_t bounded_prime_ideal matrix_to_complex rename_polynomial_with_factor valuation_ring_contraction analytic_function_algebraic_dependence exponential_growth_rate integrated)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point multiplicative_submultiplicative)
def analytic_equivalence_bound_instance : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ (β : ℂ → vec_2 D.n ℝ) z (R : ℝ), Set.MapsTo β (ball z R) D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R) → ∀ t ∈ ball z R, Eqv D ((R / (R - ‖t - z‖)) ^ c) (β z) (β t)
def connected_set_covering_property : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (g : main_structure_unitary_approximation_setup) (R : e7_structure D g) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (full_point g d e)) Γ j, good_set_conditions h S Γ → IsConnected S →
    ∃ U, group_action_analytic_solution.spanning_communicator_condition D ((fun p => R.pt j p.2.1) '' S) ((fun γ => (R.ρ j γ).1) '' Γ) U
def lie_ideal_nerette_bound : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ U V y N, D.compatible_tau_lie U y → D.compatible_tau_lie V y → V ≤ U → (∀ x ∈ U, ∀ x' ∈ V, ad D.L ℚ x *ᵥ x' ∈ V) →
  D.shift_deriv V = V → D.valuation_divisibility_property_bounded_integer_matrix_constructions U N → ∃ N' ≤ (N + 2) ^ c, D.valuation_divisibility_property_bounded_integer_matrix_constructions V N'
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {m n : ℕ} (I : index_data_structure C m) {L : Type} [Field L] [CharZero L] {g : main_structure_unitary_approximation_setup}
abbrev spectral_decomposition_core (g : main_structure_unitary_approximation_setup) (n m : ℕ) := full_point g (Option (Fin n)) (Fin m)
structure auxiliary_structure_for_height_bound (ζ : ℂ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (Y : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ) (R : e7_structure D g)
    (S : Set (spectral_decomposition_core g n m)) (Γ : Subgroup (multiplicative_submultiplicative g)) : Prop where
  bas : IsTranscendenceBasis ℚ T ∧ ∀ i, ξ i ∈ integral_closure_with_rationals T
  nd : ¬ X 0 ∣ J ∧ size_bound_class Y (rename_polynomial_with_factor J) ∧ J.totalDegree ≤ Y
  block_to_move_alt : good_set_conditions (int_to_complex_polynomial (rename_polynomial_with_factor J)) S Γ ∧ IsConnected S ∧ finite_covering_number Y S Γ ∧ ∀ γ ∈ Γ, ∀ j, congruent_mod_n 4 (R.ρ j γ).1.1 1
  special_mu_set : ∀ p ∈ S, shift_le_x I ζ (R.pt · p.2.1) p.2.2 ∧ ∃ φ : integral_closure_with_rationals T →+* ℂ, p.1 = matrix_to_complex (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : L ≃ₐ[kernel_sub T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ integral_closure_with_rationals T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * eval_ring_hom_transcendence_valuation_bounds_3 T J) ^ k
def compatible_embedding_predicate {ζ m₀ l Y} {Λ : AuxiliaryDataStructure C ζ m₀ l Y} (G : TransferData Λ L) (T : Fin (n + 1) → L) (ξ : Fin m → L) (R : e7_structure D g) (φ : L → ℂ) (p : spectral_decomposition_core g n m) :
    Prop := p.1 = matrix_to_complex (fun i => φ (T i)) ∧ (∀ i, p.2.2 i = φ (ξ i)) ∧ G.compat_2 I φ (R.pt · p.2.1)
def uniform_predicate_for_all_primes (P : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (_ : ℂ) (m n : ℕ) (L : Type) [Field L] [CharZero L],
    index_data_structure C m → (Fin (n + 1) → L) → (Fin m → L) → ℕ → Prop) : Prop := uniform_predicate_hypothesis fun D C ζ => ∀ m n, bounded_truncation_existence C → ∃ c : ℕ,
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] I T ξ, P D C ζ m n L I T ξ c
def trivial_function_construction : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility), ∃ c : ℝ, ∀ y ∈ D.X, ∀ Y : ℝ, 0 ≤ Y → Real.exp (-Y) ≤ product_norm_ratio_sum D (C.θ 3) (C.𝒯 3) y →
  ∃ γ ∈ D.tag_of 3, ‖multiplicative_action_instance γ y‖ ≤ c * (1 + Y)
def field_automorphism_transfer : Prop := uniform_predicate_hypothesis fun D C ζ => ∀ (σ : ℂ ≃+* ℂ) c₀, ∀ x ∈ D.X, ∀ x' ∈ D.X, C.θ 3 x c₀ ≠ 0 → σ ζ = ζ →
  (∀ c, σ (proportional_entries_from (C.θ 3) c₀ x c) = proportional_entries_from (C.θ 3) c₀ x' c) → ∃ u, C.is_Galois_equivariant_pair σ x x' u
def function_growth_property : Prop := uniform_predicate_for_all_primes fun D _ ζ _ _ _ _ _ I T ξ c => ∀ x S X Z ev N, quaternion_structure I ζ x S X Z T ξ ev N → X ^ c ≤ Z → ∃ (g : main_structure_unitary_approximation_setup) (R : e7_structure D g),
  ∃ J 𝒮 Γ, auxiliary_structure_for_height_bound I ζ T ξ (X ^ c) J R 𝒮 Γ ∧ ∃ p ∈ 𝒮, p.1 = matrix_to_complex (fun i => val ev (T i)) ∧ (R.pt · p.2.1) = x ∧ p.2.2 = S
def degree_bound_or_galois : Prop := uniform_predicate_for_all_primes fun D _ ζ _ _ _ _ _ I T ξ c => ∀ S X Z ev N Y J g (R : e7_structure D g) 𝒮 Γ,
  presentation_data_descent_data_frobenius_lifting (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → auxiliary_structure_for_height_bound I ζ T ξ Y J R 𝒮 Γ → growth_and_diophantine_condition R c Y 𝒮
def linear_independence_and_finite_rank : Prop := uniform_predicate_for_all_primes fun _ C ζ _ _ L _ _ I T ξ c => ∀ S X Z ev N m₀ l Y (Λ : AuxiliaryDataStructure C ζ m₀ l Y) (G : TransferData Λ L),
  presentation_data_descent_data_frobenius_lifting (F := ℂ) S X Z T ξ ev N → 2 ≤ X → G.base_change_data I ξ → (∀ j a, lattice_reindexing_linear_maps T (N ^ Y * G.U j a) ((X + Y) ^ c) (2 ^ (X + Y) ^ c)) ∧
    FiniteDimensional (kernel_sub T) (G.K T ξ) ∧ Module.finrank (kernel_sub T) (G.K T ξ) ≤ X * Y ^ 2
def tate_curve_property : Prop := uniform_predicate_for_all_primes fun D C ζ _ _ L _ _ I T ξ _ => ∀ Y J g (R : e7_structure D g) 𝒮 Γ m₀ l Y' (Λ : AuxiliaryDataStructure C ζ m₀ l Y'), auxiliary_structure_for_height_bound I ζ T ξ Y J R 𝒮 Γ →
  ∀ p₀ ∈ 𝒮, AlgebraicIndependent ℚ p₀.1 → ∃ G : TransferData Λ L, G.base_change_data I ξ ∧ compatible_embedding_predicate I G T ξ R G.j p₀ ∧
    (∀ p ∈ 𝒮, ∃ φ : integral_closure_with_rationals T →+* ℂ, compatible_embedding_predicate I G T ξ R (val φ) p) ∧
    (∀ p ∈ 𝒮, p.1 = p₀.1 → ∃ σ : L ≃ₐ[kernel_sub T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ compatible_embedding_predicate I G T ξ R (fun a => G.j (σ a)) p) ∧
    ∀ σ : L ≃ₐ[kernel_sub T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) → ∃ p ∈ 𝒮, compatible_embedding_predicate I G T ξ R (fun a => G.j (σ a)) p
def solution_space_is_ideal : Prop := uniform_predicate_for_all_primes fun D C ζ _ _ L _ _ I T ξ _ => ∀ x S X Z ev N Y J g (R : e7_structure D g) 𝒮 Γ m₀ l Y' (Λ : AuxiliaryDataStructure C ζ m₀ l Y') (G : TransferData Λ L),
  quaternion_structure I ζ x S X Z T ξ ev N → auxiliary_structure_for_height_bound I ζ T ξ Y J R 𝒮 Γ → 2 ≤ Y' → G.base_change_data I ξ → good_element_structure_valuation_integral_closure_convergence T (G.K T ξ) (T 0 * aeval T J)
def nonvanishing_pair_condition (R : e7_structure D g) (β : ℂ → approximation_structure_probabilistic_independence_bounds g (Fin m)) (κ : D.tag_of 3) : Prop := ∃ b, C.θ 3 b I.c₀ ≠ 0 ∧
  structure_good_function D (fun u => R.pt false (β u).1) b ∧ structure_good_function D (fun u => R.pt true (β u).1) (multiplicative_action_instance κ.1 b)
def parametric_extension_lemma : Prop := uniform_predicate_for_all_primes fun D _ ζ _ _ _ _ _ I T ξ _ => ∀ X (Y : ℕ) J g (R : e7_structure D g) 𝒮 Γ r y k β affine_transform M, Is I X ξ →
  auxiliary_structure_for_height_bound I ζ T ξ Y J R 𝒮 Γ → hypothesis_data R (int_to_complex_polynomial (rename_polynomial_with_factor J)) 𝒮 Γ Y r y k β affine_transform M → ∀ i, analytic_function_algebraic_dependence r y (fun u => (β i u).2 I.z) ∧
    ((∃ s, 0 < s ∧ exponential_growth_rate (fun u => (β i u).2 I.z) s) → (I.t → ∃ κ, nonvanishing_pair_condition I R (β i) κ) ∧ (¬ I.t → R.ρ false (M i) ≠ 1))
def nilpotent_monodromy_condition : Prop := uniform_predicate_for_all_primes fun D C ζ _ _ _ _ _ I T ξ _ => ∀ Y J g (R : e7_structure D g) 𝒮 (Γ : Subgroup (multiplicative_submultiplicative g)) r y β (e : ℕ) (M γ : Γ) κ u₀ O
  m₀ l Y' (Λ : AuxiliaryDataStructure C ζ m₀ l Y') v v', auxiliary_structure_for_height_bound I ζ T ξ Y J R 𝒮 Γ → analytic_section_into_set 𝒮 r y β → integrated r y u₀ O → l.Prime →
  (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, β (u + e) = fiber_action_on_point M.1 (β u)) → IsNilpotent ((R.ρ false M).1.1 - 1) → (I.t → nonvanishing_pair_condition I R β κ) →
  let U := fun j => Λ.U I.c₀ (R.pt j (fiber_action_on_point γ.1 (β u₀)).1)
  (I.t → ∃ g, projection_pair_data Λ U O g) ∧ (matroid_structure_entropy_decomposition_determinant_4 Λ v v' (β u₀).2 U O I.t → lam R l v v' κ M γ I.t)
def main_to_algebraic_independence : Prop := finite_chart_decomposition → function_growth_property → degree_bound_or_galois → linear_independence_and_finite_rank → tate_curve_property → solution_space_is_ideal → parametric_extension_lemma → nilpotent_monodromy_condition → matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_embedding_counting → matrix_quadratic_form_bounds.number_theoretic_transfer.analytic_growth_rate_existence → matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_growth_ordering → matrix_quadratic_form_bounds.number_theoretic_transfer.cardinality_bound_via_normal_subgroup →
  matrix_quadratic_form_bounds.number_theoretic_transfer.cardinality_bound_union_of_parts_number_theoretic_transfer → group_action_analytic_solution.galois_module_decomposition → theta_abelian_variety_heights
def secondary_theorem_implication : Prop := matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.nonvanishing_or_specialization_dichotomy → matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.transcendence_degree_lower_bound_roth_type_height_bounds → matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.equivariance_valuation_approximation → matrix_quadratic_form_bounds.number_theoretic_transfer.definable_lattice_transfer → matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_bound_under_galois → matrix_quadratic_form_bounds.number_theoretic_transfer.main_axiom_system → matrix_quadratic_form_bounds.number_theoretic_transfer.height_inequality_with_valuation_constraints → h_field_automorphism_extension → linear_independence_and_finite_rank → theta_abelian_variety_heights → list_extension_existence
def commutativity_under_transfer (C : D.galois_descent_data_approximation_admissibility) : Prop := ∀ σ y u U N v, C.is_Galois_equivariant_pair σ y y u → unimodular_closure_property D U y → D.projection_structure_step_filtration_projection U N v → ∀ M, 0 < M → congruent_mod_n M (u M * v) (v * u M)
def main_hypothesis_transcendence_main_hypotheses : Prop := F.gram_matrix_determinant → lie_lattice_transfer_property_matrix_quadratic_form_bounds → ring_homomorphism_properties → ∀ (S : zeta_measure_structure) D, commutativity_under_transfer (S.C D)
open Classical in
def bounded_degree_bound_property_equivariant_pair_congruence : Prop := uniform_predicate_hypothesis fun D C ζ => ∀ (m₀ n N e M : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, commutativity_under_transfer C → 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (proportional_entries_from (C.θ 3) c₀ p)) → ∃ c : ℕ,
  ∀ a m (I : index_data_structure C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : vector_field_and_frame_conditions) [NumberField k] (y : Fin m → k) U (N₀ P : ℕ) v
    (𝒬 : Finset ℕ) (w : ℕ → ValuationSubring k), coeff_ratio_eq Ψ N e a t → I.c₀ = c₀ → ¬ I.t → shift_le_x I ζ x (fun i => y i) → c ≤ P → y I.z ≠ 0 →
    unimodular_closure_property D U (x false) → D.projection_structure_step_filtration_projection U N₀ v → (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ p ∈ 𝒬, p.Prime ∧ (w p).valuation (p : k) < 1 ∧ (∀ i, y i ∈ w p) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ (w p).valuation (y (s ψ)) = (w p).valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        (w p).valuation π < 1 ∧ (∀ z, (w p).valuation z < 1 → (w p).valuation z ≤ (w p).valuation π) ∧
        (w p).valuation (y I.z) = (w p).valuation π ^ i) → prime_set_valuation_condition I ζ m₀ c P x y v 𝒬 w
def combined_hypothesis_set_a : Prop := field_automorphism_transfer → h_linear_dependence_transfer → h_injectivity_bound → h_field_automorphism_extension → primitive_root_conjugation → h_polynomial_valuation_bound → N.automorphism_power_factorization_analytic_structural_axioms → bounded_degree_bound_property_equivariant_pair_congruence
def def_family_of_subgroups (t : Bool) : Prop := uniform_predicate_hypothesis fun D C ζ => ∀ m₀, commutativity_under_transfer C → ∃ m c : ℕ, ∀ y (k : vector_field_and_frame_conditions) (η : ℝ) U (N P : ℕ) v (𝒬 : Finset ℕ), C.monotone_predicate_le k y →
  C.bounded_growth_embeddings k y η → unimodular_closure_property D U y → D.projection_structure_step_filtration_projection U N v → 2 ≤ P → Module.finrank ℚ k ≤ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (diophantine_triple_conditions C y O ↔ ¬ t) ∧ (t → ∃ σ, valuation_ring_contraction O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ field_data C k y)) →
  ∃ ℱ : Finset (Finset ℕ), ℱ.card ≤ P ^ c ∧ ∑ p ∈ 𝒬 \ ℱ.sup id, Real.log p ≤ η / P + P ^ c ∧ ∀ h_finset_member ∈ ℱ,
    ∃ (I : index_data_structure C m) (x : _) (k' : vector_field_and_frame_conditions) (_ : NumberField k') (y' : Fin m → k') (w : _), x false = y ∧ shift_le_x I ζ x (fun i => y' i) ∧
      y' I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ P ^ c ∧ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y') ≤ P ^ c * (η + 1) ∧
      ∀ P', P ^ c ≤ P' → Is I P' y' ∧ prime_set_valuation_condition I ζ m₀ c P' x y' v h_finset_member w
def true_case_hypothesis_bundle : Prop := field_automorphism_transfer → h_injectivity_bound → matrix_quadratic_form_bounds.number_theoretic_transfer.rational_point_approximation_bound → matrix_quadratic_form_bounds.number_theoretic_transfer.solution_set_linear_encoding → def_family_of_subgroups true
def false_case_hypothesis_bundle : Prop := h_prime_avoidance_finite_basis → h_zero_set_characterization → h_existence_of_good_subset → bounded_degree_bound_property_equivariant_pair_congruence → matrix_quadratic_form_bounds.number_theoretic_transfer.prime_field_extension → matrix_quadratic_form_bounds.number_theoretic_transfer.solution_set_linear_encoding → def_family_of_subgroups false
def main_alternative_conclusion : Prop := F.gram_matrix_determinant → matrix_quadratic_form_bounds.number_theoretic_transfer.existence_of_c_n → list_extension_existence → def_family_of_subgroups true → def_family_of_subgroups false → ∀ S : zeta_measure_structure, (∀ D, commutativity_under_transfer (S.C D)) → condition_one_x S → bounded_N_property S → prime_sum_vs_height_bound S
end almost_complex_lattice_automorphic.H
