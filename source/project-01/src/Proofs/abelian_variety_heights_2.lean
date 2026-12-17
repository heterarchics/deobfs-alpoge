import Proofs.canonical_height_abelian_scheme
import Proofs.theta_abelian_heights
import Proofs.tower_degree_vanishing
import Proofs.dual_lattice_height_bounds
import Proofs.smooth_adelic_approximation
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights
open CategoryTheory AlgebraicGeometry galois_stabilizer_arithmetic group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure Matrix Module Additive NumberField
open bounded_height_framework_2.gaussian_theta_transformations (proper_integral_group_scheme transcendence_basis_data_gaussian_theta_transformations)
open bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme (evaluate_section)
def unified_property_via_partial_derivative_reduction : Prop := holds_for_all_fields fun {h _} _ x _ _ => main_sieve_estimate (matrix_quadratic_forms_2.tower_exponent_bound_matrix_quadratic_forms h 4) x
def height_bound_dual_implication : Prop := forall_valid_config fun _ W ε θ => ∀ R H, 0 < R → Even R → poly_ring_galois_valuation_descent (theta_term_vanishing_ideal_cone_geometry 4 ε θ) H → bounded_height_framework_2.gaussian_theta_transformations.Dual.theta_value_is_algebraic_multiple W R (2 * H)
variable {K : intermediate_field_Q_abelian_variety_classification} {A : proper_integral_group_scheme K} {m : ℕ}
abbrev to_algebra_object (A : proper_integral_group_scheme K) : proper_integral_group_object_galois_stabilizer_arithmetic K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
abbrev main_structure_unitary_approximation_setup (A : proper_integral_group_scheme K) : Type := axiom_bundle.main_structure_unitary_approximation_setup (to_algebra_object A)
abbrev has_injective_code (A : proper_integral_group_scheme K) : Type := A.toOver ⟶ A.toOver
abbrev growth_bound_schwarz (g h : ℕ) : Type := pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin h)
abbrev quotient_space_type (h : ℕ) : Type := V (Fin h) ⧸ fiber_structure h
def up (A : proper_integral_group_scheme K) : ratio_in_submodule A →+ main_structure_unitary_approximation_setup A := axiom_bundle.valuation_ring_structure.map (to_algebra_object A) (i := RingHom.id K) (algebraMap K Q) (RingHom.comp_id _)
def implies_4 {k : irreducible_bounded_degree} (l : K ≤ k) (s : Q ≃ₐ[k] Q) : stabilizer_of_intermediate_field K := ⟨s.toRingEquiv, fun z m => s.commutes ⟨z, l m⟩⟩
def dual_transcendence_basis_transcendence_bounded_freeness (c : cover_data_theta_abelian_variety_heights A m) (y : main_structure_unitary_approximation_setup A → Fin m → Q) : Prop := ∀ P : main_structure_unitary_approximation_setup A, ∃ j, divisibility_condition_construction_data (A := A) (i := algebraMap K Q) P (c.U j) ∧
  y P = fun i => evaluate_section P.additive_spec_hom_left_component _ (c.s j i)
def push (f : A.toOver ⟶ A.toOver) (P : main_structure_unitary_approximation_setup A) : main_structure_unitary_approximation_setup A := ofMul (P.hom ≫ f)
def graded_submodule_family {e : Q →+* ℂ} {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 (to_algebra_object A) e) (Λ : AddSubgroup (Fin g → ℂ))
    (u : AddSubgroup ((Fin g → ℂ) × main_structure_unitary_approximation_setup A)) : Prop := (∀ a, affine_transform Ω a ∈ Λ ↔ j a = 0) ∧
  ∀ a P, (affine_transform Ω a, P) ∈ u ↔ j a = axiom_bundle.valuation_ring_structure.map (to_algebra_object A) e rfl P
structure padic_data (c : cover_data_theta_abelian_variety_heights A m) (e : Q →+* ℂ) (y : main_structure_unitary_approximation_setup A → Fin m → Q) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ)
    (j : V (Fin A.dim) →+ low_rank_decomposition_circuit_complexity_encoding_3 (to_algebra_object A) e) (Λ : AddSubgroup (Fin A.dim → ℂ)) (u : AddSubgroup ((Fin A.dim → ℂ) × main_structure_unitary_approximation_setup A)) : Prop where
  main_result_3_2 : dual_transcendence_basis_transcendence_bounded_freeness c y
  tr : periodicity_data_structure (to_algebra_object A) Ω j
  subring_of_pairs : graded_submodule_family Ω j Λ u
  base : Base Λ u
  coefficient_true_branch : ∃ H ϑ, theta_function_transformation_theta_function_analytic_lattice Λ H ϑ ∧ (∀ a b, (subfield_bounded_by_D_w H (affine_transform Ω a) (affine_transform Ω b)).im = sym a b) ∧ (∀ z, ϑ z ≠ 0) ∧
    (∀ z P, (z, P) ∈ u → ∃ κ : ℂ, ϑ z = κ • (e ∘ y P)) ∧ (∀ z w (κ : ℂ), ϑ z = κ • ϑ w → z - w ∈ Λ) ∧
    ∀ z (κ : ℂ) η, ϑ z = κ • (e ∘ η) → ∃ P, (z, P) ∈ u
def tree_node_tree_pullback_submodule (P : ∀ {K : intermediate_field_Q_abelian_variety_classification} [NumberField K] {A : proper_integral_group_scheme K} {m : ℕ}, cover_data_theta_abelian_variety_heights A m → Prop) : Prop :=
  ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K) (m : ℕ) (c : cover_data_theta_abelian_variety_heights A m), P c
def good_height_property : Prop := tree_node_tree_pullback_submodule fun {K _ A _} c => (∃ y, dual_transcendence_basis_transcendence_bounded_freeness c y) ∧ Function.Injective (up A) ∧ ∀ y, dual_transcendence_basis_transcendence_bounded_freeness c y → (∀ P, y P ≠ 0) ∧
  (∀ P P', sieve_parameter_conditions (y P) (y P') → P = P') ∧ (∀ (s : stabilizer_of_intermediate_field K) P, sieve_parameter_conditions (y (s • P)) (s.1 ∘ y P)) ∧ (∀ P, ht (y (up A P)) = c.conductor_sum P) ∧
  ∀ S : Set (ratio_in_submodule A), (∀ O : A.toOver.left.Opens, Nonempty O → ∃ P ∈ S, divisibility_condition_construction_data P O) → ∀ P, P ∈ epsilon_closure y (up A '' S)
def period_matrix_exists : Prop := tree_node_tree_pullback_submodule fun c => ∀ e, ∃ y Ω j Λ u, padic_data c e y Ω j Λ u
structure extended_period_data (c : cover_data_theta_abelian_variety_heights A m) where
  (e : Q →+* ℂ) (ε : ℚ → Q) (M k : field_structure_def) (X : Ab M e ε (Fin A.dim)) (y : main_structure_unitary_approximation_setup A → Fin m → Q) (j : V (Fin A.dim) →+ low_rank_decomposition_circuit_complexity_encoding_3 (to_algebra_object A) e)
  (Λ : AddSubgroup (Fin A.dim → ℂ)) (u : AddSubgroup ((Fin A.dim → ℂ) × main_structure_unitary_approximation_setup A)) (π : pair_of_rational_vectors (Fin A.dim) →+ main_structure_unitary_approximation_setup A)
  (W : Matrix (Fin (8 * A.dim)) (Fin (8 * A.dim)) ℂ) (φ : Fin 8 → pair_of_rational_vectors (Fin (8 * A.dim)) →ₗ[ℚ] pair_of_rational_vectors (Fin A.dim)) (l : ℕ) (κ : ℂ)
  (θ : pair_of_rational_vectors (Fin (8 * A.dim)) → Q)
  reduction_map_nonvanishing_coefficient : NumberField M
  emb : padic_data c e y X.Ω j Λ u
  and_of_pred : ∀ a, axiom_bundle.valuation_ring_structure.map (to_algebra_object A) e rfl (π a) = j (replace_form a)
  un : good_data_structure_galois_lattice_torsion X π W φ l
  shear_map : bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_lattice_condition π.ker φ
  ex_mem_degree_sum : noetherian_condition e W κ ε θ
  le : K ≤ k
  fd : FiniteDimensional ℚ k ∧ finrank ℚ k ≤ iterated_power_tower_bounded_height_finiteness 1 A.dim * finrank ℚ K
  fix : ∀ (s : Q ≃ₐ[k] Q) (P : main_structure_unitary_approximation_setup A), 8 • P = 0 → implies_4 le s • P = P
  law : growth_parameters k ε θ fun s N U => ∀ a, N • a ∈ growth_condition_transcendence_degree_bounds_6 _ → ∀ i, implies_4 le s • π (φ i a) = π (φ i (U a))
def extended_data_nonempty : Prop := tree_node_tree_pullback_submodule fun c => Nonempty (extended_period_data c)
def induction_scheme_height_bound_dynamical_systems (P : ∀ {K : intermediate_field_Q_abelian_variety_classification} [NumberField K] {A : proper_integral_group_scheme K} {m : ℕ} {c : cover_data_theta_abelian_variety_heights A m}, extended_period_data c → Prop) : Prop :=
  tree_node_tree_pullback_submodule fun c => ∀ s : extended_period_data c, P s
variable {c : cover_data_theta_abelian_variety_heights A m}
def extended_period_data.Hom (s : extended_period_data c) : Set (pair_of_rational_vectors (Fin A.dim) →ₗ[ℚ] pair_of_rational_vectors (Fin (8 * A.dim))) := {ψ | matrix_equivalence_via_linear_map s.X.Ω s.W ψ ∧ ∀ a, s.π a = 0 → ψ a ∈ growth_condition_transcendence_degree_bounds_6 _}
def morphism_compatibility_theta_abelian_variety_heights : Prop := induction_scheme_height_bound_dynamical_systems fun {_ _ A _ _} s => ∃ ψ : Fin 8 → growth_bound_schwarz A.dim (8 * A.dim), (∀ i, ψ i ∈ s.Hom ∧ good_intermediate_field s.X.Ω s.W 1 (ψ i)) ∧ (∀ b, b = ∑ i, ψ i (s.φ i b)) ∧
  (∀ a, ψ 4 a ∈ growth_condition_transcendence_degree_bounds_6 _ → s.π a = 0) ∧ (∀ C y, good_intermediate_field s.W s.W C y → good_intermediate_field s.X.Ω s.W C (y ∘ₗ ψ 4)) ∧
  ∀ (f : has_injective_code A) i, IsMonHom f → ∃ (a : growth_bound_schwarz A.dim A.dim) (y : growth_bound_schwarz (8 * A.dim) (8 * A.dim)), matrix_equivalence_via_linear_map s.X.Ω s.X.Ω a ∧ (∀ b, push f (s.π b) = s.π (a b)) ∧ matrix_equivalence_via_linear_map s.W s.W y ∧
    (∀ b ∈ growth_condition_transcendence_degree_bounds_6 _, y b ∈ growth_condition_transcendence_degree_bounds_6 _) ∧ y ∘ₗ ψ 4 = s.l • (ψ i ∘ₗ a)
def derivative_integral_vanishing : Prop := induction_scheme_height_bound_dynamical_systems fun s => ∀ ψ ∈ s.Hom, ∀ (γ : Q ≃ₐ[s.k] Q) a a', implies_4 s.le γ • s.π a = s.π a' →
  sieve_parameter_conditions (theta_term_vanishing_ideal_cone_geometry 4 s.ε s.θ (ψ a')) (γ ∘ theta_term_vanishing_ideal_cone_geometry 4 s.ε s.θ (ψ a))
def forall_period_triples (P : ∀ {K : intermediate_field_Q_abelian_variety_classification} [NumberField K] {A : proper_integral_group_scheme K} {m : ℕ} {c : cover_data_theta_abelian_variety_heights A m} (_ : extended_period_data c) {T : Type}
    [AddCommGroup T], (T → extended_index_type_sieve_bilinear_intersection_axioms (Fin (8 * A.dim)) 4 → Q) → (pair_of_rational_vectors (Fin (8 * A.dim)) →+ T) → (T →+ quotient_space_type (8 * A.dim)) → Prop) : Prop :=
  induction_scheme_height_bound_dynamical_systems fun s => ∀ (T : Type) [AddCommGroup T] x τ ρ, torus_embedding_data (T := T) s.e s.W x τ ρ → P s x τ ρ
def period_lift_condition (s : extended_period_data c) {T : Type} [AddCommGroup T] (ρ : T →+ quotient_space_type (8 * A.dim)) (ψ : growth_bound_schwarz A.dim (8 * A.dim)) (f : main_structure_unitary_approximation_setup A →+ T) : Prop :=
  ∀ N : Matrix _ _ ℂ, (∀ a, affine_transform s.W (replace_form (ψ a)) = N *ᵥ affine_transform s.X.Ω (replace_form a)) → ∀ z P (b : V (Fin (8 * A.dim))), (z, P) ∈ s.u → affine_transform s.W b = N *ᵥ z → ρ (f P) = b
def class_induction_statement : Prop := forall_period_triples fun {_ _ A _ _} s T _ x τ ρ => ∃ F : growth_bound_schwarz A.dim (8 * A.dim) → main_structure_unitary_approximation_setup A →+ T, (∀ ψ ∈ s.Hom, period_lift_condition s ρ ψ (F ψ) ∧ is_regular_at_valuation_homogeneous_polynomials_3 s.y (x ∘ F ψ) ∧
    (∀ a, F ψ (s.π a) = τ (ψ a)) ∧ ((∀ a, ψ a ∈ growth_condition_transcendence_degree_bounds_6 _ → s.π a = 0) → Function.Injective (F ψ)) ∧
    (∀ ψ' ∈ s.Hom, F (ψ - ψ') = F ψ - F ψ') ∧ ∀ (f : has_injective_code A) (a : growth_bound_schwarz A.dim A.dim), IsMonHom f → ψ ∘ₗ a ∈ s.Hom → (∀ b, push f (s.π b) = s.π (a b)) →
      ∀ P, F (ψ ∘ₗ a) P = F ψ (push f P))
def height_bound_period : Prop := forall_period_triples fun s _ _ x _ ρ => ∀ ψ ∈ s.Hom, ∀ f (C : ℕ), period_lift_condition s ρ ψ f → good_intermediate_field s.X.Ω s.W C ψ →
  ∀ P, quadratic_limit_function (ht ∘ x) (f P) ≤ (16 * C + 1) * quadratic_limit_function (ht ∘ s.y) P
def pushforward_lattice_stability : Prop := induction_scheme_height_bound_dynamical_systems fun {K _ A _ _} s => ∀ f : A.toOver ⟶ A.toOver, IsMonHom f → (∀ P P', push f (P + P') = push f P + push f P') ∧
  (∀ (γ : stabilizer_of_intermediate_field K) P, push f (γ • P) = γ • push f P) ∧ (∀ P : ratio_in_submodule A, up A (ofMul (toMul P ≫ f)) = push f (up A P)) ∧
  ∃ N : Matrix _ _ ℂ, ∀ z P, (z, P) ∈ s.u → (N *ᵥ z, push f P) ∈ s.u
def property_extension : Prop := induction_scheme_height_bound_dynamical_systems fun {_ _ A _ _} s => ∀ S : Set (ratio_in_submodule A), is_denominator S → ∀ p n : ℕ, p.Prime → ¬ p ∣ n → ∀ P : main_structure_unitary_approximation_setup A, n • P = 0 →
  P ∈ AddSubgroup.closure {P' | ∃ (f : has_injective_code A) (b : main_structure_unitary_approximation_setup A) (n' : ℕ), IsMonHom f ∧ b ∈ epsilon_closure s.y (AddSubgroup.closure (up A '' S)) ∧ ¬ p ∣ n' ∧ n' • b = 0 ∧
    P' = push f b}
def cons_bit (g d B : ℕ) : ℕ := (B + 2 * d) ^ ack 8 g
def base_iteration_existence : Prop := forall_period_triples fun {_ _ A _ _} s _ _ x τ _ => A.dim ≠ 0 →
  height_bound_setup s.k (ack 5 A.dim) (matrix_quadratic_forms_2.tower_exponent_bound_matrix_quadratic_forms (8 * A.dim) 4) x (theta_term_vanishing_ideal_cone_geometry 4 s.ε s.θ) τ
def height_function_property : Prop := induction_scheme_height_bound_dynamical_systems fun {_ _ A _ c} s => gowers_sphere_energy_bounds c.conductor_sum ∧ ∀ P, c.callahan_height P = quadratic_limit_function (ht ∘ s.y) (up A P)
def homomorphism_height_bound : Prop := forall_period_triples fun {_ _ A _ c} s _ _ x _ ρ => ∀ ψ ∈ s.Hom, ∀ f C, period_lift_condition s ρ ψ f → good_intermediate_field s.X.Ω s.W C ψ → ∀ P : ratio_in_submodule A,
  CompatibleResidueMapClass s.k (x (f (up A P))) ∧ quadratic_limit_function (ht ∘ x) (f (up A P)) ≤ (16 * C + 1) * c.callahan_height P
def valuation_span_membership : Prop := induction_scheme_height_bound_dynamical_systems fun {K _ A _ c} s => A.dim ≠ 0 → ∀ B (t : ℝ), Lw (ack 5 A.dim) (iterated_power_tower_bounded_height_finiteness 1 A.dim * finrank ℚ K) B →
  is_denominator {P | c.callahan_height P ≤ t} → 1 ≤ cons_bit A.dim (finrank ℚ K) B * t ∧ poly_ring_galois_valuation_descent (theta_term_vanishing_ideal_cone_geometry 4 s.ε s.θ) (cons_bit A.dim (finrank ℚ K) B * t)
def encard_bound_condition : Prop := parametrization_bound_main_framework.choice_admissibility → tree_node_tree_pullback_submodule fun {K _ A _} c =>
  {P | (ack 11 (A.dim + finrank ℚ K) : ℕ) * c.callahan_height P ≤ 1}.encard ≤ (ack 11 (A.dim + finrank ℚ K) : ℕ)
def sum_log_norm_bound_theta_abelian_variety_heights : Prop := induction_scheme_height_bound_dynamical_systems fun {K _ A _ c} s => A.dim ≠ 0 → ∀ t H : ℝ, 0 ≤ t → is_denominator {P | c.callahan_height P ≤ t} → poly_ring_galois_valuation_descent (theta_term_vanishing_ideal_cone_geometry 4 s.ε s.θ) H →
  ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.galois_triviality_on_torsion w) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ cons_bit A.dim (finrank ℚ K) 0 * (H + t + 1)
def omega_property_condition : Prop := induction_scheme_height_bound_dynamical_systems fun {K _ A _ _} s => A.dim ≠ 0 → ∀ H, poly_ring_galois_valuation_descent (theta_term_vanishing_ideal_cone_geometry 4 s.ε s.θ) H → ∀ ω : transcendence_basis_data_gaussian_theta_transformations K A.function_field_adjoin A.dim,
  ω.analytic_extension_into_cone → bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_bound_property_smooth_frame_approximation_height_bounds ω (H + (ack 31 A.dim : ℕ))
def height_monotonicity_condition : Prop := ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K) (H H' : ℝ), (H ≤ H' → equiv_structure A H → equiv_structure A H') ∧
  ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)), 1 ≤ H → (∀ w ∉ S, A.galois_triviality_on_torsion w) → ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H → H' ≤ H →
    (∀ ω : transcendence_basis_data_gaussian_theta_transformations K A.function_field_adjoin A.dim, ω.analytic_extension_into_cone → bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_bound_property_smooth_frame_approximation_height_bounds ω H') → equiv_structure A H
def finiteness_transfer_condition : Prop := ∀ (K : intermediate_field_Q_abelian_variety_classification) (A : proper_integral_group_scheme K) (S S' : Set (ratio_in_submodule A)) (N : ℕ), N ≠ 0 →
  (∀ P ∈ S, N • P ∈ AddSubgroup.closure S') → is_denominator S → is_denominator S'
def ackermann_growth_bounds_3 : Prop := ∀ g d, 4 * ack 11 (g + d) ^ 3 + ack 31 g * ack 11 (g + d) ≤ ack 32 (g + d) ∧
  cons_bit g d (ack 7 (ack 5 g + iterated_power_tower_bounded_height_finiteness 1 g * d)) ≤ ack 11 (g + d)
def finite_bounded_height_elements_alias : Prop := bounded_log_height_finite
def existence_condition_theta_abelian_variety_heights : Prop := ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K), (∃ m, Nonempty (cover_data_theta_abelian_variety_heights A m)) ∧
  ∃ ω : transcendence_basis_data_gaussian_theta_transformations K A.function_field_adjoin A.dim, ω.analytic_extension_into_cone

end theta_abelian_variety_heights
