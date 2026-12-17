import Proofs.abelian_variety_heights
import Proofs.lattice_analytic_vanishing
import Proofs.local_trivialization_compatibility
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights
open galois_stabilizer_arithmetic group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure Matrix Module
open scoped ComplexOrder
section
variable {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G]
structure graded_system (e : Q →+* ℂ) (Λ : AddSubgroup (Fin g → ℂ)) (u : AddSubgroup ((Fin g → ℂ) × G)) (H : Matrix (Fin g) (Fin g) ℂ)
    (y : G → I → Q) : Prop where
  ex : ∃ ϑ, theta_function_transformation_theta_function_analytic_lattice Λ H ϑ ∧ (∀ z, ϑ z ≠ 0) ∧ ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)
structure Base (Λ : AddSubgroup (Fin g → ℂ)) (u : AddSubgroup ((Fin g → ℂ) × G)) : Prop where
  lattice_span : lattice_relation_data Λ
  proj_comp_distrib : ∃ (n : ℕ) (Λ' : _) (f : _ → Fin n → ℂ), Λ ≤ Λ' ∧ T_analytic_structure (RingHom.id ℂ) Λ' f
  mvpoly_eq_sum_monomials_from_support : ∀ a, ∃ z, (z, a) ∈ u
  ker : (∀ z, (z, 0) ∈ u ↔ z ∈ Λ) ∧ ∀ a, (0, a) ∈ u → a = 0
  tor : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ a, (z, a) ∈ u
def is_regular_at_valuation_homogeneous_polynomials_3 {I' : Type} (y : G → I → Q) (y' : G → I' → Q) : Prop := ∀ η ≠ 0, ∀ η' ≠ 0,
  (∀ P : MvPolynomial (I ⊕ I') Q, (∀ a (n : ℕ) (c c' : Q), n ≠ 0 → n • a = 0 → P.eval (Sum.elim (c • y a) (c' • y' a)) = 0) →
    P.eval (Sum.elim η η') = 0) ↔ ∃ a, sieve_parameter_conditions η (y a) ∧ sieve_parameter_conditions η' (y' a)
end
def universal_over_base (P : ∀ {g : ℕ} {G : Type} [AddCommGroup G], (Q →+* ℂ) → AddSubgroup (Fin g → ℂ) → AddSubgroup ((Fin g → ℂ) × G) → Prop) :
    Prop := ∀ (g : ℕ) (G : Type) [AddCommGroup G] e Λ (u : AddSubgroup ((Fin g → ℂ) × G)), Base Λ u → P e Λ u

def ackermann_growth_bound_theta_abelian_variety_heights : Prop := ∀ g, 0 < g → 9 * (1 + iterated_power_tower_bounded_height_finiteness 1 g) * (iterated_power_tower_bounded_height_finiteness 5 (ack 5 g) + ack 7 (8 * g)) ≤ ack 8 g ∧ 9 * ack 6 (g + 9) ^ 2 ≤ ack 7 g ∧
  ∀ d, 17 * ack 8 (ack 5 g + iterated_power_tower_bounded_height_finiteness 1 g * d) ≤ ack 11 (g + d)
def bounded_height_difference : Prop := ∀ (E I I' J : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype I] [Fintype I']
  [Fintype J] (e : Q →+* ℂ) (α : E → I → ℂ) (β : E → I' → ℂ) (f : E → J → ℂ) (C : Set E), Differentiable ℂ α → Differentiable ℂ β →
  (∀ z, α z ≠ 0 ∧ β z ≠ 0) → Cone Set.univ f → IsCompact C →
  (∀ z, ∃ w ∈ C, ∃ c c' : ℂ, α z = c • α w ∧ β z = c • β w ∧ f z = c' • f w) →
    ∃ B : ℝ, ∀ z a b (s t : ℂ), α z = s • (e ∘ a) → β z = t • (e ∘ b) → |ht a - ht b| ≤ B
def height_bounded_symmetric : Prop := universal_over_base fun {_ G} _ e Λ u => ∀ (I : Type) [Fintype I] H (y : G → I → Q), graded_system e Λ u H y →
  gowers_sphere_energy_bounds (ht ∘ y) ∧ ∃ C, ∀ a, |ht (y a) + ht (y (-a)) - 2 * quadratic_limit_function (ht ∘ y) a| ≤ C
def height_subadditivity_theta_abelian_variety_heights : Prop := universal_over_base fun {_ G} _ e Λ u => ∀ (I₁ I₂ I : Type) [Fintype I₁] [Fintype I₂] [Fintype I] H₁ H₂ H (y₁ : G → I₁ → Q)
  (y₂ : G → I₂ → Q) (y : G → I → Q) (j k : ℕ), graded_system e Λ u H₁ y₁ → graded_system e Λ u H₂ y₂ → graded_system e Λ u H y → j • H₁ + H₂ = k • H →
    ∀ a, j * quadratic_limit_function (ht ∘ y₁) a ≤ k * quadratic_limit_function (ht ∘ y) a
def direct_sum_submodule_correspondence : Prop := universal_over_base fun {_ G} _ e Λ u => ∀ (I I' : Type) [Fintype I] [Fintype I'] H H' ϑ (y : G → I → Q) (y' : G → I' → Q),
  theta_function_transformation_theta_function_analytic_lattice Λ H ϑ → (∀ z, ϑ z ≠ 0) → (∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)) →
  (∀ z (c : ℂ) η, ϑ z = c • (e ∘ η) → ∃ a, (z, a) ∈ u) → graded_system e Λ u H' y' → is_regular_at_valuation_homogeneous_polynomials_3 y y'
def independence_preservation_under_equiv : Prop := ∀ (G I I' : Type) [AddCommGroup G] [Fintype I] [Fintype I'] (y : G → I → Q) (z : G → I' → Q) (s : Q ≃+* Q)
  (ρ : G ≃+ G), (∀ a, y a ≠ 0 ∧ z a ≠ 0) → (∀ a b, sieve_parameter_conditions (y a) (y b) → a = b) → is_regular_at_valuation_homogeneous_polynomials_3 y z → (∀ a, sieve_parameter_conditions (y (ρ a)) (s ∘ y a)) →
    (∀ S, epsilon_closure y S ⊆ epsilon_closure z S ∧ epsilon_closure y S ⊆ epsilon_closure (fun a => to_function (z (ρ a)) (s ∘ z a)) S) ∧
      ((∀ a, IsOfFinAddOrder a → sieve_parameter_conditions (z (ρ a)) (s ∘ z a)) → ∀ a, sieve_parameter_conditions (z (ρ a)) (s ∘ z a))
structure torus_embedding_data {h : ℕ} {T : Type} [AddCommGroup T] (e : Q →+* ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (x : T → extended_index_type_sieve_bilinear_intersection_axioms (Fin h) 4 → Q)
    (τ : pair_of_rational_vectors (Fin h) →+ T) (ρ : T →+ V (Fin h) ⧸ fiber_structure h) : Prop where
  inj : Function.Injective ρ
  tor : ∀ a, ρ (τ a) = replace_form a
  val : ∀ t (v : V (Fin h)), ρ t = v → ∃ c : ℂ, to_int_finsupp 4 W v = c • (e ∘ x t)
  all : ∀ (v : V (Fin h)) (c : ℂ) η, to_int_finsupp 4 W v = c • (e ∘ η) → ∃ t, ρ t = v
def forall_valid_config (P : ∀ {h : ℕ}, (Q →+* ℂ) → Matrix (Fin h) (Fin h) ℂ → (ℚ → Q) → (pair_of_rational_vectors (Fin h) → Q) → Prop) : Prop :=
  ∀ h e (W : Matrix (Fin h) (Fin h) ℂ) c ε θ, noetherian_condition e W c ε θ → P e W ε θ
def holds_for_all_fields (P : ∀ {h : ℕ} {T : Type} [AddCommGroup T], (T → extended_index_type_sieve_bilinear_intersection_axioms (Fin h) 4 → Q) → (pair_of_rational_vectors (Fin h) → extended_index_type_sieve_bilinear_intersection_axioms (Fin h) 4 → Q) →
    (pair_of_rational_vectors (Fin h) →+ T) → Prop) : Prop := forall_valid_config fun e W ε θ => ∀ (T : Type) [AddCommGroup T] x τ ρ, torus_embedding_data (T := T) e W x τ ρ → P x (theta_term_vanishing_ideal_cone_geometry 4 ε θ) τ
def transcendence_basis_extension_main : Prop := forall_valid_config fun e W ε θ => (∃ L, compatible_shift_sequences (theta_term_vanishing_ideal_cone_geometry 4 ε θ) L) ∧ ∃ (T : Type) (_ : AddCommGroup T) (x τ ρ : _), torus_embedding_data (T := T) e W x τ ρ
def injective_spanning_property : Prop := holds_for_all_fields fun x ξ τ => (∀ a b, sieve_parameter_conditions (x a) (x b) → a = b) ∧ (∀ a, sieve_parameter_conditions (ξ a) (x (τ a))) ∧ (∀ b, b ∈ epsilon_closure x (Set.range τ)) ∧
  ∀ L, compatible_shift_sequences ξ L → additive_characteroid_structure x L
def base_property_specialization : Prop := holds_for_all_fields fun x _ _ => hermitian_complex_structure x
def growth_parameters {h : ℕ} (k : irreducible_bounded_degree) (ε : ℚ → Q) (θ : pair_of_rational_vectors (Fin h) → Q) (R : (Q ≃ₐ[k] Q) → ℕ → (pair_of_rational_vectors (Fin h) →ₗ[ℚ] pair_of_rational_vectors (Fin h)) → Prop) : Prop :=
  ∀ (s : Q ≃ₐ[k] Q) (N : ℕ), N ≠ 0 → ∃ U, group_action_lifting.commutes_with_family ε θ s (32 * N) U ∧ (∀ a, 32 • a ∈ growth_condition_transcendence_degree_bounds_6 _ → U a - a ∈ growth_condition_transcendence_degree_bounds_6 _) ∧ R s N U
def galois_equivariance_property_theta_abelian_variety_heights : Prop := forall_valid_config fun {h} _ _ ε θ => ∀ k, (growth_parameters k ε θ fun _ _ _ => True) → complex_analytic_structure k (16 ^ h) (theta_term_vanishing_ideal_cone_geometry 4 ε θ) ∧
  ∀ (s : Q ≃ₐ[k] Q) N U a, N ≠ 0 → group_action_lifting.commutes_with_family ε θ s (32 * N) U → (∀ a, 32 • a ∈ growth_condition_transcendence_degree_bounds_6 _ → U a - a ∈ growth_condition_transcendence_degree_bounds_6 _) → N • a ∈ growth_condition_transcendence_degree_bounds_6 _ →
    s ∘ theta_term_vanishing_ideal_cone_geometry 4 ε θ a = theta_term_vanishing_ideal_cone_geometry 4 ε θ (U a)
def good_intermediate_field {g h : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (C : ℕ) (y : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin h)) : Prop :=
  ∃ N : Matrix _ _ ℂ, (∀ a, affine_transform W (replace_form (y a)) = N *ᵥ affine_transform Ω (replace_form a)) ∧ ∀ a a' b b', affine_transform Ω a' = Complex.I • affine_transform Ω a →
    affine_transform W b = N *ᵥ affine_transform Ω a → affine_transform W b' = N *ᵥ affine_transform Ω a' → sym b' b ≤ C * sym a' a
def subgroup_closure_property : Prop := forall_valid_config fun {h} _ W ε θ => ∀ k : irreducible_bounded_degree, FiniteDimensional ℚ k → (growth_parameters k ε θ fun _ _ _ => True) →
  ∀ y : pair_of_rational_vectors (Fin h) →ₗ[ℚ] pair_of_rational_vectors (Fin h), matrix_equivalence_via_linear_map W W y → (∀ l ∈ growth_condition_transcendence_degree_bounds_6 _, y l ∈ growth_condition_transcendence_degree_bounds_6 _) →
    y ∈ AddSubgroup.closure {y' | good_intermediate_field W W ((2 * finrank ℚ k) ^ ack 7 h) y' ∧ ∀ l ∈ growth_condition_transcendence_degree_bounds_6 _, y' l ∈ growth_condition_transcendence_degree_bounds_6 _}

def polarization_existence_theta_abelian_variety_heights : Prop := ∀ g (Λ : AddSubgroup (Fin g → ℂ)) (H : Matrix (Fin g) (Fin g) ℂ), lattice_relation_data Λ → H.PosDef →
  (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (subfield_bounded_by_D_w H l l').im = n) → ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (n : ℕ), symmetric_positive_definite_imaginary Ω ∧ N.det ≠ 0 ∧ n ≠ 0 ∧
    (∀ a, N *ᵥ affine_transform Ω a ∈ Λ → a ∈ fiber_structure g) ∧ (∀ a ∈ fiber_structure g, N *ᵥ affine_transform Ω (n • a) ∈ Λ) ∧
    ∀ a b, sym a b = (subfield_bounded_by_D_w H (N *ᵥ affine_transform Ω a) (N *ᵥ affine_transform Ω b)).im
def abelian_variety_realization : Prop := ∀ (K : irreducible_bounded_degree) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (e : Q →+* ℂ) (ε : ℚ → Q) g Ω (j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 A e), (∀ t : ℚ, e (ε t) = ex t) → periodicity_data_structure A Ω j →
  ∃ (M : field_structure_def) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _), X.Ω = Ω ∧ abelian_module_periodicity_structure A X π ∧ ∀ a, axiom_bundle.valuation_ring_structure.map A e rfl (π a) = j (replace_form a)
def hermitian_form_existence : Prop := ∀ g h (Λ : AddSubgroup (Fin g → ℂ)) (W : Matrix (Fin h) (Fin h) ℂ) (N : Matrix (Fin h) (Fin g) ℂ), symmetric_positive_definite_imaginary W →
  (∀ l ∈ Λ, ∃ b ∈ fiber_structure h, affine_transform W b = N *ᵥ l) → ∃ H ϑ, theta_function_transformation_theta_function_analytic_lattice Λ H ϑ ∧ (∀ z w b b', affine_transform W b = N *ᵥ z → affine_transform W b' = N *ᵥ w →
    (subfield_bounded_by_D_w H z w).im = 16 * sym b b') ∧ ∀ z b, affine_transform W b = N *ᵥ z → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • to_int_finsupp 4 W b
def master_axioms : Prop := universal_over_base fun {_ G} _ e Λ u => ∀ (I I' : Type) [Fintype I] [Fintype I'] H H' (ϑ : _ → I → ℂ) (threshold_val : _ → I' → ℂ) (y : G → I → Q),
  theta_function_transformation_theta_function_analytic_lattice Λ H ϑ → theta_function_transformation_theta_function_analytic_lattice Λ H' threshold_val → (∀ z, ϑ z ≠ 0 ∧ threshold_val z ≠ 0) → (∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)) →
  (∀ z w (c : ℂ), ϑ z = c • ϑ w → z - w ∈ Λ) → (∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (η : _), threshold_val z = c • (e ∘ η)) →
    ∀ z a, (z, a) ∈ u → ∃ (c : ℂ) (η : _), threshold_val z = c • (e ∘ η)
def submodule_lattice_property : Prop := universal_over_base fun {g G} _ e Λ u => ∀ (I : Type) [Fintype I] H (y : G → I → Q) (Γ : AddSubgroup G), graded_system e Λ u H y →
  ∃ (U : Submodule ℂ (Fin g → ℂ)) (N : ℕ), N ≠ 0 ∧ (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) ∧
    ∀ z a, (z, a) ∈ u → (z ∈ U → a ∈ epsilon_closure y Γ) ∧ (a ∈ Γ → ∃ l ∈ Λ, N • z - l ∈ U)
def subgroup_from_local_data : Prop := universal_over_base fun {g G} _ e Λ u => ∀ (I : Type) [Fintype I] H ϑ (y : G → I → Q) (U : Submodule ℂ (Fin g → ℂ)) (n : ℕ),
  theta_function_transformation_theta_function_analytic_lattice Λ H ϑ → (∀ z, ϑ z ≠ 0) → (∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)) → (∀ z w (c : ℂ), ϑ z = c • ϑ w → z - w ∈ Λ) →
  n ≠ 0 → (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) → (∀ b, b ∈ epsilon_closure y {a | ∃ z, ∃ l ∈ Λ, (z, a) ∈ u ∧ n • z - l ∈ U}) → U = ⊤

end theta_abelian_variety_heights
