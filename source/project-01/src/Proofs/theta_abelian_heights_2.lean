import Proofs.span_submodule_heights
import Proofs.abelian_variety_heights_2
import Proofs.poly_bound_scheme
import Proofs.abelian_torsion_points
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights
open CategoryTheory AlgebraicGeometry galois_stabilizer_arithmetic group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure Matrix Module
open Fintype (card)
open bounded_height_framework_2.gaussian_theta_transformations (proper_integral_group_scheme)
section
variable {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G] (e : Q →+* ℂ) (Λ : AddSubgroup (Fin g → ℂ))
  (u : AddSubgroup ((Fin g → ℂ) × G)) (H : Matrix (Fin g) (Fin g) ℂ)
structure theta_structure_theta_abelian_variety_heights (ϑ : (Fin g → ℂ) → I → ℂ) (y : G → I → Q) : Prop where
  base : Base Λ u
  fin_measurable : theta_function_transformation_theta_function_analytic_lattice Λ H ϑ
  ne : ∀ z, ϑ z ≠ 0
  val : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)
  inj : ∀ z w (c : ℂ), ϑ z = c • ϑ w → z - w ∈ Λ
  all : ∀ z (c : ℂ) η, ϑ z = c • (e ∘ η) → ∃ a, (z, a) ∈ u
def valuation_compatible_data (Γ : Set G) : Prop := ∀ N : Matrix (Fin g) (Fin g) ℂ, (∀ l ∈ Λ, N *ᵥ l ∈ Λ) → ∀ z, ∀ a ∈ Γ, (z, a) ∈ u → ∃ a' ∈ Γ, (N *ᵥ z, a') ∈ u
structure polarization_compatibility_structure (W : Matrix (Fin g) (Fin g) ℂ) (ρ : G →+ quotient_space_type g) : Prop where
  sg : symmetric_positive_definite_imaginary W
  lattice_span : ∀ a, affine_transform W a ∈ Λ ↔ a ∈ fiber_structure g
  subring_of_pairs : ∀ a t, (affine_transform W a, t) ∈ u ↔ ρ t = a
  form : ∀ a b, (subfield_bounded_by_D_w H (affine_transform W a) (affine_transform W b)).im = 16 * sym a b
def theta_span_characterization (ϑ : (Fin g → ℂ) → I → ℂ) : Prop := ∀ f : (Fin g → ℂ) → ℂ, Differentiable ℂ f →
  (∀ l ∈ Λ, ∀ z, f (z + l) = Complex.exp (Real.pi * (subfield_bounded_by_D_w H z l + subfield_bounded_by_D_w H l l / 2)) * f z) → ∃ c : I → ℂ, ∀ z, f z = c ⬝ᵥ ϑ z
end
def for_all_tuples_derivations (P : ∀ {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G], (Q →+* ℂ) → AddSubgroup (Fin g → ℂ) →
    AddSubgroup ((Fin g → ℂ) × G) → Matrix (Fin g) (Fin g) ℂ → ((Fin g → ℂ) → I → ℂ) → (G → I → Q) → Prop) : Prop :=
  ∀ (g : ℕ) (I G : Type) [Fintype I] [AddCommGroup G] e Λ (u : AddSubgroup ((Fin g → ℂ) × G)) H ϑ (y : G → I → Q),
    theta_structure_theta_abelian_variety_heights e Λ u H ϑ y → P e Λ u H ϑ y

def existence_of_theta_with_polarization_theta_abelian_variety_heights : Prop := forall_valid_config fun e W _ _ => ∀ (T : Type) [AddCommGroup T] x τ ρ, torus_embedding_data (T := T) e W x τ ρ →
  ∃ Λ u H ϑ, theta_structure_theta_abelian_variety_heights e Λ u H ϑ x ∧ polarization_compatibility_structure Λ u H W ρ ∧ theta_span_characterization Λ H ϑ
def exists_torsion_bound : Prop := for_all_tuples_derivations fun {g _ G} _ _ _ _ _ _ _ y => (∀ R, 2 * g ≤ R → bounded_torsion_finiteness y R) ∧ {a : G | 2 • a = 0}.encard = (4 ^ g : ℕ)
def main_invariance_theorem : Prop := holds_for_all_fields fun x _ _ => ∃ J : Matrix _ _ Q, (∀ a, sieve_parameter_conditions (x (-a)) (J *ᵥ x a)) ∧ ∀ a, 2 • a = 0 → J *ᵥ x a = x a
def equivalence_of_conditions : Prop := ∀ (k : irreducible_bounded_degree) [NumberField k] (ι G : Type) [Fintype ι] [AddCommGroup G] (x : G → ι → Q) L, additive_characteroid_structure x L → (∀ i, closure_under_ops_analytic_closure_operations k (L i)) →
  (∀ a b, sieve_parameter_conditions (x a) (x b) → a = b) → (∀ y ≠ 0, (∀ P, divisibility_at_point x P → P.eval y = 0) → ∃ a, sieve_parameter_conditions y (x a)) →
  (∀ P P', divisibility_at_point x (P * P') → divisibility_at_point x P ∨ divisibility_at_point x P') → (∀ (γ : Q ≃ₐ[k] Q) a, ∃ a', sieve_parameter_conditions (x a') (γ ∘ x a)) →
    ∃ (A : proper_integral_group_scheme k) (c : cover_data_theta_abelian_variety_heights A (card ι)) (θ : main_structure_unitary_approximation_setup A ≃+ G) (σ : Fin (card ι) ≃ ι),
      (∀ y, dual_transcendence_basis_transcendence_bounded_freeness c y → ∀ P, sieve_parameter_conditions (y P) (x (θ P) ∘ σ)) ∧ (∀ a, CompatibleResidueMapClass k (x a) → ∃ P, θ (up A P) = a) ∧ ∀ S : Set (ratio_in_submodule A),
        (∀ b, b ∈ epsilon_closure x (θ '' (up A '' S))) → ∀ O : A.toOver.left.Opens, Nonempty O → ∃ P ∈ S, divisibility_condition_construction_data P O
def existence_of_theta_decomposition : Prop := induction_on_setup fun _ _ _ x _ => ∀ e, ∃ (g : ℕ) (Λ : AddSubgroup (Fin g → ℂ)) (u H ϑ : _), theta_structure_theta_abelian_variety_heights e Λ u H ϑ x
def direct_sum_decomposition_property : Prop := for_all_tuples_derivations fun {g _ G} _ _ e Λ u _ _ y => for_all_tuples_derivations fun {g' _ G'} _ _ e' Λ' u' _ _ y' => e' = e →
  ∃ (Λ₂ : AddSubgroup (Fin (g + g') → ℂ)) (sum_problem_instance_parameters : AddSubgroup (_ × (G × G'))) (H₂ : _), Base Λ₂ sum_problem_instance_parameters ∧
    (graded_system e Λ₂ sum_problem_instance_parameters H₂ fun p => to_function (y p.1) (y' p.2)) ∧ ∀ z z', (Fin.append z z' ∈ Λ₂ ↔ z ∈ Λ ∧ z' ∈ Λ') ∧
      ∀ p, (Fin.append z z', p) ∈ sum_problem_instance_parameters ↔ (z, p.1) ∈ u ∧ (z', p.2) ∈ u'
def functoriality_and_additivity_property : Prop := (for_all_tuples_derivations fun {_ _ G} _ _ e Λ u _ _ _ => for_all_tuples_derivations fun {_ _ G'} _ _ e' Λ' u' H' _ y' => e' = e → ∀ N : Matrix _ _ ℂ,
    (∀ l ∈ Λ, N *ᵥ l ∈ Λ') → ∃ f : G →+ G', (∀ z a, (z, a) ∈ u → (N *ᵥ z, f a) ∈ u') ∧ graded_system e Λ u (Nᴴ * H' * N) (y' ∘ f)) ∧
  universal_over_base fun {_ G} _ e Λ u => ∀ (I I' : Type) [Fintype I] [Fintype I'] H H' (y : G → I → Q) (y' : G → I' → Q), graded_system e Λ u H y →
    graded_system e Λ u H' y' → (graded_system e Λ u (H + H') fun a => to_function (y a) (y' a)) ∧ (H = H' → quadratic_limit_function (ht ∘ y) = quadratic_limit_function (ht ∘ y')) ∧
      ∀ a, quadratic_limit_function (ht ∘ fun a => to_function (y a) (y' a)) a = quadratic_limit_function (ht ∘ y) a + quadratic_limit_function (ht ∘ y') a
def ring_equiv_preservation_property : Prop := for_all_tuples_derivations fun {g _ G} _ _ e Λ u _ _ x => ∀ L (s : Q ≃+* Q) g' (Λ' : AddSubgroup (Fin g' → ℂ)) u' H' threshold_val (Γ : AddSubgroup G),
  additive_characteroid_structure x L → (theta_structure_theta_abelian_variety_heights e Λ' u' H' threshold_val fun a => s ∘ x a) → (∀ b, b ∈ epsilon_closure x Γ) → henselian_fiber_existence x s Γ → ∃ N : Matrix (Fin g') (Fin g) ℂ,
    (∀ l ∈ Λ, N *ᵥ l ∈ Λ') ∧ ∀ z, ∀ a ∈ Γ, (z, a) ∈ u → (N *ᵥ z, a) ∈ u'
def height_uniqueness_property : Prop := for_all_tuples_derivations fun {_ _ G} _ _ e Λ u H _ x => ∀ W ρ (I' : Type) [Fintype I'] H' (z : G → I' → Q) (Γ : AddSubgroup G),
  polarization_compatibility_structure Λ u H W ρ → graded_system e Λ u H' z → (∀ b, b ∈ epsilon_closure x Γ) → valuation_compatible_data Λ u Γ → {a ∈ Γ | quadratic_limit_function (ht ∘ x) a = 0}.Finite →
  (∀ a ∈ Γ, quadratic_limit_function (ht ∘ z) a = quadratic_limit_function (ht ∘ x) a) → H' = H
def finite_zero_height_set : Prop := induction_on_setup fun k _ _ x _ => {a | CompatibleResidueMapClass k (x a) ∧ quadratic_limit_function (ht ∘ x) a = 0}.Finite
def lattice_pair_bound : Prop := induction_on_setup fun {ι T _} _ _ _ k _ _ x _ => ∀ e g (Λ : AddSubgroup (Fin g → ℂ)) u H ϑ W ρ (J : Matrix ι ι Q) (Γ : AddSubgroup T) s,
  theta_structure_theta_abelian_variety_heights e Λ u H ϑ x → polarization_compatibility_structure Λ u H W ρ → theta_span_characterization Λ H ϑ → (∀ a, sieve_parameter_conditions (x (-a)) (J *ᵥ x a)) → (∀ a, 2 • a = 0 → J *ᵥ x a = x a) →
  (∀ a ∈ Γ, CompatibleResidueMapClass k (x a)) → (∀ b, b ∈ epsilon_closure x Γ) → valuation_compatible_data Λ u Γ → henselian_fiber_existence x s Γ → matrix_linearization_on_set x s Γ
def sublevel_set_bound_property : Prop := induction_scheme_height_bound_dynamical_systems fun {K _ A _ c} s => A.dim ≠ 0 → ∀ t : ℝ, is_denominator {P | c.callahan_height P ≤ t} →
  1 ≤ (2 * finrank ℚ K) ^ ack 11 A.dim * t ∧ poly_ring_galois_valuation_descent (theta_term_vanishing_ideal_cone_geometry 4 s.ε s.θ) ((2 * finrank ℚ K) ^ ack 11 A.dim * t)

def uniform_bounded_torsion_property : Prop := forall_valid_config fun {h} _ W ε θ => ∀ k : irreducible_bounded_degree, FiniteDimensional ℚ k → (growth_parameters k ε θ fun _ _ _ => True) →
  ∀ U : Submodule ℂ (Fin h → ℂ), (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ affine_transform W '' fiber_structure h : Set _)) → ∃ (n C : ℕ) (y : growth_bound_schwarz h h) (N : Matrix _ _ ℂ),
    0 < n ∧ n ≤ (2 * finrank ℚ k) ^ ack 7 h ∧ good_intermediate_field W W C y ∧ (∀ l ∈ growth_condition_transcendence_degree_bounds_6 _, y l ∈ growth_condition_transcendence_degree_bounds_6 _) ∧ (∀ a, affine_transform W (replace_form (y a)) = N *ᵥ affine_transform W (replace_form a)) ∧
      (∀ z ∈ U, N *ᵥ z = 0) ∧ ∀ z, N *ᵥ z - n • z ∈ U
def dimension_one_membership : Prop := complex_torus_lattice.galois_automorphisms_alg_closure → induction_on_setup fun k R _ x _ => bounded_torsion_finiteness x R →
  {a | CompatibleResidueMapClass k (x a) ∧ IsOfFinAddOrder a}.encard ≤ ((2 * finrank ℚ k) ^ ack 7 R : ℕ)
def prime_divisibility_property : Prop := complex_torus_lattice.galois_automorphisms_alg_closure → forall_period_triples fun {K _ A _ _} s _ _ x _ ρ => A.dim ≠ 0 → ∀ ψ ∈ s.Hom, ∀ f C, period_lift_condition s ρ ψ f → good_intermediate_field s.X.Ω s.W C ψ →
  ∀ P : ratio_in_submodule A, ∃ n : ℕ, 0 < n ∧ n ≤ (2 * finrank ℚ K) ^ ack 10 A.dim ∧ ∀ p q, divisibility_at_point (fun m : ℤ => x (m • n • f (up A P))) (p * q) →
    divisibility_at_point (fun m : ℤ => x (m • n • f (up A P))) p ∨ divisibility_at_point (fun m : ℤ => x (m • n • f (up A P))) q
def small_height_element_count_bound : Prop := complex_torus_lattice.galois_automorphisms_alg_closure → tree_node_tree_pullback_submodule fun {K _ A _} c =>
  {P | ((2 * finrank ℚ K) ^ ack 13 A.dim : ℕ) * c.callahan_height P ≤ 1}.encard ≤ ((2 * finrank ℚ K) ^ ack 13 A.dim : ℕ)
def growth_rate_inequalities_theta_abelian_variety_heights : Prop := ∀ g, (0 < g → 9 * (1 + iterated_power_tower_bounded_height_finiteness 1 g) * (ack 8 (ack 5 g) + ack 7 (8 * g)) ≤ ack 10 g ∧
  9 * (1 + iterated_power_tower_bounded_height_finiteness 1 g) * (ack 11 (8 * g) + ack 10 g) ≤ ack 13 g ∧ 9 * iterated_power_tower_bounded_height_finiteness 9 g * ack 7 (iterated_power_tower_bounded_height_finiteness 9 g) ≤ ack 8 g) ∧
    ∀ d, 0 < d → 4 * ((2 * d) ^ ack 13 g) ^ 3 + ack 31 g * (2 * d) ^ ack 13 g ≤ (2 * d) ^ ack 32 g

end theta_abelian_variety_heights
