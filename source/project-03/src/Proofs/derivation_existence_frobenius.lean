module
public import Proofs.graded_presentation_atlas

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

open MvPolynomial

def auxiliary_polynomial_system_height_bound_transcendence.has_derivations {k : Type} [Field k] {𝒮 : graded_ring_data k} {R : Type} [CommRing R]
    [Algebra k R] (M : auxiliary_polynomial_system_height_bound_transcendence 𝒮 R) (p : ℕ) (P : 𝒮.rational_approximation_data → 𝒮.Frame → MvPolynomial 𝒮.Coord R) :
    Prop :=
  ∃ (δ : M.poly_system_type → R) (chosen_elem : 𝒮.Frame → Fin 𝒮.dim → M.polynomial_dual_number_geometry.triple_from_pair)
    (ϖ : 𝒮.Frame → 𝒮.Coord → Fin 𝒮.dim → M.polynomial_dual_number_geometry.triple_from_pair), p_derivative_structure p M.polynomial_dual_number_geometry.base 1 δ ∧
    (∀ f, M.polynomial_dual_number_geometry.frobenius_congruence_condition_descent_data_frobenius_lifting p (M.comm_ring_polynomial_derivative_structure f) δ (chosen_elem f) (ϖ f)) ∧
    ∀ l f, P l f = M.dual_number_component_extraction.polynomial l.1 l.2 (chosen_elem f) (ϖ f)

def extended_polynomial_valuation_conditions.algebra_has_derivations {k : Type} [Field k] {𝒮 : graded_ring_data k} (𝒜 : extended_polynomial_valuation_conditions 𝒮) (p : ℕ)
    (P : 𝒮.rational_approximation_data → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red) : Prop :=
  𝒜.gen.has_derivations p (fun l f => map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen) (P l f)) ∧
    ∀ a, (𝒜.loc a).has_derivations p fun l f => map ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) (P l f)

def global_derivations_exist : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' ι B S R K) (ε : R)
    (δ : B → R), p_derivative_structure p 𝒟.base ε δ → ∃ ϖ, 𝒟.frobenius_splitting_condition p ε δ ϖ

theorem global_derivations_proved (h : base_to_red_extension_exists) (h' : dual_basis_from_lift_exists) : global_derivations_exist := by
  intro p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ hδ
  obtain ⟨δ', h_delta_prime_bound⟩ := h p g n n' ι B S R K 𝒟 ε δ hδ
  exact h' p g n n' ι B S R K 𝒟 ε δ δ' h_delta_prime_bound

def module_derivations_exist : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒮 : graded_ring_data k) (R : Type)
    [CommRing R] [Nontrivial R] [Algebra k R] (M : auxiliary_polynomial_system_height_bound_transcendence 𝒮 R), ∃ P, M.has_derivations p P

def module_derivations_implication : Prop := lifting_property_formally_smooth → frobenius_splitting_identities → global_derivations_exist → module_derivations_exist

def derivation_uniqueness_descent_data_frobenius_lifting_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : graded_ring_data k)
    (R : Type) [CommRing R] [Nontrivial R] [Algebra k R] (M : auxiliary_polynomial_system_height_bound_transcendence 𝒮 R)
    (P : 𝒮.rational_approximation_data → 𝒮.Frame → MvPolynomial 𝒮.Coord R) (l : 𝒮.rational_approximation_data) (f : 𝒮.Frame)
    (Q : MvPolynomial 𝒮.Coord R) (κ : R), M.has_derivations p P →
    IsUnit (M.coord (𝒮.red (𝒮.jacobian f))) →
    (∀ δ ϖ, p_derivative_structure p M.polynomial_dual_number_geometry.base 1 δ → M.polynomial_dual_number_geometry.frobenius_splitting_condition p 1 δ ϖ →
      eval (fun i => δ (algebraMap _ _ (𝒮.frame f i))) Q =
        κ * M.coord (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * M.dual_number_component_extraction.submatrix_deletion (RingHom.id R)
          l.1 l.2 fun a => M.dual_number_component_extraction.eval_variable_type (RingHom.id R) (ϖ a)) → Q = C κ * P l f

def algebra_derivations_implication_descent_data_frobenius_lifting_2 : Prop :=
  frobenius_splitting_identities → global_derivations_exist → char_p_evaluation_identity → mv_poly_eval_injective → derivation_uniqueness_descent_data_frobenius_lifting_2

def dual_extension_main_theorem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : graded_ring_data k)
    (𝒜 : extended_polynomial_valuation_conditions 𝒮), ∃ P, 𝒜.algebra_has_derivations p P

def iterated_growth_contradiction : Prop := module_derivations_exist → derivation_uniqueness_descent_data_frobenius_lifting_2 → char_p_evaluation_identity → dual_extension_main_theorem

def derivation_equivariance_descent_data_frobenius_lifting_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : graded_ring_data k)
    (𝒜 : extended_polynomial_valuation_conditions 𝒮) (P : 𝒮.rational_approximation_data → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.algebra_has_derivations p P →
    ∀ (t : kˣ) (z : k) l f,
      eval₂ (C.comp ((𝒜.graded_unit_scaling_alg_hom t).grading_aut : 𝒮.Red →+* 𝒮.Red))
        (fun i => (t : k) ^ p • X i + C (z • 𝒮.red (𝒮.frame f i) ^ p)) (P l f) =
          (t : k) ^ 𝒮.action_2 p • P l f

def frobenius_lift_consequence : Prop := frobenius_lift_existence_descent_data_frobenius_lifting → char_p_evaluation_identity → derivation_uniqueness_descent_data_frobenius_lifting_2 → derivation_equivariance_descent_data_frobenius_lifting_2

def frobenius_invariant_polynomial_property : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : graded_ring_data k)
    (𝒜 : extended_polynomial_valuation_conditions 𝒮) (P : 𝒮.rational_approximation_data → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.algebra_has_derivations p P →
    ∀ l f, (P l f).totalDegree ≤ 𝒮.dim ∧
      (∀ I : 𝒮.Coord →₀ ℕ, (P l f).coeff I = 0 ∨
        ∃ d : ℕ, (d : ℤ) + p * (I.degree : ℕ) = 𝒮.action_2 p ∧ (P l f).coeff I ∈ 𝒮.grade d) ∧
      ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (z : A),
        eval₂ x (fun i => t i + z * x (𝒮.red (𝒮.frame f i)) ^ p) (P l f) = eval₂ x t (P l f)

def frobenius_invariant_polynomial_main_hypothesis : Prop :=
  block_matrix_det_degree_bound → graded_eigenvector_characterization_descent_data_frobenius_lifting_3 → aeval_translation_invariance_descent_data_frobenius_lifting → derivation_equivariance_descent_data_frobenius_lifting_2 → frobenius_invariant_polynomial_property

def jacobian_weighted_evaluation_equality : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒮 : graded_ring_data k)
    (𝒜 : extended_polynomial_valuation_conditions 𝒮) (P : 𝒮.rational_approximation_data → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.algebra_has_derivations p P →
    ∀ l (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A), 𝒜.locally_factorable x →
      p_derivative_structure p (x.comp 𝒮.red) 1 δ → ∀ f f',
        x (𝒮.red (𝒮.jacobian f')) ^ (p * 𝒮.dim) * 𝒮.branch_scalar x δ f (P l f) =
          x (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * 𝒮.branch_scalar x δ f' (P l f')

def jacobian_weighted_evaluation_consequence : Prop := lifting_property_formally_smooth → char_p_evaluation_invariance_descent_data_frobenius_lifting_2 → jacobian_weighted_evaluation_equality

def nonvanishing_polynomial_existence_descent_data_frobenius_lifting_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒮 : graded_ring_data k)
    (𝒜 : extended_polynomial_valuation_conditions 𝒮) (P : 𝒮.rational_approximation_data → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.algebra_has_derivations p P →
    ∀ (A : Type) [Field A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (f : 𝒮.Frame), 𝒜.place_good_condition x →
      x (𝒮.red (𝒮.jacobian f)) ≠ 0 → ∃ l, eval₂ x t (P l f) ≠ 0

def consequence_of_setup_and_nonvanishing_implies_target : Prop := nonvanishing_polynomial_existence_descent_data_frobenius_lifting_3 → nonvanishing_polynomial_existence_descent_data_frobenius_lifting_2

def conclusion_bundle_implies_schwarz_mahler_bound : Prop := nonvanishing_linear_combination_descent_data_frobenius_lifting → main_good_predicate → simultaneous_nonvanishing_descent_data_frobenius_lifting_2

theorem main_implication_from_four_hypotheses (h₁ : dual_extension_main_theorem) (h₂ : frobenius_invariant_polynomial_property) (h₃ : jacobian_weighted_evaluation_equality)
    (h₄ : nonvanishing_polynomial_existence_descent_data_frobenius_lifting_2) : main_good_predicate := by
  intro p _ k _ _ _ 𝒮 𝒜
  obtain ⟨P, hP⟩ := h₁ p k 𝒮 𝒜
  exact ⟨P, fun l => ⟨fun f => (h₂ p k 𝒮 𝒜 P hP l f).1, fun f => (h₂ p k 𝒮 𝒜 P hP l f).2.1,
    fun f => (h₂ p k 𝒮 𝒜 P hP l f).2.2, h₃ p k 𝒮 𝒜 P hP l⟩, h₄ p k 𝒮 𝒜 P hP⟩

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
