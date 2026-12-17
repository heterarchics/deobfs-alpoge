import Proofs.analytic_derivations_independence
import Proofs.bounded_lattice_approximation_2
import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic
open Matrix Complex MvPolynomial
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds chain_threshold_structure is_algebraically_dependent matrix_eq_entrywise ex)
namespace bounded_lattice_approximation
open matrix_quadratic_form_bounds.F

theorem symmetric_matrix_counting_union (p2 : lie_adjoint_and_bilinear_forms) {A κ : Type} [Fintype κ] {X W : Set A} {θ : A → κ → ℂ} {𝒯} (monomial_to_poly : presentation_data_descent_data_frobenius_lifting X θ 𝒯)
    {𝒞 : Set (Set A)} (w : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W) (c : 𝒞.Countable) (cl : ∀ Z ∈ 𝒞, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization θ) Z)
    (s : W ⊆ ⋃₀ 𝒞) : ∃ Z ∈ 𝒞, W ⊆ Z := by
  by_contra ne
  have slice_by_bool : W ⊆ X := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  have : ∀ Z : 𝒞, ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ z ∈ Z.1, eval (θ z) P = 0) ∧
      ∃ v ∈ W, eval (θ v) P ≠ 0 := fun Z => by
    obtain ⟨v, a, b⟩ := Set.not_subset.1 fun h => ne ⟨Z, Z.2, h⟩
    obtain ⟨T, hT, e⟩ := cl Z Z.2
    by_contra z
    refine b (e.symm.subset ⟨slice_by_bool a, fun f hf => by_contra fun h => ?_⟩)
    obtain ⟨k, P, hP, -, rfl⟩ := hT hf
    exact z ⟨k, P, hP, fun u hu => (e.subset hu).2 _ hf, v, a, h⟩
  choose k P hP z v boolean_component_weight nz using this
  have := c.to_subtype
  obtain ⟨p, hp, l⟩ := (p2 A κ X θ 𝒯 monomial_to_poly).1 W _ w (Set.countable_range fun q : 𝒞 × (κ →₀ ℕ) => (P q.1).coeff q.2)
  obtain ⟨Z, a, b⟩ := s hp
  exact nz ⟨Z, a⟩ ((l (boolean_component_weight ⟨Z, a⟩)).2 _ ⟨_, _, hP ⟨Z, a⟩, fun m => ⟨(_, m), rfl⟩, rfl⟩ (z _ p b))

theorem orbit_triviality (p2 : lie_adjoint_and_bilinear_forms) (lv : F.theta_abelian_variety_heights) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (action_preserves_subspace_and_rank : F.axiom_equivariance) (alg : master_axioms) : G.irreducible_component_condition := by
  classical
  intro D M κ _ θ 𝒯 m0 ad_J_is_idempotent_cubed b
  have e2_matrix_product := fun U y o => (alg D M κ θ 𝒯 m0 ad_J_is_idempotent_cubed b U y o).1
  refine ⟨⟨by rintro _ ⟨U, y, o, rfl⟩; exact e2_matrix_product U y o, fun W w => ?_⟩, fun W 𝒞 w => symmetric_matrix_counting_union p2 b.model w⟩
  have slice_by_bool : W ⊆ D.X := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  obtain ⟨y₁, h₁⟩ := w.2.1
  have ex : ∃ m, ∃ U y, D.compatible_tau_lie U y ∧ W ⊆ jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y) ∧ D.product_height U y = m :=
    ⟨_, ⊤, y₁, ⟨slice_by_bool h₁, fun _ _ _ _ => trivial, fun _ _ => L.mem_real_span_top⟩, fun v h => subset_of_saturation _ _ ⟨slice_by_bool h, L.mem_real_span_top⟩, rfl⟩
  obtain ⟨U, y, o, s, e⟩ := Nat.find_spec ex
  refine ⟨_, ⟨⟨U, y, o, rfl⟩, s⟩, ?_⟩
  rintro _ ⟨⟨U', y', o', rfl⟩, s'⟩
  have : Countable (sq_matrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (gl_int D.n) := Units.val_injective.countable
  have k : ∀ γ ∈ D.tag_of M, ∀ x ∈ D.shifted_set U y ∩ multiplicative_action_instance γ '' D.shifted_set U' y', ∃ V ≤ U, D.compatible_tau_lie V x ∧
      D.shifted_set U y ∩ multiplicative_action_instance γ '' D.shifted_set U' y' = D.shifted_set V x := fun γ h x hx => by
    obtain ⟨t1, t2, -⟩ := transpose_2 lv action_preserves_subspace_and_rank (((lv D M).1 γ).1 h).1 o'
    rw [t2] at hx ⊢
    refine ⟨_, inf_le_left, L.inter_simultaneous_diagonalization_lie ((galois_gl_finite_fiber_3 D U y o).1 x hx.1).1 ((galois_gl_finite_fiber_3 D _ _ t1).1 x hx.2).1, ?_⟩
    rw [← equivalence_of_members hx.1.2, ← equivalence_of_members hx.2.2]
    exact Set.ext fun v => ⟨fun a => ⟨a.1.1, L.real_span_inf.ge ⟨a.1.2, a.2.2⟩⟩,
      fun a => ⟨⟨a.1, (L.real_span_inf.le a.2).1⟩, a.1, (L.real_span_inf.le a.2).2⟩⟩
  obtain ⟨_, ⟨γ, ⟨h, x, hx⟩, rfl⟩, c⟩ := symmetric_matrix_counting_union p2 b.model w ((Set.to_countable
    {γ ∈ D.tag_of M | (D.shifted_set U y ∩ multiplicative_action_instance γ '' D.shifted_set U' y').Nonempty}).image
      fun γ => jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y ∩ multiplicative_action_instance γ '' D.shifted_set U' y')) (by
    rintro _ ⟨γ, ⟨h, x, hx⟩, rfl⟩
    obtain ⟨V, -, a, d⟩ := k γ h x hx
    simp only [d]; exact (e2_matrix_product V x a).1) fun v boolean_component_weight => by
    obtain ⟨δ, a, x, hx, rfl⟩ := s boolean_component_weight
    obtain ⟨δ', a', x', hx', f⟩ := s' boolean_component_weight
    have m : x ∈ D.shifted_set U y ∩ multiplicative_action_instance (δ⁻¹ * δ') '' D.shifted_set U' y' :=
      ⟨hx, x', hx', by rw [action_composition_group_action_height_bounds_2, ← f, ← action_composition_group_action_height_bounds_2, inv_mul_cancel, gl_rep_one]⟩
    exact ⟨_, ⟨δ⁻¹ * δ', ⟨mul_mem (inv_mem a) a', x, m⟩, rfl⟩, δ, a, x, m, rfl⟩
  obtain ⟨V, le, a, d⟩ := k γ h x hx
  obtain ⟨j_invariant_formula, em⟩ := (galois_gl_finite_fiber_3 D U y o).1 x hx.1
  simp only [d] at c
  have q := ((galois_gl_finite_fiber_3 D V x a).2.1 U j_invariant_formula fun v h => ⟨h.1, integral_form_monotone le h.2⟩).2
    (by rw [em, e]; exact Nat.find_min' ex ⟨V, x, a, c, rfl⟩)
  rw [equivalence_of_members hx.1.2, ← d] at q
  rintro _ ⟨δ, a, v, boolean_component_weight, rfl⟩
  obtain ⟨u, hu, rfl⟩ := (q.symm.subset boolean_component_weight).2
  exact ⟨δ * γ, mul_mem a h, u, hu, (action_composition_group_action_height_bounds_2 _ _ _).symm⟩
end bounded_lattice_approximation

end almost_complex_lattice_automorphic
