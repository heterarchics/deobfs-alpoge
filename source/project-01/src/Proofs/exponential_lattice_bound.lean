import Proofs.subgroup_closure_inequality
import Proofs.symplectic_lattice_geometry
set_option autoImplicit false
noncomputable section
namespace theta_abelian_variety_heights.P.exponential_bound_lattice_map
open Matrix vanishing_ideal_cone_geometry ring_automorphism_lifting.K complex_torus_lattice.P.polarization_and_intertwining_lift theta_abelian_variety_heights.P.lattice_symplectic_injectivity
open complex_torus_lattice (integer_matrix_cocycle)

theorem exponential_bound_inequality_exponential_bound_lattice_map (d w k a c e e' : ℕ) (hd : 0 < d) (hk : k ≤ w * d) (hb : 1 ≤ a) (he : 9 * (1 + w) * (a + c) ≤ e) (e_anticommutation : e ≤ e')
    (t : ℝ) (h : 1 ≤ (2 * ((w * d : ℕ) : ℝ)) ^ a * ((16 * ((2 * k) ^ c : ℕ) + 1) * max t 0)) :
    (2 * ((w * d : ℕ) : ℝ)) ^ a * ((16 * ((2 * k) ^ c : ℕ) + 1) * max t 0) ≤ (2 * (d : ℝ)) ^ e' * t := by
  simpa using subgroup_closure_and_power_inequalities.real_power_inequality_with_max 0 d w k a a c e' hd hk le_rfl hb (he.trans e_anticommutation) t (by simpa using h)

theorem ack_lower_bound_double_g (m g : ℕ) (hm : 5 ≤ m) : 2 * (8 * g) ≤ ack m g := by
  have h := ack_add_one_sq_lt_ack_add_three 2 g
  rw [ack_two] at h
  exact le_trans (by nlinarith) (h.trans (ack_le_ack hm le_rfl))

theorem stab_u {E G : Type} [AddCommGroup E] [AddCommGroup G] {Λ : AddSubgroup E} {u : AddSubgroup (E × G)}
    (ker : ∀ z, (z, 0) ∈ u ↔ z ∈ Λ) (N : E →+ E) (hN : ∀ l ∈ Λ, N l ∈ Λ) {S : Set G}
    (h : ∀ a ∈ S, ∃ z, ∃ a' ∈ AddSubgroup.closure S, (z, a) ∈ u ∧ (N z, a') ∈ u) (z : E) (a : G)
    (ha : a ∈ AddSubgroup.closure S) (hz : (z, a) ∈ u) : ∃ a' ∈ AddSubgroup.closure S, (N z, a') ∈ u := by
  obtain ⟨w, a', h1, h2, h3⟩ : ∃ z, ∃ a' ∈ AddSubgroup.closure S, (z, a) ∈ u ∧ (N z, a') ∈ u := by
    clear hz
    induction ha using AddSubgroup.closure_induction with
    | mem a ha => exact h a ha
    | zero => exact ⟨0, 0, zero_mem _, zero_mem _, by rw [map_zero]; exact zero_mem _⟩
    | add a b _ _ ha hb =>
      obtain ⟨z, a', h1, h2, h3⟩ := ha
      obtain ⟨w, b', nat_index_eq, pair_two_eq_add, pair_three_eq_mul⟩ := hb
      exact ⟨z + w, a' + b', add_mem h1 nat_index_eq, add_mem h2 pair_two_eq_add, by rw [map_add]; exact add_mem h3 pair_three_eq_mul⟩
    | neg a _ ha =>
      obtain ⟨z, a', h1, h2, h3⟩ := ha
      exact ⟨-z, -a', neg_mem h1, neg_mem h2, by rw [map_neg]; exact neg_mem h3⟩
  have := add_mem ((ker _).2 (hN _ ((ker (z - w)).1 (by simpa using sub_mem hz h2)))) h3
  exact ⟨a', h1, by simpa using this⟩

theorem bounded_nat_existence_transfer {h : ℕ} {W N : matrix_quadratic_form_bounds.valuation_ring_structure h} (hN : ∀ a ∈ group_action_lifting.T.fiber_structure h, ∃ a' ∈ group_action_lifting.T.fiber_structure h, affine_transform W a' = N *ᵥ affine_transform W a) :
    ∃ y : pair_of_rational_vectors (Fin h) →ₗ[ℚ] pair_of_rational_vectors (Fin h), (∀ a, affine_transform W (replace_form (y a)) = N *ᵥ affine_transform W (replace_form a)) ∧ ∀ l ∈ growth_condition_transcendence_degree_bounds_6 (Fin h), y l ∈ growth_condition_transcendence_degree_bounds_6 (Fin h) := by
  have key : ∀ k : matrix_quadratic_form_bounds.fin_g_coproduct h, ∃ m : matrix_quadratic_form_bounds.fin_g_coproduct h → ℤ, (matrix_quadratic_form_bounds.tau_matrix W *ᵥ fun i => (m i : ℂ)) = (N * matrix_quadratic_form_bounds.tau_matrix W) *ᵥ Pi.single k 1 := fun k => by
    obtain ⟨_, m, e⟩ := hN _ (group_action_lifting.T.polarization_lattice_membership.mem_implies_exists_l.2 (integral_lattice_valuation.integral_iff_image_in_lattice.1 (co_mem_lattice_iff_int.2 ⟨Pi.single k 1, rfl⟩)))
    obtain ⟨l, rfl⟩ := group_action_lifting.T.polarization_lattice_membership.mem_implies_exists_l.1 m
    have e1 : lattice_span l = approximation_from_matrix_structure_homogeneous_approximation_4 fun i => ((Sum.elim l.2 (-l.1) i : ℤ) : ℝ) := by ext <;> simp [approximation_from_matrix_structure_homogeneous_approximation_4, lattice_span]
    rw [e1, matrix_action_on_split_vector, complex_embedding_polarization_and_intertwining_lift, mulVec_mulVec] at e
    refine ⟨Sum.elim l.2 (-l.1), Eq.trans ?_ (e.trans ?_)⟩
    · simp only [Complex.ofReal_intCast]
    · congr 1
      ext i
      by_cases q : i = k <;> simp [Pi.single_apply, q]
  choose m hm using key
  have e : matrix_quadratic_form_bounds.tau_matrix W * integer_matrix_cocycle ℂ (of m)ᵀ = N * matrix_quadratic_form_bounds.tau_matrix W := by
    ext i k
    have := congrFun (hm k) i
    rw [mulVec_single_one] at this
    exact this
  refine ⟨matrix_to_nested_list (of m)ᵀ, fun a => ?_, preserves_lattice _⟩
  obtain ⟨y, rfl⟩ := co.surjective a
  rw [integral_linear_map_evaluates_correctly, complex_embedding_polarization_and_intertwining_lift, complex_embedding_polarization_and_intertwining_lift, mulVec_mulVec, ← e, ← mulVec_mulVec]
  congr 1
  ext i
  simp [mulVec, dotProduct]

end theta_abelian_variety_heights.P.exponential_bound_lattice_map
