import Proofs.subspace_codimension_orbit
import Proofs.iterated_approximation_bounds
import Proofs.equivariant_point_transfer
import Proofs.theta_function_bounds

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace fast_growing_bounds_algebraic.U
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers almost_complex_lattice_automorphic.auxiliary_structure_parametric_polynomial_construction_3 MvPolynomial Set fast_growing_bounds_algebraic.K
open approximation_growth_bounds (definable_set_via_polynomials)

theorem iterated_function_twenty_bounded_by_A {R : ℕ} (b : growth_param_conditions R) : (sc_from_ack 0 b).tower_10_pow_100 20 ≤ A 1 R := by
  have k : ∀ j, (sc_from_ack 0 b).tower_10_pow_100 j ≤ ack 5 (R + j) := fun j => j.rec (lt_ack_right _ _).le fun j i =>
    ((sc_from_ack 0 b).bounded_succ_instance j).trans_le ((ack_mono_right 4 i).trans_eq (ack_succ_succ 4 _).symm)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 19 ≤ R from le_trans (by decide) b)
  refine (k 20).trans ((ack_mono_right 5 ?_).trans_eq (ack_succ_succ 5 (r + 18)).symm)
  exact le_trans (by simp only [ack_two]; omega) (ack_mono_left (r + 18) (show 2 ≤ 6 by omega))
theorem inductive_bound_from_triple_hypothesis (v : p_adic_data_structure) (ch : domain_topology_conditions) (fx : approximation_growth_bounds.symplectic_structure) : inductive_bound_prop := fun D C b c _ _ _ _ g N _ _ _ _ few_optimal_unfold V w => by
  have B := (C.base 3 three_pos dvd_rfl).1
  have h := compatible_structure_from_base v B
  obtain ⟨d, d0, d1, d2, d3⟩ := main_structure_graded_algebra_evaluation_complex.exists_with_subfield_closure (Γ := D.tag_of 3) v.lv v.fr v.ho h.g1
  obtain ⟨k, matrix_right_inverse, -, kappa_injective, matrix_left_inverse, -, triple_y_one_one_y_inv⟩ := N.bs
  refine ⟨?_, fun δ ⟨T, t, e⟩ => ?_⟩
  · obtain ⟨T, t, e⟩ := w
    obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h.n.wf (range fun δ : ℕ => {J ∈ D.X | ∀ f ∈ {f ∈ T | ∃ k ≤ δ, modular_form_structure D.L D.y₀ (D.tag_of 3) k f},
      ∀ B, matrix_factorization_of_submodule D.L D.y₀ J B → f B = 0}) (range_nonempty _)
      (forall_mem_range.2 fun δ => h.e ▸ ⟨_, fun f a => t f a.1, rfl⟩)
    exact ⟨δ, _, fun _ => And.right, e.trans (Subset.antisymm (fun J j => ⟨j.1, fun f a => j.2 f a.1⟩) fun J j =>
      ⟨j.1, fun f a => (t f a).elim fun k b => (m ⟨δ + k, rfl⟩ (fun J j => ⟨j.1, fun f a => j.2 f
        ⟨a.1, a.2.imp fun _ z => ⟨z.1.trans le_self_add, z.2⟩⟩⟩) j).2 f ⟨a, k, le_add_self, b⟩⟩)⟩
  obtain ⟨w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := few_optimal_unfold δ V ⟨{P | approximation_growth_bounds.complex_structure_matrix univ δ P ∧ ∀ y ∈ V, eval (C.θ 3 y) P = 0}, fun _ => And.left, Subset.antisymm
    (fun y u => ⟨(e.le u).1, fun P p => p.2 y u⟩) fun y u => e.ge ⟨u.1, fun f i G j => by
      obtain ⟨n, l, o⟩ := t f i
      obtain ⟨φ, ⟨a1, a2, a3⟩, a⟩ := d2 f n o
      obtain ⟨P, p1, p2⟩ := triple_y_one_one_y_inv n (φ ^ k) ⟨pow_mem (membership_in_function_space v.nu a1 a3) k, power_preserves_weight_condition a2 k⟩
      refine (mul_eq_zero.1 ((a y G j).trans (pow_eq_zero_iff kappa_injective.ne' |>.1 ((p2 y u.1).trans (u.2 P ⟨⟨⟨n, l, p1⟩, fun _ => trivial⟩,
        fun x s => ?_⟩))))).resolve_right (pow_ne_zero _ (d0 y G j))
      obtain ⟨H, r⟩ := d1 x (e.le s).1
      exact (p2 x (e.le s).1).symm.trans (pow_eq_zero_iff kappa_injective.ne' |>.2 ((a x H r).symm.trans
        (mul_eq_zero_of_left ((e.le s).2 f i H r) _)))⟩⟩
  have g' : growth_param_conditions (c δ + b) := g.trans le_add_self
  have : sc_reaches_class (sc_from_ack 0 g') k 0 := ⟨matrix_right_inverse.trans le_add_self⟩
  have : sc_reaches_class (sc_from_ack 0 g') (C.r 3) 0 := ⟨N.r.trans le_add_self⟩
  have : sc_reaches_class (sc_from_ack 0 g') (c δ) 0 := ⟨le_self_add⟩
  have z : k * (1 + (sc_from_ack 0 g').tower_10_pow_100 2 ^ good_triples_height.A.ceil_t_pow (Fintype.card (Fin (C.r 3)))) ≤ A 1 (c δ + b) := by
    rw [good_triples_height.A.ceil_t_pow]
    exact (count_in_set (sc_from_ack 0 g') _ 20).trans (iterated_function_twenty_bounded_by_A g')
  unfold supported_on_finset is_maximal_irreducible_in codimension_irreducible_component_dimension_3 dim irreducible_chain_indices is_irreducible_component_irreducible_component_dimension_3
  rw [show ring_like_structure_on_relation D.L D.y₀ (tag_of D.L D.y₀ 3) = _ from h.e]
  refine ⟨w_of_EE_identity, (Nat.cast_le.1 w_of_WEx_identity).trans ((count_in_set (sc_from_ack 0 g') _ 20).trans (iterated_function_twenty_bounded_by_A g')), fun W o => ⟨W, ?_, ⟨o.1, subset_rfl⟩, fun _ u _ => u.2⟩⟩
  obtain ⟨𝒢, q_bracket_bound, pm_identity⟩ := good_triples_height.A.from_degree_bound fx B.model o.1 (ω := (sc_from_ack 0 g').tower_10_pow_100 2) (count_in_set _ _ _) fun i => let ⟨_, P, a, p⟩ := W_cubed_zero W o i
    ⟨P, p.1, minimal_idempotent_structure.degree_bound_monotone_field_reduction_and_iterate_bounds p.2.1 ((Nat.cast_le.1 a).trans (count_in_set _ _ _)), p.2.2⟩
  refine ⟨{f | (∃ n ≤ A 1 (c δ + b), modular_form_structure D.L D.y₀ (D.tag_of 3) n f) ∧ ∀ y ∈ W, ∀ G, matrix_factorization_of_submodule D.L D.y₀ y G → f G = 0},
    fun _ => And.left, Subset.antisymm (fun y u => ⟨(pm_identity.le u).1, fun f p => p.2 y u⟩) fun y u => pm_identity.ge ⟨u.1, fun P p => ?_⟩⟩
  obtain ⟨⟨n, l, m⟩, -⟩ := q_bracket_bound P p
  obtain ⟨S, s1, s2⟩ := B.model.Z_F_family y u.1
  have x : ∀ y, eval (C.θ 3 y) ((∏ i ∈ S, X i) * P) = (∏ i ∈ S, C.θ 3 y i) * eval (C.θ 3 y) P := fun y => by simp
  have a : hensel_structure D (D.tag_of 3) (k * (1 + n)) fun y => eval (C.θ 3 y) ((∏ i ∈ S, X i) * P) := fun γ i y j => by
    have := (IsHomogeneous.prod S X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i).mul m
    rw [← Finset.card_eq_sum_ones, N.one S s1] at this
    rw [pow_mul, ← homogeneous_eval_scalar_mul this]
    exact congrArg (eval · _) (funext fun l => (matrix_left_inverse l).2 γ i y j)
  obtain ⟨f, f1, f2⟩ := d3 _ _ (mvpoly_eval_mem_bounded_diff_on B.jet_implies _).1 a (main_structure_graded_algebra_evaluation_complex.construct_lattice_data v.lv ch v.nu three_pos B s1 (mvpoly_eval_mem_bounded_diff_on B.jet_implies P).2 a x)
  obtain ⟨G, j⟩ := d1 y u.1
  have := u.2 f ⟨⟨_, (Nat.mul_le_mul_left k (Nat.add_le_add_left l 1)).trans z, f1⟩, fun t i H r => by
    rw [f2 t H r, x, (pm_identity.le i).2 P p, mul_zero, zero_div]⟩ G j
  rw [f2 y G j, x, div_eq_zero_iff, mul_eq_zero] at this
  exact (this.resolve_right (pow_ne_zero _ (d0 y G j))).resolve_left s2

end fast_growing_bounds_algebraic.U
