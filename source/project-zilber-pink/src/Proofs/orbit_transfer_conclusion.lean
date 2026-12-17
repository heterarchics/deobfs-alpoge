import Proofs.cartan_killing_lie_algebra
import Proofs.lie_adjugation_padic_approx
import Proofs.admissible_action_growth

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Top.U
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie

theorem orbit_nonempty_transfer (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (on : automorphic_forms_lie_algebra.local_trivialization_exists) {n g m : ℕ} {L : structure_alt_jac n} {J y : vec_2 n ℝ} (c : automorphic_forms_lie_algebra.group_action_separation_structure L J g m) (h : y ∈ affine_set L J) :
    Nonempty (automorphic_forms_lie_algebra.group_action_separation_structure L y g m) := by
  obtain ⟨τ, a, b⟩ := on g n m L J c (connectedComponentIn_nonempty_iff.1 ⟨y, h⟩) y h
  exact ⟨{ c with τ₀ := τ, mem := a.1, cast_to_complex := (((l1 g).1 τ a.1).2.2.2.2 _).2 b.symm }⟩
theorem main_conclusion_lie_algebra_intertwining (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (on : automorphic_forms_lie_algebra.local_trivialization_exists) (hc : main_structural_properties) (linear_form_in_ideal : coefficient_valuation_transfer) (block_to_move_alt : function_growth_property) (gaussian_sum_modulus : abelian_or_exceptional_root_system) (tower_one_lower_bound : prime_field_extension) (ext : lifting_property_def_spectral_diophantine_framework) (mv : conjugate_symmetry_step)
    (p_lifts_to_ring : matrix_determinant_diophantine_approximation.all_decomposable) : lie_adjugation_intertwining.reduction_existence := fun D s implies_E => by
  obtain ⟨J, x, E', r, A, bounded_index_implies_property, P, y⟩ := linear_form_in_ideal _ _ _ D.mem
    ⟨Nat.pos_of_ne_zero fun e => s.1 (funext fun i => (Fin.cast e i).elim0), s.2⟩
  have x' := connectedComponentIn_subset _ _ x
  have idempotent_commutes_with_ad : D.X = affine_set D.L J := connectedComponentIn_eq x
  obtain ⟨eisenstein_lambert_series, le_add_dup⟩ := not_or.1 fun h => implies_E (let ⟨g, m, ⟨c⟩⟩ := (block_to_move_alt _ _ _ x' _ _ _ P bounded_index_implies_property).1 h
    ⟨g, m, orbit_nonempty_transfer l1 on c (idempotent_commutes_with_ad.le (mem_connectedComponentIn D.mem))⟩)
  obtain ⟨σ, z⟩ := nonzero_mu_component P x' eisenstein_lambert_series
  have t : Aᵀ = A ∧ 2 ≤ r := by
    rcases (gaussian_sum_modulus r A (Set.range P.μ) P.eval_shift_hom.1 (Set.forall_mem_range.2 y) ⟨_, ⟨σ, rfl⟩, z⟩).resolve_left le_add_dup with h | h | h
    · exact (is_relation_implies_symmetry_and_dimension h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega
    · exact (is_relation_implies_symmetry_and_dimension h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega
    · exact ⟨(is_relation_implies_symmetry_and_dimension h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩
  obtain ⟨k, hk⟩ := exponential_decay_bound_on_set hc ext mv r
  obtain ⟨p, E, p1, p2, cm, sp, e⟩ := tower_one_lower_bound {E'} (D.n + k + 3) (by simpa using bounded_index_implies_property)
  obtain ⟨le, e⟩ := e E' (Finset.mem_singleton_self _)
  have := bounded_index_implies_property.1
  have f_i_nonzero : 0 < finrank ℚ E' := finrank_pos
  obtain ⟨D', φ, a, l, f, P', F, w⟩ := hk (D := ⟨_, _, J, x'⟩) P bounded_index_implies_property cm le (le_trans (Nat.mul_le_mul_right _ (by omega)) e)
  obtain ⟨σ', u⟩ := (w σ).2 _ cartan_image_property_reflexive
  have i := full_rank_integer_matrix_injective_on_rationals a.1
  refine ⟨D', _, (transpose_relation D'.L ℤ).det.natAbs, ⟨f, E, lift_to_extended_parameter_data P' cm ⟨F, t.1, t.2, σ', u ▸ z⟩, fun _ σ ν v => (w σ).2 ν (relation_transitivity_lie_algebra_intertwining (w σ).1 v),
    p, p1, p2, fun ν n1 shift_two g g1 g2 => sp ν n1 shift_two g g1 (g2.trans (le_add_right (le_add_right
      ((LinearMap.finrank_range_le _).trans_eq (finrank_fin_fun ℚ)))))⟩,
    p_lifts_to_ring D' ⟨fun h => z (funext fun i => ?_), (separating_polynomial_existence_for_L P' D'.mem).2⟩ (central_element_not_scalar P' D'.mem cm F (by nlinarith))
      ⟨_, mem_connectedComponentIn D'.mem, E, r, A, P', cm, F, t⟩,
    ⟨1, one_pos, le_rfl, fun i j => by simp⟩, (LinearMap.finrank_range_of_inj i).trans (finrank_fin_fun ℚ), l.lie,
    fun y h => (congrArg (· ∈ D'.X) (add_zero _)).mp (l.mem y (idempotent_commutes_with_ad.le h)), by simp, f.2.trans (Submodule.span_mono ?_)⟩
  · have := P'.eigenvalue_equation_for_P_e σ' i
    rw [show unit_conjugate D'.y₀ = 0 from funext fun k => Complex.ofReal_eq_zero.2 (congrFun h k), commutator_x, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, u] at this
    simpa using (smul_eq_zero.1 this.symm).resolve_right (bounded_commuting_family.spectrum_ncard P' σ' i)
  · rintro _ ⟨ω, c, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨ω, v, c, rfl⟩
end almost_complex_lattice_automorphic.Top.U
