import Proofs.unimodular_form_orbit_bound
import Proofs.lie_subalgebra_weight_data
import Proofs.e6_e7_normalizer_rank_2

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.LT.R
open Matrix almost_complex_lattice_automorphic.Lie LieAlgebra Finset

theorem e6_e7_normalizer_rank_bound_root_system_killing_form : lie_adjoint_and_bilinear_forms.e6_e7_normalizer_rank_bound_lie_adjoint_and_bilinear_forms := fun 𝔤 _ _ _ _ H r b 𝔲 ty red _ ⟨μ, ⟨m, z, a, p⟩, m0⟩ n => by
  obtain ⟨κ, _, B, w, W⟩ := exists_weight_data b
  obtain ⟨R, rfl, va⟩ := lie_algebra_basis_extension b B W.span_covers_top W.tor W.inj (fun i => W.ex (basis_vector_is_reduced i)) (base_supp_preimage_exists b) fun _ => W.is_lift_unique
  have is : ∀ {n d : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {L g}, Is b.A M → Mᵀ = M → root_system_properties_root_system_killing_form M L g d →
      g = 24 ∧ d = 16 ∧ n + L.length = 78 ∨ g = 36 ∧ d = 27 ∧ n + L.length = 133 → ∃ g d, root_system_parameters R.ω g d := fun {_ _ M _ _} ⟨e, q⟩ s t c => by
    have q' : b.A = M.submatrix e e := (reindex e e).eq_symm_apply.2 q
    obtain ⟨N, fin_sum_inclusion⟩ := exists_positive_definite_form (base_supp_surjective b) (by rw [q']; exact congrArg (submatrix · e e) s)
    exact ⟨_, _, exponential_map_on_endomorphisms (ρ := local_solution_data_group_action_analytic_solution b.A) t e (by rw [← q']; exact ⟨fin_sum_inclusion.eval_shift_hom.two, fin_sum_inclusion.pos, ⟨fin_sum_inclusion.is_root_implies_self_pairing_two, fin_sum_inclusion.unit_dot_product_implies_local_solution_data⟩⟩)
      (by rw [← q']; exact fun P a c v => reduced_by_induction a c) W.scaling_factor_existence (fun _ => W.ex) W.inj
      (W.card.trans ((Fintype.card_congr e).trans (Fintype.card_fin _))) c⟩
  obtain ⟨g, d, E⟩ := ty.elim (is · (by decide) e6_root_system_verified.1 (.inl ⟨rfl, rfl, by rw [e6_root_system_verified.2]⟩))
    (is · (by decide) e7_root_system_verified.1 (.inr ⟨rfl, rfl, by rw [e7_root_system_verified.2]⟩))
  exact triangular_group_structure.tower_one_lower_bound red.1 (fun z a c => red.2.1 z a fun y k => by rw [← lie_skew, c y k, neg_zero]) E
    ⟨show R.int_weight_to_lie μ ∈ 𝔲 from Set.mem_of_eq_of_mem (va ⟨z, a.2⟩ μ fun i => smul_left_injective ℂ (b.sl2 i).e_ne_zero
      ((b.baseSupp_apply_smul_e i _).trans ((p i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm))) a.1,
      (rho_bounded_iff_weight_bounded W.scaling_factor_existence fun _ => W.ex).2 m, m0⟩ n

end almost_complex_lattice_automorphic.LT.R
