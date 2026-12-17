import Proofs.rational_complex_embedding
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.matroid_isomorphism
open Matrix structure_good_function
open L (parabolic_automorphism_structure ad_linear_map_simultaneous_diagonalization_lie ad_antisymmetric_simultaneous_diagonalization_lie lie_algebra_galois_descent M_nonsingular ad_trace_bilinear_form matrix_bilinear_form_injective)
open lie_adjugation_intertwining (closure_transfer_across_spans complex_analytic_bound circuit_element scalar_congruence_on_submodule)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
section
variable {n m : ℕ} {U : nat_le_mul_class n}
end
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {e : sq_matrix D.n ℂ}
end
theorem index_bound_condition_under_typeclass_constraints [fast_growing_bounds_algebraic.T.Sc] [fast_growing_bounds_algebraic.T.has_bound_predicate data_bundle_almost_complex_lattice_automorphic] [h_structure] : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.index_bound_condition_weight_decomposition_proximity_3 := fun D D' => ⟨0, fun c _ => ⟨(2 * c + 1) ^ D.n * ((Module.finrank ℂ (sq_matrix D.n ℂ)).factorial *
    (Module.finrank ℂ (sq_matrix D'.n ℂ)).factorial), fun i q s τ l hl Γ _ ρ ρ' ϱ p_adic_main_theorem h => by
  obtain ⟨-, -, -, height_zero_real, -, -, N, -, approx_of_leq_R⟩ := τ.pl l hl
  intro Γ₁
  have galois_fixes_generators : ∀ g, (∀ a ∈ cons_bit (complex_analytic_bound D i.U i.t), (rho_commutes_with_smul (τ.v l) (ϱ g)).1 *ᵥ a = a) →
      rho_commutes_with_smul (τ.v l) (ϱ g) ∈ ⨅ a ∈ cons_bit (complex_analytic_bound D i.U i.t), of_lb_and a := fun g f =>
    Subgroup.mem_iInf.2 fun a => Subgroup.mem_iInf.2 fun m => stabilizer_membership.2 (f a m)
  have tor : ∀ (𝔱 : nat_le_mul_class D.n) (R : weight_space_structure D.L (cons_bit 𝔱)) w, R.bounded_by_s_class i.e → complex_analytic_bound D i.U i.t ≤ 𝔱 → w ∈ cons_bit 𝔱 → (∀ j,
      witt_congruence_pair (τ.v l).toVal (τ.r l) (lo D.L w j) (lo D.L τ.h j) ∧ witt_congruence_pair (τ.v l).toVal (τ.r l) (lo D.L τ.h j) (lo D.L w j)) →
      (∀ g, scalar_congruence_on_submodule 𝔱 (ρ g)) → Γ₁.index = 1 := fun 𝔱 R w sl le m N f => Subgroup.index_eq_one.2 (eq_top_iff.2 fun g _ => by
    have a := proj_second_component h (τ.v l) g
    have t := span_implies h (τ.v l) g (f g)
    refine ⟨⟨⟨a.1, mem_center_iff_commutes.2 ?_⟩, galois_fixes_generators g fun a m => t a (span_le_iff.2 (fun a m => span_le_iff.1 le_rfl a (le m)) m)⟩,
      iterate_f_bound height_zero_real.le N a (stabilizer_membership.2 (t w m))⟩
    rintro _ ⟨σ, rfl⟩
    refine special_perm_commutes_with_product R (fun x u => ?_) (group_G_membership.1 a.1).1 t
    rw [← sigma_symm_inverse σ x, ad_commutes_with_ring_hom_map, approx_mul_approximation_data_main, approx_mul_approximation_data_main, sl.1 _ (span_closed_under_sigma _ _ u)])
  have one : Γ₁.index = 1 → Γ₁.index ≠ 0 ∧ Γ₁.index ≤ (2 * c + 1) ^ D.n * ((Module.finrank ℂ (sq_matrix D.n ℂ)).factorial *
      (Module.finrank ℂ (sq_matrix D'.n ℂ)).factorial) := fun e => by
    rw [e]
    exact ⟨one_ne_zero, Nat.succ_le_of_lt (by positivity)⟩
  obtain ⟨determinant_nat_abs, le', embed_to_r_vector, sl, sl', -⟩ := s.determinant_nat_abs
  obtain f | f | ⟨rep, f⟩ := p_adic_main_theorem.2
  · exact one (tor _ s.R τ.h sl determinant_nat_abs.mu.2.2.2.2.2 τ.top_level_sigma_equals_base.mem.1 (fun _ => ⟨Z_satisfies_relation height_zero_real.le _, Z_satisfies_relation height_zero_real.le _⟩) f)
  · exact one (tor _ s.R' τ.hw sl' le' τ.top_level_sigma_equals_base.w.1 N f)
  obtain ⟨bound_3, h'⟩ := ex l rep
  have iterated_power_tower_bounded_height_finiteness := s.hy.2.2.1
  have d : (transpose_relation D.L ℂ).det ≠ 0 := M_nonsingular D.mem
  have action_preserves_C := fun g => eval_shift_hom h (τ.v l) g (f g).1
  have span_of_algebra_map_image := fun g => span_of_algebra_map_image h (τ.v l) g h' (f g).2.2
  have ca' : ∀ g, ∀ a ∈ cons_bit i.U', (rho_commutes_with_smul (τ.v l) (bound_3 g)).1 *ᵥ a ∈ cons_bit i.U' := fun g =>
    (span_le_iff (P := (cons_bit i.U').comap (rho_commutes_with_smul (τ.v l) (bound_3 g)).1.mulVecLin)).2 fun a m => by
      obtain ⟨b, u, rfl⟩ := iterated_power_tower_bounded_height_finiteness.iso.1.ge m
      have u' := span_le_iff.1 le_rfl b u
      rw [Submodule.mem_comap, mulVecLin_apply, mulVecLin_apply, ← matrix_commutes_with_rational_embedding, span_of_algebra_map_image g _ u']
      exact rational_matrix_preserves_complex_span (fun a m => iterated_power_tower_bounded_height_finiteness.iso.1.le ⟨a, m, rfl⟩) _ (action_preserves_C g _ u')
  obtain ⟨A, mem_A_zero_iff, A1, A2⟩ := lift_matrix_invariance d ((Units.coeHom _).comp ((rho_commutes_with_smul (τ.v l)).comp ϱ)) (fun g => (group_G_membership.1 (proj_second_component h _ g).1).1)
    fun g => antisymmetric_map (proj_second_component h _ g).1 (action_preserves_C g)
  obtain ⟨B, e_base_sequence, germ_valuation_axioms, etale_lifting⟩ := lift_matrix_invariance (M_nonsingular D'.mem) ((Units.coeHom _).comp ((rho_commutes_with_smul (τ.v l)).comp bound_3)) (fun g => (group_G_membership.1 (proj_second_component h' _ g).1).1)
    fun g => antisymmetric_map (proj_second_component h' _ g).1 (ca' g)
  have spectral_sum_mul_e := and_implies_rational_embedding_idempotent embed_to_r_vector.1 (option_degree_weight iterated_power_tower_bounded_height_finiteness.fac.1)
  have ce : ∀ g ∈ A, i.e * (rho_commutes_with_smul (τ.v l) (ϱ g)).1 = (rho_commutes_with_smul (τ.v l) (ϱ g)).1 * i.e := fun g m => A2 g m _ spectral_sum_mul_e
  have h_embedding_prop_3 : ∀ g ∈ B, i.e' * (rho_commutes_with_smul (τ.v l) (bound_3 g)).1 = (rho_commutes_with_smul (τ.v l) (bound_3 g)).1 * i.e' := fun g m =>
    etale_lifting g m _ (and_implies_rational_embedding_idempotent embed_to_r_vector.2.1 (option_degree_weight iterated_power_tower_bounded_height_finiteness.fac.2))
  have exp_decay_factor : i.ψ * s.ε = i.ψ := by
    rw [← iterated_power_tower_bounded_height_finiteness.psi.1, Matrix.mul_assoc, swap d embed_to_r_vector.1.2.1 (eigenvector_transpose_commutation determinant_nat_abs.fa.2.2.1) determinant_nat_abs.fa.2.1]
  have eq : ∀ g ∈ A ⊓ B, ∀ y, i.ψ *ᵥ (rho_commutes_with_smul (τ.v l) (ϱ g)).1 *ᵥ y = (rho_commutes_with_smul (τ.v l) (bound_3 g)).1 *ᵥ i.ψ *ᵥ y := fun g m y => by
    have := (span_le_of_mem (P := (i.ψ.mulVecLin ∘ₗ (rho_commutes_with_smul (τ.v l) (ϱ g)).1.mulVecLin).eqLocus
      ((rho_commutes_with_smul (τ.v l) (bound_3 g)).1.mulVecLin ∘ₗ i.ψ.mulVecLin))).2 (fun ω u a v => ?_) (spectral_sum_mul_e.1.2.2.1 y)
    · replace this : i.ψ *ᵥ (rho_commutes_with_smul (τ.v l) (ϱ g)).1 *ᵥ i.e *ᵥ y = (rho_commutes_with_smul (τ.v l) (bound_3 g)).1 *ᵥ i.ψ *ᵥ i.e *ᵥ y := this
      rwa [mulVec_mulVec y, ← ce g m.1, ← mulVec_mulVec, mulVec_mulVec _ i.ψ i.e, mulVec_mulVec _ i.ψ i.e, iterated_power_tower_bounded_height_finiteness.psi.1] at this
    · obtain ⟨z, hz⟩ := determinant_nat_abs.fa.2.2.2 _ (rational_period_vector_in_eigenspace u)
      have k : ∀ b, i.ψ *ᵥ map_ofReal_formula ω *ᵥ b = z • i.ψ *ᵥ b := fun b => by
        rw [mulVec_mulVec, ← exp_decay_factor, Matrix.mul_assoc, hz, Matrix.mul_smul, smul_mulVec]
      show i.ψ *ᵥ (rho_commutes_with_smul (τ.v l) (ϱ g)).1 *ᵥ map_ofReal_formula ω *ᵥ a = (rho_commutes_with_smul (τ.v l) (bound_3 g)).1 *ᵥ i.ψ *ᵥ map_ofReal_formula ω *ᵥ a
      rw [mulVec_mulVec a, ← (group_G_membership.1 (proj_second_component h _ g).1).2 _ (rational_period_vector_in_eigenspace u), ← mulVec_mulVec, k, k, mulVec_smul, iterated_power_tower_bounded_height_finiteness.psi.2 _ (action_preserves_C g a v),
        iterated_power_tower_bounded_height_finiteness.psi.2 a v, ← span_of_algebra_map_image g a v, mulVec_mulVec _ i.e', h_embedding_prop_3 g m.2, ← mulVec_mulVec]
  obtain ⟨combined_index_type_admissible_pair_data_bundle, full_sum_bounds_and_degree_inequality⟩ := approx_of_leq_R ((A ⊓ B).map ((rho_commutes_with_smul (τ.v l)).comp ϱ)) ⟨by
    rintro _ ⟨g, m, rfl⟩
    exact ⟨proj_second_component h _ g, mem_center_iff_commutes.2 fun z u => u ▸ ce g m.1⟩, by
    rintro _ ⟨g, m, rfl⟩ y r b j
    have := (int h' (τ.v l) g).fin_enum_to_poly_ring b one_pos.le (((τ.v l).ν.nonneg _).trans (b j)) j
    rwa [one_mul, ← eq g m] at this⟩
  rw [← Subgroup.relIndex_comap, ← Subgroup.inf_relIndex_right] at combined_index_type_admissible_pair_data_bundle full_sum_bounds_and_degree_inequality
  have dvd_map := Subgroup.index_dvd_of_le (K := Γ₁) (H := (peirce_condition D.L (τ.v l).toVal τ.h (τ.r l)).comap ((rho_commutes_with_smul (τ.v l)).comp ϱ) ⊓ (A ⊓ B))
    fun g m => ⟨⟨⟨(proj_second_component h _ g).1, mem_center_iff_commutes.2 (by
      rintro _ ⟨σ, rfl⟩
      exact A2 g m.2.1 _ (spectral_sum_mul_e.map σ span_closed_under_sigma))⟩, galois_fixes_generators g (span_implies h _ g (f g).2.1)⟩, m.1⟩
  rw [← Subgroup.relIndex_mul_index inf_le_right] at dvd_map
  have ne := mul_ne_zero combined_index_type_admissible_pair_data_bundle (Subgroup.index_inf_ne_zero mem_A_zero_iff e_base_sequence)
  exact ⟨ne_zero_of_dvd_ne_zero ne dvd_map, (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) dvd_map).trans
    (Nat.mul_le_mul full_sum_bounds_and_degree_inequality (Subgroup.index_inf_le.trans (Nat.mul_le_mul A1 germ_valuation_axioms)))⟩⟩⟩
end almost_complex_lattice_automorphic.weight_decomposition_proximity.matroid_isomorphism
