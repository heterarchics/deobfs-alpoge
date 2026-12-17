import Proofs.weight_decomposition_pi_maps

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.matroid_isomorphism
open Matrix structure_good_function
open L (parabolic_automorphism_structure ad_linear_map_simultaneous_diagonalization_lie ad_antisymmetric_simultaneous_diagonalization_lie lie_algebra_galois_descent M_nonsingular ad_trace_bilinear_form matrix_bilinear_form_injective)
open lie_adjugation_intertwining (closure_transfer_across_spans complex_analytic_bound circuit_element scalar_congruence_on_submodule)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
section
variable {n m : ℕ} {U : nat_le_mul_class n}
def option_elim_nat (n : ℕ) : vec_2 n ℚ →ₗ[ℚ] vec_2 n ℂ := (Algebra.linearMap ℚ ℂ).compLeft _
theorem span_le_iff {P : Submodule ℂ (vec_2 n ℂ)} : cons_bit U ≤ P ↔ ∀ a ∈ U, option_elim_nat n a ∈ P := Submodule.span_le.trans Set.image_subset_iff
theorem matrix_commutes_with_rational_embedding (A : Matrix (Fin m) (Fin n) ℚ) (a : vec_2 n ℚ) : map_ofReal_formula A *ᵥ option_elim_nat n a = option_elim_nat m (A *ᵥ a) :=
  funext fun i => ((Rat.castHom ℂ).map_mulVec A a i).symm
theorem rational_matrix_preserves_complex_span {V : nat_le_mul_class m} {A : Matrix (Fin m) (Fin n) ℚ} (h : ∀ a ∈ U, A *ᵥ a ∈ V) : ∀ a ∈ cons_bit U, map_ofReal_formula A *ᵥ a ∈ cons_bit V :=
  (span_le_iff (P := (cons_bit V).comap (map_ofReal_formula A).mulVecLin)).2 fun a u => show map_ofReal_formula A *ᵥ option_elim_nat n a ∈ cons_bit V by
    rw [matrix_commutes_with_rational_embedding]
    exact span_le_iff.1 le_rfl _ (h a u)
theorem span_closed_under_sigma (σ : ℂ ≃+* ℂ) : ∀ x ∈ cons_bit U, σ ∘ x ∈ cons_bit U := fun _ h =>
  lie_algebra_galois_descent.2 fun φ => lie_algebra_galois_descent.1 h (φ.comp σ.toRingHom.toRatAlgHom.toLinearMap)
theorem central_matrix_ad_action {L : structure_alt_jac n} {ε : sq_matrix n ℂ} (h : ε ∈ exists_commute L ℂ) (a : vec_2 n ℂ) : ad L ℂ (ε *ᵥ a) = ε * ad L ℂ a := ext_iff_mulVec.2 fun b => by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, ← h b, ← mulVec_mulVec, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie a, mulVec_neg]
theorem eigenvector_transpose_commutation {L : structure_alt_jac n} {ε : sq_matrix n ℂ} (h : ε ∈ exists_commute L ℂ) : εᵀ * transpose_relation L ℂ = transpose_relation L ℂ * ε := matrix_bilinear_form_injective fun a b => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a εᵀ, vecMul_transpose, ad_trace_bilinear_form, ad_trace_bilinear_form, central_matrix_ad_action h, central_matrix_ad_action h, ← mul_assoc, h a]
end
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {e : sq_matrix D.n ℂ}
theorem rational_period_vector_in_eigenspace {ω : sq_matrix D.n ℚ} (h : ω ∈ W.commutant_of_lie_element D) : map_ofReal_formula ω ∈ exists_commute D.L ℂ := centralizer_element_in_central_subalgebra fun a => by
  have : (ω * _).map (Rat.castHom ℂ) = (_ * ω).map (Rat.castHom ℂ) := congrArg (·.map (Rat.castHom ℂ)) (h (evaluate_over_D ℚ a))
  rwa [Matrix.map_mul, Matrix.map_mul, ad_of_int_cast_via_int_adjugate, matrix_rank_map_invariant] at this
theorem span_le_of_mem {P : Submodule ℂ (vec_2 D.n ℂ)} : cons_bit (closure_transfer_across_spans D U) ≤ P ↔ ∀ ω ∈ W.commutant_of_lie_element D, ∀ a ∈ cons_bit U, map_ofReal_formula ω *ᵥ a ∈ P :=
  ⟨fun h ω u a m => h (rational_matrix_preserves_complex_span (V := closure_transfer_across_spans D U) (fun a m => Submodule.subset_span (by exact ⟨ω, u, a, m, rfl⟩)) a m), fun h => span_le_iff.2
    ((Submodule.span_le (p := (P.restrictScalars ℚ).comap (option_elim_nat D.n))).2 fun _ ⟨ω, u, a, m, q⟩ =>
      show option_elim_nat D.n _ ∈ P by
        rw [q, ← matrix_commutes_with_rational_embedding]
        exact h ω u _ (span_le_iff.1 le_rfl a m))⟩
theorem antisymmetric_map {k : GL (Fin D.n) ℂ} (a : k ∈ G D.L ℂ) (h : ∀ a ∈ cons_bit U, k.1 *ᵥ a ∈ cons_bit U) : ∀ a ∈ cons_bit (closure_transfer_across_spans D U), k.1 *ᵥ a ∈ cons_bit (closure_transfer_across_spans D U) :=
  (span_le_of_mem (P := (cons_bit (closure_transfer_across_spans D U)).comap k.1.mulVecLin)).2 fun ω u x m => show k.1 *ᵥ map_ofReal_formula ω *ᵥ x ∈ cons_bit (closure_transfer_across_spans D U) by
    rw [mulVec_mulVec, ← (group_G_membership.1 a).2 _ (rational_period_vector_in_eigenspace u), ← mulVec_mulVec]
    exact span_le_of_mem.1 le_rfl ω u _ (h x m)
theorem option_degree_weight (h : circuit_element D U e) : growth_condition_siegel_parabolic_covering D.L (cons_bit (closure_transfer_across_spans D U)) e := ⟨h.1, h.2.1, fun x => h.2.2.1.2.1 ⟨x, rfl⟩,
  (span_le_iff (P := (LinearMap.mulRight ℂ e ∘ₗ LinearMap.mulLeft ℂ e ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ).eqLocus (LinearMap.mulRight ℂ e ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ))).2
    fun a m => show e * ad D.L ℂ (option_elim_nat _ a) * e = ad D.L ℂ (option_elim_nat _ a) * e from ext_iff_mulVec.2 fun x => by
      obtain ⟨y, q⟩ := h.2.2.1.2.2 a m _ ⟨x, rfl⟩
      rw [show ad D.L ℂ (option_elim_nat _ a) = map_ofReal_formula (ad D.L ℚ a) from map_ad_map (Rat.castHom ℂ) a, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        ← show e *ᵥ y = map_ofReal_formula (ad D.L ℚ a) *ᵥ e *ᵥ x from q, mulVec_mulVec, h.1]⟩
end
theorem homomorphism_unit_property_rational_embedding_idempotent : index_bound_condition_weight_decomposition_proximity_3 := fun D D' => ⟨0, fun c _ => ⟨(2 * c + 1) ^ D.n * ((Module.finrank ℂ (sq_matrix D.n ℂ)).factorial *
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
