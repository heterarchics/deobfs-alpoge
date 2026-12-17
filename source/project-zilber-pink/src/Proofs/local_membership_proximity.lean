import Proofs.p_adic_approximation_3
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure
open Matrix Polynomial
open L (parabolic_automorphism_structure)
open E (vector_field_and_frame_conditions)
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] (v : Val K)
variable {L v} {g : GL (Fin n) K} {h : vec_2 n K} {r : ℝ}
end
variable {D D₁ : data_bundle_almost_complex_lattice_automorphic} {F : vector_field_and_frame_conditions} {ε : sq_matrix D.n ℂ} {q : ℕ} (b : transfer_data_structure_weight_decomposition_proximity D D₁ F ε q)
section
variable {K : Type} [Field K] {v : Val K}
end
variable {l : ℕ} [Fact l.Prime] {v : transcendental_witness l}
theorem sc_implies_some_property [fast_growing_bounds_algebraic.T.Sc] (diag_weight_shift : T.axiom_set_for_main_theorem) (hE : algebra_extension_step) : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.local_membership_condition_weight_decomposition_proximity_3 := by
  intro c c₁
  obtain ⟨N, hN⟩ := diag_weight_shift c₁
  refine ⟨N + 2, fun C C' hC => ⟨0, fun D D' i q s τ q₁ κ l m k hk p0 k₁ g₁ e₁ => ?_⟩⟩
  obtain ⟨-, -, eisenstein_e2, -, -, num, span_of_algebra_map_image⟩ := κ.on l m
  rw [eisenstein_e2]
  generalize κ.d l m = d at span_of_algebra_map_image
  have hε := s.determinant_nat_abs.1.fa.2.2.1
  obtain ⟨Φ, hΦ⟩ := (hE _ _ _ _ _ κ.b hε).1 ℚ_[l] (τ.v l).κ
  have t : partition_data κ.b (τ.v l) d.e₁ := ⟨span_of_algebra_map_image.on.1, fun σ n => (span_of_algebra_map_image.off σ n).1⟩
  have l1 : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.pos
  have height_zero_real := (τ.pl l m).2.2.2.1
  have ok : base_change_data κ.D₁.L (τ.v l).toVal c₁ (l.1 ^ q₁.factorization l) := ⟨d.ok.1.1, by
    rw [← map_special_matrix_preserved (τ.v l).κ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_natCast (τ.v l).κ, ← map_mul, (τ.v l).nm]
    exact d.ok.1.2⟩
  have e1 {y} (h : d.e *ᵥ y = y) : d.e₁ *ᵥ y = y := by rw [← h, mulVec_mulVec, d.cut.2.2.1]
  have H (k) (hk : k ∈ bounded_kernel_set D.L (p_adic_val l) (l.1 ^ (C * q₁.factorization l))⁻¹) (p0 : rho_commutes_with_smul (τ.v l) k ∈ poly_p τ l) (k₁) (e : k₁ = (Φ ⟨k, hk.1⟩).1.1) :
      (lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 k₁ ∧ lifting_condition_integrality_embedding_bounded (p_adic_val l) |((l.1 : ℝ) ^ (C * q₁.factorization l))⁻¹| (k₁ - 1)) ∧
      ∀ h ∈ [d.h, d.h'], cyclotomic_field_class κ.D₁.L (p_adic_val l) h ((l.1 : ℝ) ^ (τ.a l + C * q₁.factorization l))⁻¹ k₁ := by
    obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
    rw [← e] at a1 a2
    have i_two_ge_one : lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 k₁ := a1 ▸ ext_preserves_valuation_rank κ.b one_pos.le (membership_near_identity_iff.1 hk).2.1.1
    refine ⟨⟨i_two_ge_one, by rw [a1, ext_sub_one_identity]; exact ext_preserves_valuation_rank κ.b (abs_nonneg _) (membership_near_identity_iff.1 hk).2.1.2⟩, fun h mul_height_exp_bound_algebraic_dependence_transfer_3 => ?_⟩
    have z : bounded_representation_data κ.D₁.L c₁ h := by
      rcases List.mem_pair.1 mul_height_exp_bound_algebraic_dependence_transfer_3 with rfl | rfl
      exacts [d.ty.1.level_c_preservation.1, d.ty.2]
    refine approximation_main_theorem κ.b hε a2 i_two_ge_one (h₀ := τ.h) (fun σ => ?_) (membership_approximation_iff.1 p0.2).1.2 z (by positivity) (hN _ _ _ _ _ ok _ ((bounded_invariant_under_composition _).2 z)
      (kappa_norm_equiv.2 (d.extract_witness_from_existential_bounded_field_degree_framework.1 h (by rcases List.mem_pair.1 mul_height_exp_bound_algebraic_dependence_transfer_3 with rfl | rfl <;> simp)))) (lt_of_le_of_lt ?_ num)
    · rcases List.mem_pair.1 mul_height_exp_bound_algebraic_dependence_transfer_3 with rfl | rfl
      · exact (t.cases (e1 d.ty.1.mem.1) σ).imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, span_of_algebra_map_image.on.2.2.1 ▸ b⟩
      · by_cases n : is_pull_family (τ.v l) i.F σ
        · exact .inl (by rw [← t.on n, ← mulVec_mulVec, ← map_submodule_by_linear, d.cut.2.2.2.2, f_comp_zero, mulVec_zero])
        · exact (span_of_algebra_map_image.off σ n).2.2.imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, b⟩
    · generalize q₁.factorization l = β
      rw [abs_of_pos height_zero_real, show ((l.1 : ℝ) ^ β) ^ N * (l.1 ^ β * (τ.r l * l.1 ^ β)) * l.1 ^ (τ.a l + C * β) =
        τ.r l * l.1 ^ (τ.a l + (C + (N + 2)) * β) by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)) height_zero_real.le
  obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
  have eval_poly_mv_at : k₁ = (Φ ⟨k, hk.1⟩).1 := Units.ext (e₁.trans a1.symm)
  obtain ⟨u1, double_submodule_via_product⟩ := H k hk p0 k₁.1 (by rw [eval_poly_mv_at])
  obtain ⟨w_of_EE_identity, w_of_WEx_identity⟩ := H k⁻¹ (inv_mem hk) (map_inv (rho_commutes_with_smul (τ.v l)) k ▸ inv_mem p0) k₁⁻¹.1
    (by rw [eval_poly_mv_at]; exact congrArg (·.1.1) (map_inv Φ ⟨k, hk.1⟩).symm)
  rw [← eval_poly_mv_at] at a2
  obtain ⟨⟨⟨section_map_morphism_pullback, perm_cond_apply⟩, pt⟩, -⟩ := p0
  replace perm_cond_apply := fun σ : fixed_weight_structure => mem_center_iff_commutes.1 perm_cond_apply _ ⟨σ, rfl⟩
  replace pt := fun a m => stabilizer_membership.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 pt a) m)
  have a3 : κ.b.J' * k₁.1.map (τ.v l).κ = (rho_commutes_with_smul (τ.v l) k).1 * κ.b.J' := a2 (.refl ℂ)
  have c1 := (group_G_membership.1 g₁).2 _ d.cut.1
  refine ⟨⟨⟨⟨membership_near_identity_iff.2 ⟨g₁, u1, w_of_EE_identity⟩, mem_center_iff_commutes.2 ?_⟩, stabilizer_membership.2 ?_⟩, membership_approximation_iff.2 ⟨⟨u1.1, double_submodule_via_product _ (by simp)⟩, w_of_EE_identity.1, w_of_WEx_identity _ (by simp)⟩⟩,
    membership_approximation_iff.2 ⟨⟨u1.1, double_submodule_via_product _ (by simp)⟩, w_of_EE_identity.1, w_of_WEx_identity _ (by simp)⟩⟩
  · rintro _ (rfl | rfl)
    · have := t.is_rational_idempotent_cancel_matrix (A := d.e * k₁.1) (B := k₁.1 * d.e) (by
        rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← Matrix.mul_assoc, ← Matrix.mul_assoc, span_of_algebra_map_image.on.2.1, a3, Matrix.mul_assoc, Matrix.mul_assoc, span_of_algebra_map_image.on.2.1, a3,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        exact congrArg (· * κ.b.J') (perm_cond_apply (.refl ℂ)))
      rwa [← mul_assoc, ← mul_assoc, c1, mul_assoc k₁.1, d.cut.2.2.1] at this
    · refine matrix_eq_of_map_eq (τ.v l).κ (matrix_equality_from_jprime κ.b fun σ => ?_)
      have := centralizer_singleton_membership.1 ((s.determinant_nat_abs.1.ww.2.2.2.2.2.2.2 _ (G_map_ring_hom (σ.symm : ℂ →+* ℂ) section_map_morphism_pullback)).1 (centralizer_singleton_membership.2 (matrix_eq_of_map_eq σ (by
        rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, factorial_power_bound_inductive_growth_and_conjugacy_bounds]; exact (double_map_cancel σ (rho_commutes_with_smul (τ.v l) k).1).symm ▸ perm_cond_apply σ))) fun a m => stabilizer_membership.2 (comp_injective_on_functions σ (by
        rw [map_submodule_by_linear]; exact (double_map_cancel σ (rho_commutes_with_smul (τ.v l) k).1).symm ▸ pt _ (map_le_map_mulVecLin σ m))))
      replace this : s.w.1.map σ * k.1.map (τ.v l).κ = k.1.map (τ.v l).κ * s.w.1.map σ := by
        rw [← double_map_cancel σ (k.1.map _), ← factorial_power_bound_inductive_growth_and_conjugacy_bounds, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds]; exact congrArg (Matrix.map · σ) this
      rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds, factorial_power_bound_inductive_growth_and_conjugacy_bounds, decomposition_kappa_map, ← Matrix.mul_assoc, ← Matrix.mul_assoc, up κ.b κ.downward_map.2.1, a2, Matrix.mul_assoc, Matrix.mul_assoc,
        up κ.b κ.downward_map.2.1, a2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this]
  · have e2 : d.e₁ *ᵥ (d.x - d.e *ᵥ d.x) = d.x - d.e *ᵥ d.x := by rw [mulVec_sub, mulVec_mulVec, d.cut.2.2.1, d.cut.2.2.2.1]
    have g_inverse_lipschitz : κ.b.J' *ᵥ ((τ.v l).κ ∘ (d.x - d.e *ᵥ d.x)) = τ.x - i.e *ᵥ τ.x := by
      rw [f_comp_sub, map_submodule_by_linear, mulVec_sub, mulVec_mulVec, span_of_algebra_map_image.on.2.1, ← mulVec_mulVec, span_of_algebra_map_image.on.2.2.2]
    have := t.rational_idempotent_cancel_vector (x := k₁.1 *ᵥ (d.x - d.e *ᵥ d.x)) (y := d.x - d.e *ᵥ d.x) (by
      rw [map_submodule_by_linear, mulVec_mulVec, a3, ← mulVec_mulVec, g_inverse_lipschitz]
      rcases τ.top_level_sigma_equals_base.mem.2.2.2.2 with h | h
      · exact pt _ (h ▸ s.determinant_nat_abs.1.mu.2.2.2.2.1)
      · rw [h, sub_self, mulVec_zero])
    rwa [mulVec_mulVec, c1, ← mulVec_mulVec, e2] at this
end almost_complex_lattice_automorphic.weight_decomposition_proximity.pure_shimura_bounds_composite_structure
