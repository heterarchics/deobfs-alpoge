import Proofs.integral_matrix_properties
import Proofs.matrix_flatten_integrality

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties.polynomial_bound_lie_element
open Matrix almost_complex_lattice_automorphic.L lie_adjoint_and_bilinear_forms
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct cast_to_complex neg_j_times_tau symm_implies)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g : ℕ} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} {τ : triplet_structure g} {i : matrix_over g ℚ}
  {l : ℕ} [Fact l.Prime] {m M : ℕ}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Subring ℚ}
theorem matrix_map_involution (x : Matrix ι ι ℚ) : semiconj_map ℚ x = x := by ext; simp
theorem central_invertible_element_in_matrix_algebra {B : Subalgebra ℚ (Matrix ι ι ℚ)} {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι ℚ} (d : dual_basis_pair_for_submodule B.toSubmodule b b')
    (m : ∀ j, b j ∈ Γ.matrix ∧ b' j ∈ Γ.matrix)
    (u : ∀ a : ℕ, a ≤ Fintype.card ι ^ 2 * (Fintype.card ι).factorial → (a : ℚ)⁻¹ ∈ Γ) :
    ∃ z ∈ Γ.matrix, z ∈ B ∧ (∀ a ∈ B, a * z = z * a) ∧ z * ∑ j, b j * b' j = 1 := by
  obtain ⟨z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := d.gamma_in_level3_implies
  have c : ∀ w, (∑ j, b j * b' j) * w = 0 → w = 0 := fun w e => by rw [← one_mul w, ← power_p_minus_one_in_closure, mul_assoc, e, mul_zero]
  obtain ⟨w, w_of_EE_identity, -, W_cubed_zero⟩ := inverse_p_less_than_one (x := ∑ j, b j * b' j) (c := 1 * (Fintype.card ι).factorial) (fun t v n e => by
    rcases (d.quarter_min (K := ℂ)).integer_cast_bound_at_level t with ⟨s, -, f⟩ | ⟨a, c, a1, c1, f⟩
    · refine (n ?_).elim
      simp only [← map_mul, ← map_sum] at f
      rw [← one_mulVec v, ← f, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← e]
      exact (congrArg _ (sub_self _)).trans (mulVec_zero _)
    · exact scale_bounded_rational_multiple ⟨a, a1.2, by rw [f]; simp⟩ c1.1 c1.2) (by positivity) (fun w => c _) Γ
    (sum_mem fun j _ => mul_mem (m j).1 (m j).2) u
  obtain rfl : w = z := by
    rw [← mul_one w, ← mul_eq_one_comm.1 power_p_minus_one_in_closure, ← mul_assoc, ← sub_eq_zero.1 (c _ W_cubed_zero), one_mul]
  exact ⟨w, w_of_EE_identity, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩

end
theorem integral_element_maps_to_integral_closure (h : hypothesis_structure_nonzero_weights y U ρ τ i m M) (n : ¬l ∣ m) {x : vec_2 D.n ℚ_[l]} (a : x ∈ ultrametric_bounded_ultrametric_germ_davenport U ℚ_[l]) (b : ∀ j, x j ∈ PadicInt.subring l) :
    block_embed ρ _ x ∈ p_adic_integer_matrix_subring l := by
  have := mem_V_of_valuation_lt_one (Subring.mem_comap.1 (inverse_of_coprime_nat_in_p_adic_ring n)) (h.int l _ (.inr ⟨x, ⟨a, b⟩, rfl⟩))
  rwa [map_inv₀, map_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 h.pos.ne')] at this
theorem tor_extended_result (c : compatible_data y U ρ i) {b} (m : b ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i) : semiconj_map ℚ_[l] (c.γ.1 * b * c.γ⁻¹.1) = (c.V l).1 * semiconj_map _ b * (c.V l)⁻¹.1 := by
  rw [c.vb l b m, Units.mul_inv_cancel_right]
theorem commutation_with_action (c : compatible_data y U ρ i) {x} (m : x ∈ U) : ∃ z ∈ ultrametric_bounded_ultrametric_germ_davenport U ℚ_[l], ((∀ j, x j ∈ representable_by_polynomial l) → ∀ j, z j ∈ PadicInt.subring l) ∧
    semiconj_map ℚ_[l] (c.ρ' x) = (c.V l).1 * block_embed ρ _ z * (c.V l)⁻¹.1 := by
  have a := (c.commutation_with_action l _ (Submodule.subset_span ⟨x, m, rfl⟩)).1.2
  refine ⟨_, a, fun h => matvec_mem_S (c.int l).2.2 h, ?_⟩
  rw [(c.commutation_with_action l _ a).2, mulVec_mulVec, Units.mul_inv, one_mulVec, Units.mul_inv_cancel_right]
  exact (representation_to_matrix_rational _ _ x).symm
theorem mapped_G_satisfies_condition (c : compatible_data y U ρ i) {b} (m : b ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i) {x} (p : x ∈ U) :
    c.γ.1 * b * c.γ⁻¹.1 * c.ρ' x = c.ρ' x * (c.γ.1 * b * c.γ⁻¹.1) := embedding_rat_injective (K := ℚ_[2]) (by
  obtain ⟨z, a, -, e⟩ := commutation_with_action (l := 2) c p
  have : semiconj_map ℚ_[2] b * block_embed ρ _ z = block_embed ρ _ z * semiconj_map ℚ_[2] b := LinearMap.eqOn_span
    (f := LinearMap.mulLeft _ (semiconj_map ℚ_[2] b) ∘ₗ block_embed ρ _) (g := LinearMap.mulRight _ (semiconj_map ℚ_[2] b) ∘ₗ block_embed ρ _)
    (Set.forall_mem_image.2 fun x p => show semiconj_map ℚ_[2] b * block_embed ρ _ _ = block_embed ρ _ _ * semiconj_map ℚ_[2] b by
      rw [representation_to_matrix_rational]
      exact (map_mul (semiconj_map ℚ_[2]) _ _).symm.trans ((congrArg _ (m _ (.inr ⟨x, p, rfl⟩)).symm).trans (map_mul _ _ _))) a
  rw [map_mul, map_mul _ (c.ρ' x), tor_extended_result c m, e]
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc (semiconj_map _ b), this, mul_assoc])
theorem ad_scaling_real_extended (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (height_zero_real : real_representation_relations) (h : Real D U ρ y τ) {Γ : Subring ℚ} (m : ∀ x ∈ U, (∀ j, x j ∈ Γ) → ρ x ∈ Γ.matrix) :
    lie_algebra_data y U Γ ρ :=
  ⟨fun x e => (h.2.2.2.1 x e).2, ⟨_, ((l1 g).1 τ h.2.1).2.2.1, fun x e => (height_zero_real D g U ρ y τ h x e).1⟩, m⟩

theorem real_cast_bound_at_level (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (height_zero_real : real_representation_relations) (h : hypothesis_structure_nonzero_weights y U ρ τ i m M) (n : ¬l ∣ m) (c : compatible_data y U ρ i) : lie_algebra_data y U (representable_by_polynomial l) c.ρ' :=
  ad_scaling_real_extended l1 height_zero_real c.re fun x e o => by
    obtain ⟨z, a, b, f⟩ := commutation_with_action (l := l) c e
    show semiconj_map ℚ_[l] _ ∈ p_adic_integer_matrix_subring l
    rw [f]; exact mul_mem (mul_mem (c.int l).1.1 (integral_element_maps_to_integral_closure h n a (b o))) (c.int l).1.2
theorem rho_preserves_integral_subring (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (height_zero_real : real_representation_relations) (h : hypothesis_structure_nonzero_weights y U ρ τ i m M) (n : ¬l ∣ m) : lie_algebra_data y U (representable_by_polynomial l) ρ := ad_scaling_real_extended l1 height_zero_real h.un.re fun x e o =>
  (congrArg (· ∈ p_adic_integer_matrix_subring l) (representation_to_matrix_rational ρ _ x)).mp (integral_element_maps_to_integral_closure h n (Submodule.subset_span ⟨x, e, rfl⟩) o)
theorem fin2_to_int_embedding (c : compatible_data y U ρ i) {b} (e : b ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i) (o : b ∈ (representable_by_polynomial l).matrix) : c.γ.1 * b * c.γ⁻¹.1 ∈ (representable_by_polynomial l).matrix := by
  show semiconj_map ℚ_[l] _ ∈ p_adic_integer_matrix_subring l
  rw [tor_extended_result c e]; exact mul_mem (mul_mem (c.int l).1.1 o) (c.int l).1.2

theorem beta_characterization_via_ring_hom (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) (height_zero_real : real_representation_relations) (r1 : uniform_algebraic_conditions) : gl_n_over_l := fun D g => by
  obtain ⟨_, r1⟩ := r1 D g
  refine ⟨C_map_subtype_commutes D.n (Fintype.card (fin_g_coproduct g × fin_g_coproduct g)) + Fintype.card (fin_g_coproduct g) ^ 2 * (Fintype.card (fin_g_coproduct g)).factorial + 2 +
    ∑ p : Fin D.n × Fin D.n, ((transpose_relation D.L ℚ)⁻¹ p.1 p.2).den, fun y U ρ τ i m M N h bounded_of_succ c₁ c₂ l _ n T hT => ?_⟩
  have u := fun (a : ℕ) e => show (a : ℚ)⁻¹ ∈ representable_by_polynomial l from a.eq_zero_or_pos.elim (fun o => by simp [o]) fun o =>
    inverse_of_coprime_nat_in_p_adic_ring fun d => n (((d.trans (Nat.dvd_factorial o e)).mul_right _).mul_right _)
  have nm : ¬l ∣ m := fun d => n ((d.mul_left _).mul_right _)
  have hf := @unit_factor_two (fin_g_coproduct g) _ _ D y U (representable_by_polynomial l) (fun c => galois_descent_framework.galois_eigenvalue_adjoint_action.galois_fixed_by_valuation_approximation a2) le_H_plus_one_times_pi field_descent_valuation_3 h.un.re.1 N bounded_of_succ (inverse_of_coprime_nat_in_p_adic_ring fun d => n (d.mul_left _))
    (bounded_scalar_multiple_iff _ fun a e => u a (le_add_left e)) fun a e => u a (le_add_right (le_add_right (le_add_right e)))
  obtain ⟨π₀, p⟩ := hf (rho_preserves_integral_subring l1 height_zero_real h nm) (rho_preserves_integral_subring l1 height_zero_real h nm)
  obtain ⟨π, q⟩ := hf (real_cast_bound_at_level l1 height_zero_real h nm c₁) (real_cast_bound_at_level l1 height_zero_real h nm c₂)
  obtain ⟨b, b', d, bi⟩ := param_matrix (Γ := representable_by_polynomial l) h.un.im.1 h.un.im.2.2 (h.int l _ (.inl rfl))
    (u 2 (le_add_right (le_add_left le_rfl))) rfl (r1 y U ρ τ i h.un).exponential_growth_bounds_4 p
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen⟩ := central_invertible_element_in_matrix_algebra d bi fun a e => u a (le_add_right (le_add_right (le_add_left e)))
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity⟩ := q T
  obtain ⟨f1, f2, l_fixes_vector_c⟩ := step_mean d w_of_WEx_identity W_cubed_zero W_Ex_zero_if_EE_eigen c₁.γ c₂.γ (π T) _ rfl
  refine ⟨_, ⟨⟨fun x e => l_fixes_vector_c _ _ (pm_identity x e) (fun a o => mapped_G_satisfies_condition c₁ o e) fun a o => mapped_G_satisfies_condition c₂ o e, f1⟩,
    fun ψ k => (f2 ψ k.2).trans (ev_negation_identity ψ k.1)⟩, ?_⟩
  have t : T ∈ (representable_by_polynomial l).matrix := fun s t => by
    obtain ⟨a, e⟩ := hT s t
    exact e ▸ intCast_mem (representable_by_polynomial l) a
  have k : ∀ j, c₂.γ.1 * b j * c₂.γ⁻¹.1 * π T * (c₁.γ.1 * (b' j * w) * c₁.γ⁻¹.1) ∈ (representable_by_polynomial l).matrix := fun j =>
    Subring.mul_mem _ (Subring.mul_mem _ (fin2_to_int_embedding c₂ (d.m' j).1 (bi j).1) (q_bracket_bound t))
      (fin2_to_int_embedding c₁ (Subalgebra.mul_mem _ (d.m' j).2 w_of_WEx_identity) (Subring.mul_mem _ (bi j).2 w_of_EE_identity))
  have := Subring.sum_mem _ fun j (_ : j ∈ Finset.univ) => k j
  exact this

end almost_complex_lattice_automorphic.integer_matrix_properties.polynomial_bound_lie_element
