import Proofs.exponential_lattice_decomp
import Proofs.block_diagonal_linear_maps
import Proofs.gamma_torsion_linear_action
import Proofs.galois_lattice_torsion_pairing

open galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry sigma_decomposition_and_lattice Matrix Module
noncomputable section
namespace lattice_reindexing_linear_maps.galois_lattice_torsion

variable {K M : intermediate_field_Q_galois_stabilizer_arithmetic} {A B C : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : pair_of_rational_vectors (Fin g) →+ kz_exponential_property.main_structure_unitary_approximation_setup A}
variable {T : pair_of_rational_vectors (with_gamma_self_bound (Fin g)) ≃ₗ[ℚ] pair_of_rational_vectors (with_gamma_self_bound (Fin g))} {l : ℕ}

theorem isometry_structure.lift (h : abelian_module_periodicity_structure A X π) (z : isometry_structure π.ker T l) {γ : stabilizer_of_intermediate_field K} (f : is_fourier_type A ε γ) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin g)), c ∣ N →
      (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
        ∀ b, π (N • b) = 0 → γ.1 (ε (alternating_dot_product a b)) = ε (alternating_dot_product (U a) (U b))) →
      ∀ a, 8 • a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _ → T.symm (block_diagonal_linear_map_sigma_decomposition_and_lattice (fun _ : Fin 8 => U) (T a)) - a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry _ := by
  obtain ⟨k₁, m, m0, k₂⟩ := h.ker
  have t := X.mollified_convolution_smooth_mollification.left_mult_conjugation 2 le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = m * (m * 8) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by rw [hc]; positivity
  refine ⟨c, c0, fun N U ⟨d, hd⟩ u a ha => ?_⟩
  have lv : ∀ {j : ℕ} {a}, j ∣ c → π (j • a) = 0 → π (N • a) = 0 := fun ⟨i, p⟩ q => by
    rw [hd, p, mul_assoc, mul_comm, mul_smul, map_nsmul, q, smul_zero]
  have l1 : ∀ {a}, π a = 0 → π (N • a) = 0 := fun q => by rw [map_nsmul, q, smul_zero]
  have u1 : ∀ {a}, π a = 0 → π (U a) = 0 := fun q => by rw [← (u _ (l1 q)).1, q, smul_zero]
  have h_pi_vanish : ∀ a, π (8 • a) = 0 → π (U a - a) = 0 := fun a q => by
    rw [map_sub, ← (u _ (lv ⟨m * m, by rw [hc]; ring⟩ q)).1, f.1 _ (map_nsmul π 8 a ▸ q), sub_self]
  obtain ⟨y, hy⟩ : ∃ y : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin g), ∀ a, y (8 • a) = U a - a :=
    ⟨(8 : ℚ)⁻¹ • (U - LinearMap.id), fun a => by
      rw [map_nsmul, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num⟩
  convert z.keep y (fun x q => ?_) (fun x q b hb => ?_) _ ha using 1
  · refine T.injective (sigma_extensionality fun i => ?_)
    rw [map_sub, T.apply_symm_apply, T.apply_symm_apply, map_sub, block_diag_inj_apply_linear_map, block_diag_inj_apply_linear_map, map_nsmul T,
      map_nsmul (frobenius_complement_map i), hy]
  · obtain ⟨x, rfl⟩ := divisibility_existence (m := 8) (by decide) x
    exact hy x ▸ h_pi_vanish x q
  obtain ⟨x, rfl⟩ := divisibility_existence (m := 8) (by decide) x
  have x1 : π (c • x) = 0 := by
    rw [hc, mul_smul, mul_smul]
    exact k₂ _ (integrality_criterion_sigma_decomposition_and_lattice fun w p => by
      simpa only [bilinear_form_agreement_sigma_decomposition_and_lattice, map_nsmul, LinearMap.smul_apply, smul_comm m 8] using q _ (k₂ w p))
  obtain ⟨b, rfl⟩ := divisibility_existence c0 b
  have exponential_size_bound : c • γ⁻¹ • π b = 0 := by rw [← smul_comm, ← map_nsmul, hb, smul_zero]
  obtain ⟨s, hs⟩ := h.surjective_cover _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨c, Nat.pos_of_ne_zero c0, exponential_size_bound⟩)
  rw [← hs, ← map_nsmul] at exponential_size_bound
  have period_matrix_col0 : π (b - U s) = 0 := by
    rw [map_sub, ← (u _ (lv dvd_rfl exponential_size_bound)).1, hs, smul_inv_smul, sub_self]
  obtain ⟨v, boolean_component_weight⟩ := divisibility_existence (m := 8) (by decide) (c • s)
  obtain ⟨z₁, e₁⟩ := integer_valued_sequences.bilinear_form_integer_valued (k₁ (u1 x1)) (k₁ period_matrix_col0)
  obtain ⟨z₂, e₂⟩ := integer_valued_sequences.bilinear_form_integer_valued (k₁ x1) (k₁ period_matrix_col0)
  obtain ⟨z₃, e₃⟩ := q _ (h_pi_vanish v (boolean_component_weight ▸ exponential_size_bound))
  obtain ⟨h_sl2_point, e₄⟩ := q _ exponential_size_bound
  have e₅ := (u x (lv dvd_rfl x1)).2 _ (l1 exponential_size_bound)
  have e₆ : alternating_dot_product x (c • s) = h_sl2_point * (1 / 8) := by
    rw [← e₄, bilinear_form_agreement_sigma_decomposition_and_lattice (8 • x), map_nsmul (bilinear_form_on_finite_type _), LinearMap.smul_apply, nsmul_eq_mul, bilinear_form_agreement_sigma_decomposition_and_lattice]
    ring
  rw [e₆, (integer_valued_sequences.exp_mul_pow_eq t _ _).1, map_zpow₀, f.2, ← (integer_valued_sequences.exp_mul_pow_eq t _ _).1, ← e₆] at e₅
  have e₇ : ε (alternating_dot_product (U x) (U (c • s)) - alternating_dot_product x (c • s)) = 1 := mul_right_cancel₀ (integer_valued_sequences.exp_mul_pow_eq t 0 _).2
    (by rw [← t.add, sub_add_cancel, one_mul, e₅])
  obtain ⟨h_evaluation, e₈⟩ := (ex_two_t_eq_one_iff_integer _).1 ((X.half_dim_intersection.ex _).symm.trans (by
    rw [two_mul, t.add, e₇, one_mul, map_one]))
  have h_arith := congrArg (fun w => alternating_dot_product x (U w - w)) boolean_component_weight
  refine ⟨z₁ - z₂ - z₃ + h_evaluation, ?_⟩
  simp only [hy]
  simp only [bilinear_form_agreement_sigma_decomposition_and_lattice, map_sub, map_nsmul, LinearMap.sub_apply, LinearMap.smul_apply] at e₁ e₂ e₃ e₈ h_arith ⊢
  simp only [nsmul_eq_mul] at e₁ e₂ e₃ e₈ h_arith ⊢
  push_cast at *
  linear_combination e₁ - e₂ - e₃ + e₈ - h_arith

end lattice_reindexing_linear_maps.galois_lattice_torsion

end
