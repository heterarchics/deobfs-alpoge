import Proofs.theta_series_transcendence
import Proofs.symplectic_theta_series
import Proofs.galois_theta_symplectic
set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.G
open Matrix Complex matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.torus_fourier_theta_series (base_scale_factor L separable_element symplectic_family_condition projective_three_points general_block_matrix ad_cubed_eq_ad operator_trace_invariance block_matrix_type cast_vec_int_to_rat construct_H_from_e map_ofReal_formula lifting_with_ring_hom three_way_index_sum_type zmod_matrix_equiv_iff congruence_iff_mod_reduction lattice_polarization_property equiv_iff_symplectic_conj theta_function_properties_trace_identities_and_valuation_bounds shift_le_out matrix_offdiag_left matrix_offdiag_right wittrig_evaluation_condition_instance)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : triplet_structure (g + r)} {u : ℕ → matrix_over (g + r) ℤ}

def cancellation_mod_three {R : Type} (A : matrix_over (g + r) R) : block_matrix_type (fin_g_coproduct g) (Fin r) R := A.submatrix (g_inverse_lipschitz g r) (g_inverse_lipschitz g r)
theorem bottom_right_submatrix_reindex_inverse {R : Type} (A : block_matrix_type (fin_g_coproduct g) (Fin r) R) : cancellation_mod_three (reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) A) = A := by ext; simp [cancellation_mod_three]
theorem bottom_right_submatrix_mul {R : Type} [CommRing R] (A B : matrix_over (g + r) R) : cancellation_mod_three (A * B) = cancellation_mod_three A * cancellation_mod_three B :=
  (submatrix_mul_equiv _ _ _ _ _).symm
theorem top_left_block_equals_original {R : Type} (A : matrix_over (g + r) R) : submatrix_top_left_sum_type A = (cancellation_mod_three A).toBlocks₁₁ := by ext (i | i) (j | j) <;> rfl
theorem inclusion_inl_inl_cast (i : Fin g) : g_inverse_lipschitz g r (.inl (.inl i)) = .inl (Fin.castAdd r i) := rfl
theorem inclusion_inl_inr_cast (i : Fin g) : g_inverse_lipschitz g r (.inl (.inr i)) = .inr (Fin.castAdd r i) := rfl
theorem inclusion_inr_inl_nat_add (i : Fin r) : g_inverse_lipschitz g r (.inr (.inl i)) = .inl (Fin.natAdd g i) := rfl
theorem inclusion_inr_inr_nat_add (i : Fin r) : g_inverse_lipschitz g r (.inr (.inr i)) = .inr (Fin.natAdd g i) := rfl
theorem proj_J_decomposition : cancellation_mod_three (J (Fin (g + r)) ℤ) = operator_trace_invariance (Fin r) (J (Fin g) ℤ) := by
  ext ((i | i) | i | i) ((j | j) | j | j) <;> simp [cancellation_mod_three, J, operator_trace_invariance, inclusion_inl_inl_cast, inclusion_inl_inr_cast, inclusion_inr_inl_nat_add, inclusion_inr_inr_nat_add, one_apply, Fin.ext_iff] <;> omega
theorem equiv_congruence_iff {N : ℕ} {A B : matrix_over (g + r) ℤ} : torus_fourier_theta_series.congruent_mod_n N (cancellation_mod_three A) (cancellation_mod_three B) ↔ approx_mod_integer N A B :=
  ⟨fun h i j => by simpa [cancellation_mod_three] using h ((g_inverse_lipschitz g r).symm i) ((g_inverse_lipschitz g r).symm j), fun h _ _ => h _ _⟩
theorem unitary_iff_single_col {A : matrix_over (g + r) ℤ} :
    torus_fourier_theta_series.multilinear_decomposition_property (cancellation_mod_three A) ↔ ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1 := by
  refine forall_congr' fun j => ⟨fun h => funext fun a => ?_, fun h => funext fun a => (congrFun h (g_inverse_lipschitz g r a)).trans ?_⟩
  · obtain ⟨a, rfl⟩ := (g_inverse_lipschitz g r).surjective a
    exact (congrFun h a).trans (by simp [← inclusion_inr_inr_nat_add, Pi.single_apply])
  · simp [← inclusion_inr_inr_nat_add, Pi.single_apply]
theorem eq_complex_dot (τ : triplet_structure g) (y : fin_g_coproduct g → ℝ) : theta_series_sum_theta_series_lie_algebra τ y = base_scale_factor τ (construct_H_from_e y) := by
  unfold theta_series_sum_theta_series_lie_algebra base_scale_factor torus_fourier_theta_series.term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, torus_fourier_theta_series.int_vec_to_complex_entry, sub_eq_add_neg, neg_div, construct_H_from_e]
theorem bilinear_form_eq_lifted (τ : triplet_structure g) (x y : fin_g_coproduct g → ℝ) : lower_tail_sup τ x y = L (J (Fin g) ℤ) (construct_H_from_e x) (base_scale_factor τ) (construct_H_from_e y) := by
  rw [lower_tail_sup, torus_fourier_theta_series.L_apply_x, eq_complex_dot, torus_fourier_theta_series.alternating_bilinear_form_siegel_parabolic_covering, ← torus_fourier_theta_series.ofReal_conj_compatibility, torus_fourier_theta_series.real_matrix_vec_mul_compat_complex, torus_fourier_theta_series.scalar_extension_of_symplectic_form]
  congr 2
  · simp [dotProduct, construct_H_from_e]
  · ext; simp [construct_H_from_e, add_comm]
abbrev reduced_theta_data (T : triplet_structure (g + r)) := separable_element (J (Fin g) ℤ) (base_scale_factor (delta_i T)) (real_cast_bound_at_level (abs_ev T)) (at_5 T)
abbrev reduced_equiv_property (σ : ℂ ≃+* ℂ) (T T' : triplet_structure (g + r)) (U : ℕ → block_matrix_type (fin_g_coproduct g) (Fin r) ℤ) : Prop :=
  symplectic_family_condition (J (Fin g) ℤ) σ (base_scale_factor (delta_i T)) (base_scale_factor (delta_i T')) (real_cast_bound_at_level (abs_ev T)) (real_cast_bound_at_level (abs_ev T')) (at_5 T) (at_5 T') U
theorem theta_rational_to_complex (bound_iterated : germ_valuation_axioms) (hT : T ∈ extended_siegel_domain g r) (y : fin_g_coproduct (g + r) → ℚ) : filtration_matroid T y = reduced_theta_data T fun a => (y (g_inverse_lipschitz g r a) : ℂ) := by
  obtain ⟨x, t, m, rfl⟩ : ∃ (x : fin_g_coproduct g → ℚ) (t m : Fin r → ℚ), y = Sum.elim x (Sum.elim t (-m)) ∘ (g_inverse_lipschitz g r).symm :=
    ⟨fun i => y (g_inverse_lipschitz g r (.inl i)), fun i => y (g_inverse_lipschitz g r (.inr (.inl i))), fun i => -y (g_inverse_lipschitz g r (.inr (.inr i))), by
      ext a; obtain ⟨a | a | a, rfl⟩ := (g_inverse_lipschitz g r).surjective a <;> simp⟩
  have e : (fun a => (((Sum.elim x (Sum.elim t (-m)) ∘ (g_inverse_lipschitz g r).symm) (g_inverse_lipschitz g r a) : ℚ) : ℂ)) =
      torus_fourier_theta_series.vector_extension_sum_elim (construct_H_from_e fun i => x i) (fun i => t i) (-fun i => (m i : ℂ)) := by ext (a | a | a) <;> simp [construct_H_from_e]
  rw [((bound_iterated g r).1 T hT).1, e, reduced_theta_data, torus_fourier_theta_series.gaussian_kernel_substitution, bilinear_form_eq_lifted, show construct_H_from_e (abs_ev T *ᵥ fun j => (m j : ℝ)) = real_cast_bound_at_level (abs_ev T) *ᵥ fun i => (m i : ℂ) by
    ext; simp [construct_H_from_e, real_cast_bound_at_level, mulVec, dotProduct]]
theorem theta_scaled_rational (bound_iterated : germ_valuation_axioms) (hT : T ∈ extended_siegel_domain g r) (y : fin_g_coproduct (g + r) → ℤ) (N : ℕ) :
    (filtration_matroid T fun i => (y i : ℚ) / N) = reduced_theta_data T ((N : ℂ)⁻¹ • cast_vec_int_to_rat (y ∘ g_inverse_lipschitz g r)) := by
  rw [theta_rational_to_complex bound_iterated hT]; congr 1; ext a; simp [torus_fourier_theta_series.int_vec_to_complex_entry, div_eq_inv_mul]
theorem matrix_vec_mul_reindex (A : matrix_over (g + r) ℤ) (y : fin_g_coproduct (g + r) → ℤ) : (A *ᵥ y) ∘ g_inverse_lipschitz g r = cancellation_mod_three A *ᵥ (y ∘ g_inverse_lipschitz g r) := by
  rw [cancellation_mod_three, submatrix_mulVec_equiv]; congr 2; ext; simp
theorem theta_equiv_iff_reduced (bound_iterated : germ_valuation_axioms) (hT : T ∈ extended_siegel_domain g r) (hT' : T' ∈ extended_siegel_domain g r) {κ : ℂ} {N N' : ℕ} (a : 0 < N') (b : 2 * N ^ 2 ∣ N')
    {A : matrix_over (g + r) ℤ} : (∀ y : fin_g_coproduct (g + r) → ℤ, σ (filtration_matroid T fun i => (y i : ℚ) / N) = κ * filtration_matroid T' fun i => ((A *ᵥ y) i : ℚ) / N) ↔
      ∀ y, (N : ℂ) • y ∈ three_way_index_sum_type _ → σ (reduced_theta_data T y) = κ * reduced_theta_data T' (map_ofReal_formula (cancellation_mod_three A) *ᵥ y) := by
  have h0 : (N : ℂ) ≠ 0 := by rw [Nat.cast_ne_zero]; rintro rfl; simp at b; omega
  simp only [theta_scaled_rational bound_iterated hT, theta_scaled_rational bound_iterated hT', matrix_vec_mul_reindex, ← torus_fourier_theta_series.int_matrix_vec_mul_compat_complex, ← mulVec_smul]
  refine ⟨fun h y ⟨m, hm⟩ => ?_, fun h y => h _ (by rw [smul_inv_smul₀ h0]; exact torus_fourier_theta_series.integer_vector_in_lattice _)⟩
  have := h (m ∘ (g_inverse_lipschitz g r).symm)
  rwa [show (m ∘ (g_inverse_lipschitz g r).symm) ∘ g_inverse_lipschitz g r = m by ext; simp, hm, inv_smul_smul₀ h0] at this
theorem congruence_J_decomposition {N : ℕ} {A : matrix_over (g + r) ℤ} {k : ℤ} : approx_mod_integer N (Aᵀ * J (Fin (g + r)) ℤ * A) (k • J (Fin (g + r)) ℤ) ↔
    torus_fourier_theta_series.congruent_mod_n N ((cancellation_mod_three A)ᵀ * operator_trace_invariance (Fin r) (J (Fin g) ℤ) * cancellation_mod_three A) (k • operator_trace_invariance (Fin r) (J (Fin g) ℤ)) := by
  rw [← equiv_congruence_iff, bottom_right_submatrix_mul, bottom_right_submatrix_mul, ← proj_J_decomposition]; rfl
theorem sufficient_conditions_for_equiv (bound_iterated : germ_valuation_axioms) (hT : T ∈ extended_siegel_domain g r) (hT' : T' ∈ extended_siegel_domain g r) (galois_equivariant_pair_implies_approx_sequence : ∀ N N', 0 < N' → N ∣ N' → approx_mod_integer N (u N) (u N'))
    (row : ∀ N j, u N (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1)
    (mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
      approx_mod_integer N ((u N)ᵀ * J (Fin (g + r)) ℤ * u N) (k • J (Fin (g + r)) ℤ))
    (val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : fin_g_coproduct (g + r) → ℤ,
      σ (filtration_matroid T fun i => (y i : ℚ) / N) = κ * filtration_matroid T' fun i => ((u N' *ᵥ y) i : ℚ) / N) : reduced_equiv_property σ T T' fun N => cancellation_mod_three (u N) :=
  ⟨⟨fun N N' a b => equiv_congruence_iff.2 (galois_equivariant_pair_implies_approx_sequence N N' a b), fun N h => (mul N h).imp fun _ a => ⟨a.1, congruence_J_decomposition.1 a.2⟩,
    val.imp fun _ h => ⟨h.1, fun N N' a b => (theta_equiv_iff_reduced bound_iterated hT hT' a b).1 (h.2 N N' a b)⟩⟩, fun N => unitary_iff_single_col.2 (row N)⟩
theorem max_bound_bounded_arithmetic_instances_3_2 (bound_iterated : germ_valuation_axioms) (m : compatible_isomorphism_structure σ T T' u) : reduced_equiv_property σ T T' fun N => cancellation_mod_three (u N) := sufficient_conditions_for_equiv bound_iterated m.src m.tgt m.galois_equivariant_pair_implies_approx_sequence m.row m.mul m.val
theorem reduced_equiv_implies_equiv (l1 : inverse_sq_list) (bound_iterated : germ_valuation_axioms) (hT : T ∈ extended_siegel_domain g r) (hT' : T' ∈ extended_siegel_domain g r) (m : reduced_equiv_property σ T T' fun N => cancellation_mod_three (u N)) :
    compatible_isomorphism_structure σ T T' u := by
  obtain ⟨κ, V⟩ := m.am.val
  refine ⟨hT, hT', equiv_iff_symplectic_conj.2 ⟨hT.2, hT'.2, ?_⟩, fun N N' a b => equiv_congruence_iff.1 (m.am.galois_equivariant_pair_implies_approx_sequence N N' a b), fun N => unitary_iff_single_col.1 (m.row N),
    fun N h => (m.am.mul N h).imp fun _ a => ⟨a.1, congruence_J_decomposition.2 a.2⟩, κ, V.1,
    fun N N' a b => (theta_equiv_iff_reduced bound_iterated hT hT' a b).2 (V.2 N N' a b)⟩
  simp only [top_left_block_equals_original]; exact (m.homogenize_with_none (lattice_polarization_property l1 hT'.2) V).2.1
theorem reindex_equiv_preservation (l1 : inverse_sq_list) (bound_iterated : germ_valuation_axioms) (hT : T ∈ extended_siegel_domain g r) (hT' : T' ∈ extended_siegel_domain g r) {U : ℕ → block_matrix_type (fin_g_coproduct g) (Fin r) ℤ}
    (m : reduced_equiv_property σ T T' U) : compatible_isomorphism_structure σ T T' fun N => reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) (U N) :=
  reduced_equiv_implies_equiv l1 bound_iterated hT hT' (by simpa only [bottom_right_submatrix_reindex_inverse] using m)
theorem eq_matrix_block_congruence (M : ℕ) (τ : triplet_structure g) (y : fin_g_coproduct g → ℝ) : box_sum_over_finite_set M τ y = torus_fourier_theta_series.l_function_with_root_of_unity (J (Fin g) ℤ) (base_scale_factor τ) M (construct_H_from_e y) := by
  ext c
  rw [box_sum_over_finite_set, bilinear_form_eq_lifted, torus_fourier_theta_series.l_function_with_root_of_unity, show (construct_H_from_e fun i => ((c i : ℕ) : ℝ) / M) = torus_fourier_theta_series.tag_of M c by
    ext; simp [construct_H_from_e, torus_fourier_theta_series.tag_of, torus_fourier_theta_series.int_vec_to_complex_entry, div_eq_inv_mul]]
theorem of_mem_x (h : pushout_property) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) : torus_fourier_theta_series.good_pair_conditions_torus_fourier_theta_series (J (Fin g) ℤ) (base_scale_factor τ) := by
  refine ⟨fun y hy => ?_, fun N hN y y' hy hy' p => ?_, fun N hN x h0 hx => ?_⟩
  · rw [hy.eq, ← eq_matrix_block_congruence]; exact (h g 2 two_pos dvd_rfl τ hτ).1 _
  · rw [hy.eq, hy'.eq, ← eq_matrix_block_congruence, ← eq_matrix_block_congruence] at p
    obtain ⟨l, e⟩ := (h g _ (by omega) (Dvd.intro _ rfl) τ hτ).2.1 _ _ p
    refine ⟨_, torus_fourier_theta_series.integer_vector_in_lattice l, ?_⟩
    rw [hy'.eq, e]; ext i; apply Complex.ext <;> simp [construct_H_from_e, torus_fourier_theta_series.int_vec_to_complex_entry, hy i]
  · obtain ⟨y, p⟩ := (h g _ (by omega) (Dvd.intro _ rfl) τ hτ).2.2.2 x h0 fun k P a b => hx k P a fun y hy => by
      rw [hy.eq, ← eq_matrix_block_congruence]; exact b _
    exact ⟨_, torus_fourier_theta_series.real_embedding_is_real_vector y, eq_matrix_block_congruence _ τ y ▸ p⟩
theorem matrix_property {a b : Type} (X : Matrix a b ℝ) : torus_fourier_theta_series.matrix_is_real (real_cast_bound_at_level X) := fun _ _ => ofReal_im _

theorem measure_m_equals_opaque_constant (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) : character_eigenvalue_prop := by
  intro g γ
  obtain ⟨τ₀, h0⟩ := (l1 g).2.2.2
  have hs := SymplecticGroup.mem_iff'.1 γ.2
  obtain ⟨e, h1, h2⟩ := torus_fourier_theta_series.symplectic_character_identity (lattice_polarization_property l1 h0) hs
  refine ⟨e, fun h => h1 (torus_fourier_theta_series.norm_preservation_mod_2N l1 (N := 1) (Or.inl h)), fun τ hτ => ?_⟩
  obtain ⟨c, hc, h⟩ := torus_fourier_theta_series.symplectic_function_proportionality (lattice_polarization_property l1 hτ) (lattice_polarization_property l1 (torus_fourier_theta_series.integral_conj_preserves_set_and_commutation choice_q_H_pi_bound γ hτ).1) hs (torus_fourier_theta_series.integral_conj_preserves_set_and_commutation choice_q_H_pi_bound γ hτ).2 h2
  refine ⟨c, hc, fun y => ?_⟩
  rw [eq_complex_dot, torus_fourier_theta_series.toR_map_int_cast, ← torus_fourier_theta_series.real_matrix_vec_mul_compat_complex, torus_fourier_theta_series.ofReal_conj_compatibility, h, bilinear_form_eq_lifted, show (construct_H_from_e fun i => (e i : ℝ) / 2) = (2 : ℂ)⁻¹ • cast_vec_int_to_rat e by
    ext; simp [construct_H_from_e, torus_fourier_theta_series.int_vec_to_complex_entry, div_eq_inv_mul]]
theorem from_conditions_matrix_block_congruence_3 (l1 : inverse_sq_list) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (hF : pushout_property) (bound_iterated : germ_valuation_axioms) : approximation_extension_property_theta_series_lie_algebra := by
  intro g r σ T τ' u₀ hT m L₀ hL
  have h := (equiv_iff_symplectic_conj.1 m).2.2
  obtain ⟨κ, V⟩ := h.val
  obtain ⟨v', s', B, C, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7⟩ := torus_fourier_theta_series.lifting_data_structure_torus_fourier_theta_series.lift ⟨⟨_, _, lattice_polarization_property l1 m.src⟩, ⟨_, _, lattice_polarization_property l1 m.tgt⟩, h, V,
    of_mem_x hF m.src, of_mem_x hF m.tgt⟩ (matrix_property (abs_ev T)) (at_5 T) hL
  obtain ⟨k, M⟩ := torus_fourier_theta_series.existence_of_k_from_valuation_data h (lattice_polarization_property l1 m.tgt) V.1 ackermann_bound_by_A (fun N hN => congruence_iff_mod_reduction.2 (by rw [iterate_ack_four_le_ack_six N hN])) a7
  obtain ⟨c1, c2, abs_le_one_cases, main_result_step_three, -⟩ := (ad_J_is_idempotent_cubed g r).2.1 τ' m.tgt (v'.map re) s' a2
  have e : real_cast_bound_at_level (v'.map re) = v' := by ext i j; apply Complex.ext <;> simp [real_cast_bound_at_level, a1 i j]
  refine ⟨_, _, reindex_equiv_preservation l1 bound_iterated hT c1 (by rw [reduced_equiv_property, c2, abs_le_one_cases, main_result_step_three, e]; exact M), c2, fun N => by rw [top_left_block_equals_original, bottom_right_submatrix_reindex_inverse]; rfl,
    fun j => funext fun a => ?_⟩
  obtain ⟨a | a | a, rfl⟩ := (g_inverse_lipschitz g r).surjective a <;> simp [← inclusion_inr_inr_nat_add, projective_three_points, general_block_matrix, a3, a_le_t_minus_invR_times_J_with_Q, Pi.single_apply, one_apply]
theorem from_matrix_block_congruence (l1 : inverse_sq_list) (bound_iterated : germ_valuation_axioms) (h : approximation_extension_property_theta_series_lie_algebra) : galois_equivariance_prop := by
  intro g r M hM G σ hσ T hT
  obtain ⟨τ', u₀, m, k, e, hk⟩ := G σ _ hT.2
  have h2 : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨T', u, m', -, p, q⟩ := h g r σ T τ' u₀ hT m _ h2
  have X := max_bound_bounded_arithmetic_instances_3_2 bound_iterated m'
  obtain ⟨k', hk', n, -⟩ := X.product_sum_eval wittrig_evaluation_condition_instance h2
  have z : σ (ex (1 / (2 * M ^ 2 : ℕ))) = ex ((1 : ℤ) / (2 * M ^ 2 : ℕ)) := by push_cast; exact hσ
  have e1 := congruence_iff_mod_reduction.1 (torus_fourier_theta_series.congruence_preserves_matrix_relation (g := g) (torus_fourier_theta_series.exp_rational_eq_implies_zmod_eq h2 (a := k) (Eq.trans (by push_cast; exact hk.symm) z)))
  have e2 := torus_fourier_theta_series.exp_rational_eq_implies_zmod_eq h2 (hk'.symm.trans z)
  have g_inverse_lipschitz : matrix_offdiag_left (cancellation_mod_three (u (2 * M ^ 2))) = 0 := by
    ext i j; simpa [← inclusion_inr_inr_nat_add, Pi.single_apply, matrix_offdiag_left, cancellation_mod_three] using congrFun (q j) (g_inverse_lipschitz g r (.inl i))
  have eventually_property_c_at_top : matrix_offdiag_right (cancellation_mod_three (u (2 * M ^ 2))) = 0 := by
    ext i j; simpa [← inclusion_inr_inr_nat_add, Pi.single_apply, matrix_offdiag_right, cancellation_mod_three] using congrFun (q j) (theta_series_lie_algebra.g_inverse_lipschitz g r (.inr (.inl i)))
  have bounded_height_and_index_main_implication : projective_three_points (J (Fin g) ℤ) (torus_fourier_theta_series.digit_weighted_with_piecewise_gamma g 1) (0 : is_product_function g r ℤ) 1 0 = 1 := by simp [projective_three_points, general_block_matrix, torus_fourier_theta_series.conj_one_eq_one]
  have c : torus_fourier_theta_series.congruent_mod_n (2 * M ^ 2) (cancellation_mod_three (u (2 * M ^ 2))) 1 := zmod_matrix_equiv_iff.2 ((zmod_matrix_equiv_iff.1 n).trans (by
    rw [← bounded_height_and_index_main_implication, g_inverse_lipschitz, eventually_property_c_at_top, ← top_left_block_equals_original, p, e, ← torus_fourier_theta_series.digit_weighted_with_piecewise_gamma]
    simp only [projective_three_points, torus_fourier_theta_series.reduce_mod_n_eq_map, torus_fourier_theta_series.block_matrix_map_ring_hom, torus_fourier_theta_series.neg_product_map_commutes, eq_intCast, e1, e2]))
  obtain ⟨κ, hκ, V⟩ := X.am.val
  have f : ∀ y : fin_g_coproduct (g + r) → ℚ, (∀ a, ∃ n : ℤ, (n : ℚ) = M * y a) → σ (filtration_matroid T y) = κ * filtration_matroid T' y := fun y hy => by
    choose n hn using hy
    have hz : (M : ℂ) • (fun a => (y (theta_series_lie_algebra.g_inverse_lipschitz g r a) : ℂ)) ∈ three_way_index_sum_type _ :=
      ⟨n ∘ theta_series_lie_algebra.g_inverse_lipschitz g r, funext fun a => show ((n _ : ℤ) : ℂ) = M * (y _ : ℂ) by exact_mod_cast hn _⟩
    rw [theta_rational_to_complex bound_iterated hT, theta_rational_to_complex bound_iterated m'.tgt, V M _ h2 dvd_rfl _ hz, torus_fourier_theta_series.theta_equality_under_congruence (lattice_polarization_property l1 m'.pure.tgt) (X.row _)
      (bounded_height_and_index_main_implication ▸ torus_fourier_theta_series.block_matrix_is_identity_on_rho _ _ _ _ _) c dvd_rfl hz, map_one, one_mulVec]
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨T', u, m', hT, m'.tgt, κ⁻¹, inv_ne_zero hκ, funext fun c => ?_⟩
  rw [Pi.smul_apply, co, co, f, smul_eq_mul, inv_mul_cancel_left₀ hκ]
  rintro (a | a) <;> refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · exact ⟨(c.2 (.inl i) : ℕ), by simp [mul_div_cancel₀ _ hM']⟩
  · exact ⟨0, by simp⟩
  · exact ⟨(c.2 (.inr i) : ℕ), by simp [mul_div_cancel₀ _ hM']⟩
  · obtain ⟨_ | p, c⟩ := c
    · exact ⟨0, by simp⟩
    · exact ⟨if j = p.1.1 ∨ j = p.1.2 then -M else 0, by simp⟩

end theta_series_lie_algebra.G
