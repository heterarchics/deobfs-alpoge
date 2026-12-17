import Proofs.block_matrix_decomposition_3
import Proofs.symmetric_lie_extension
import Proofs.matrix_entry_bounds_3

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.J
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.L augmented_filter_structure Matrix Polynomial
open almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure (vec_concat matrix_sum_linear_map pair_height_add action_pair_decompose mem_special_subset_iff_pair sumElimReindex_surjective sum_embedding_injective block_diag_add_function_class_preservation_and_block_diagonal_maps block_diag_int_cast product_domain_iff)
open almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result (polynomial_nat_bounded_by_power mono lift_equiv)
open theta_series_lie_algebra (combine_integrals pair_well_formed fixes_low_vectors)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {E E₂ : data_bundle_almost_complex_lattice_automorphic} {e : Fin E.n ⊕ Fin E.n ≃ Fin E₂.n} (q : transfer_structure_congruence.is_product_embedding e)
include q
theorem exists_subspace_compatibility {U : nat_le_mul_class E.n} (s : E.Sub U) {X : ℕ} (h : transfer_structure_congruence.bounded_rational_submodule U X) (h' : transfer_structure_congruence.bounded_rational_submodule (transfer_structure_congruence.commutator_set E U U) X) : ∃ G, E₂.Sub G ∧ transfer_structure_congruence.bounded_rational_submodule G X ∧
    ∀ a b, vec_concat e a b ∈ real_span_lie G ↔ (∀ x ∈ U, ad E.L ℝ b *ᵥ int_to_rat_coe x ∈ real_span_lie U) ∧ a - b ∈ real_span_lie U := by
  let G := make_tuple (e ∘ .inr) (p_adic_norm_formula E U U) ⊓ U.comap (LinearMap.funLeft ℚ ℚ (e ∘ .inl) - LinearMap.funLeft ℚ ℚ (e ∘ .inr))
  have m : ∀ a b, vec_concat e a b ∈ G ↔ b ∈ p_adic_norm_formula E U U ∧ a - b ∈ U := fun a b => by
    show transfer_structure_congruence.probability_x e a b ∘ (e ∘ .inr) ∈ p_adic_norm_formula E U U ∧ transfer_structure_congruence.probability_x e a b ∘ (e ∘ .inl) - transfer_structure_congruence.probability_x e a b ∘ (e ∘ .inr) ∈ U ↔ _
    rw [projection_recovery, cross_projection_vanishes]
  have t : transfer_structure_congruence.commutator_set E U U = p_adic_norm_formula E U U := Submodule.ext fun a => by
    simp only [transfer_structure_congruence.commutator_set, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
    exact forall₂_congr fun x _ => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_mem_iff]
  rw [t] at h'
  refine ⟨G, fun a u b v => ?_, fun z u => ?_, fun a b => ?_⟩
  · obtain ⟨⟨a, a', rfl⟩, b, b', rfl⟩ := And.intro (sumElimReindex_surjective e a) (sumElimReindex_surjective e b)
    rw [m] at u v
    rw [transfer_structure_congruence.subspace_data_structure.product_adjoint_mul_compat q, m]
    refine ⟨stabilizer_is_sub_automorphic_transfer_framework le_rfl _ u.1 _ v.1, ?_⟩
    convert add_mem (s _ u.2 _ v.2) (sub_mem (u.1 _ v.2) (v.1 _ u.2)) using 1
    rw [ad_antisymmetric_simultaneous_diagonalization_lie b']
    simp only [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, mulVec_sub]; abel
  · obtain ⟨a, b, rfl⟩ := sumElimReindex_surjective e z
    rw [m] at u
    rw [show vec_concat e a b = vec_concat e (a - b) 0 + vec_concat e b b by rw [block_diag_add_function_class_preservation_and_block_diagonal_maps, sub_add_cancel, zero_add]]
    let W := Submodule.span ℚ {x ∈ G | ∃ a, x = cast_vec_int_to_rat a ∧ ∀ i, |a i| ≤ X}
    exact W.add_mem (lift_equiv (W := W.comap (matrix_sum_linear_map ℚ e ∘ₗ LinearMap.inl ℚ _ _)) h (fun c k o => Submodule.subset_span
        ⟨(m _ _).2 ⟨zero_mem _, by simpa using k⟩, vec_concat e c 0, by rw [block_diag_int_cast]; rfl, N.pred_sum_equiv_iff (P := (|·| ≤ (X : ℤ))) o (by simp)⟩) u.2)
      (lift_equiv (W := W.comap (matrix_sum_linear_map ℚ e ∘ₗ LinearMap.id.prod LinearMap.id)) h' (fun c k o => Submodule.subset_span
        ⟨(m _ _).2 ⟨k, by simp⟩, vec_concat e c c, by rw [block_diag_int_cast]; rfl, N.pred_sum_equiv_iff (P := (|·| ≤ (X : ℤ))) o o⟩) u.1)
  · rw [← stabilizer_real_span_membership]
    simp only [toR_mem_span_toR, ← forall_and]
    refine forall_congr' fun φ => ?_
    rw [show φ ∘ vec_concat e a b = vec_concat e (φ ∘ a) (φ ∘ b) from coprod_map_comp φ, m, show φ ∘ (a - b) = φ ∘ a - φ ∘ b from funext fun i => φ.map_sub _ _]
theorem bounded_exponent_subgroup_existence (x : full_theorem_hypotheses) (submatrix_2 : transfer_structure_congruence.Ab_condition_def) : ∃ c : ℕ, ∀ (N : ℕ) y y', sc_reaches_class E N y y' → ∃ G, E₂.good_sequence_properties G (vec_concat e y' y) ∧ (∃ N' ≤ (N + 2) ^ c, E₂.valuation_divisibility_property_bounded_integer_matrix_constructions G N') ∧
    ∀ w, E₂.good_sequence_properties G (vec_concat e y' w) → w ∈ E.shifted_set (E.minimal_sub_object y) y := by
  obtain ⟨c, PP, hc, R⟩ := x.red E
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (submatrix_2 E) (submatrix_2 E₂)
  choose C1 h1 using fun P : gl_int E.n => transfer_structure_congruence.bounded_approximation_properties.existence_of_bounded_coefficients_bounded_approximation_properties_3 x.existence_of_bounded_coefficients_bounded_approximation_properties_3 P hc
  obtain ⟨k, hk⟩ := polynomial_nat_bounded_by_power (((C (PP.sup C1) * .X ^ 2 + 2) ^ a + C (PP.sup C1) * .X ^ 2 + 2) ^ b)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, ?_⟩
  rintro N y _ ⟨U, n, ⟨o, -⟩, hm, d, nN, η, hη, v, m, rfl⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := R y o.1
  have g := (((x.lv E 3).1 γ).1 hγ).1
  obtain ⟨o', t, -⟩ := bounded_lattice_approximation.transpose_2 x.lv x.action_preserves_subspace_and_rank g o
  have l := Finset.le_sup (f := C1) hP
  have s1 := mono (Y := PP.sup C1 * N ^ 2) (h1 P _ _ n r o' (bounded_lattice_approximation.map_preserves_dependence g d)).1 (by gcongr; exact_mod_cast nN)
  obtain ⟨G, g1, g2, eta2_over_eta3_cubed⟩ := exists_subspace_compatibility q o'.2.1 (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))
  have m' := t.le ⟨v, m, rfl⟩
  have ad : E₂.good_sequence_properties G (vec_concat e (multiplicative_action_instance γ v) (multiplicative_action_instance γ y)) := ⟨(product_domain_iff q _ _).2 ⟨m'.1, o'.1⟩, g1, (eta2_over_eta3_cubed _ _).2 ⟨o'.2.2, m'.2⟩⟩
  obtain ⟨N', nb, bounded_of_succ⟩ := (hb _ _ g2).1 _ (strong_implies_weak_condition ad)
  have p := (((x.lv E₂ 3).1 _).1 ((mem_special_subset_iff_pair q x.lv dvd_rfl _).2 ⟨_, mul_mem hη (inv_mem hγ), _, inv_mem hγ, rfl⟩)).1
  have e1 : multiplicative_action_instance (pair_height_add e (η * γ⁻¹) γ⁻¹) (vec_concat e (multiplicative_action_instance γ v) (multiplicative_action_instance γ y)) = vec_concat e (multiplicative_action_instance η v) y := by
    rw [action_pair_decompose, ← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, ← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel_right, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one]
  have shift_two := (bounded_lattice_approximation.transpose_2 x.lv x.action_preserves_subspace_and_rank p (strong_implies_weak_condition ad)).1
  refine ⟨_, e1 ▸ ⟨shift_two.1, shift_two.2.1, bounded_lattice_approximation.span_membership_under_map ad.2.2⟩, ⟨N', nb.trans (hk _), bounded_lattice_approximation.map_preserves_dependence p bounded_of_succ⟩, fun w u => ?_⟩
  have u1 := bounded_lattice_approximation.span_membership_under_map (γ := (pair_height_add e (η * γ⁻¹) γ⁻¹)⁻¹) u.2.2
  have e2 : vec_concat e (multiplicative_action_instance η v) w = multiplicative_action_instance (pair_height_add e (η * γ⁻¹) γ⁻¹) (vec_concat e (multiplicative_action_instance γ v) (multiplicative_action_instance γ w)) := by
    rw [action_pair_decompose, ← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, ← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel_right, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one]
  rw [map_mulVecLin_inv_mulVecLin_eq_id, e2, ← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one] at u1
  have w_of_EE_identity := ((product_domain_iff q _ _).1 u.1).2
  obtain ⟨w', w_of_WEx_identity, W_cubed_zero⟩ := t.ge (show multiplicative_action_instance γ w ∈ _ from ⟨bounded_lattice_approximation.action_preserves_parabolic g w_of_EE_identity, by simpa using sub_mem m'.2 ((eta2_over_eta3_cubed _ _).1 u1).2⟩)
  have := congrArg (multiplicative_action_instance γ⁻¹) W_cubed_zero
  rw [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, ← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one, bounded_lattice_approximation.gl_rep_one] at this
  exact lie_ideal_kernel_subset hm (this ▸ w_of_WEx_identity)
end
variable {g r M : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} {p z : B.P r} (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (l1 : dimension_and_lattice_properties) (witt_trunc_lift : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲)
theorem and_le_E6 {l : B.L r} {N N' : ℕ} (h : spectral_gap_data l N) (u : N ≤ N') : spectral_gap_data l N' := ⟨theta_series_lie_algebra.counting_function_monotone_in_k h.1 u, h.2.imp fun _ v => ⟨v.1.trans u, v.2⟩⟩
def exists_label_with_membership_condition {B₂ : augmented_filter_structure (g + g)} (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n) (𝔲 : theta_series_lie_algebra.Sub r) (s : B.P r) (N : ℕ) (p : B.P r) : Prop :=
  ∃ l, good_sequence_properties l (pair_element e s p) ∧ spectral_gap_data l N ∧ ∀ z ∈ B.X r, good_sequence_properties l (pair_element e s z) → z ∈ shifted_set (combined_lie_algebra 𝔲 p) p
include a l1 witt_trunc_lift
theorem joint_condition_transfer (h : p ∈ B.X r) (u : z ∈ shifted_set (combined_lie_algebra 𝔲 p) p) (m : product_height (combined_lie_algebra 𝔲 p) p ≤ product_height (combined_lie_algebra 𝔲 z) z) : shifted_set (combined_lie_algebra 𝔲 p) p = shifted_set (combined_lie_algebra 𝔲 z) z := by
  have L := (l1 g r B).2
  obtain ⟨n, k⟩ := (L _ p).1 ((l1 g r B).1 𝔲 witt_trunc_lift p h).1
  obtain ⟨n1, shift_two, degree_triple, -⟩ := ((L _ p).2 n).2.2.1 z u
  have le := level_bound_propagation (𝔲 := 𝔲) a ((k z).1 u) le_sup_right
  rw [← shift_two]
  exact ((((L _ z).2 n1).2.2.2 _ ((L _ z).1 ((l1 g r B).1 𝔲 witt_trunc_lift z (((L _ p).2 n).2.1 u)).1).1).2.2.2.2
    (by rwa [inf_eq_right.2 le, degree_triple])).antisymm (order_leq_implies_subset le)
theorem transfer_property_under_alpha (h : p ∈ B.X r) (u : z ∈ shifted_set (pair_well_formed g 𝔲, ⊥) p) : z ∈ B.X r ∧ shifted_set (combined_lie_algebra 𝔲 z) z = shifted_set (combined_lie_algebra 𝔲 p) p ∧
    product_height (combined_lie_algebra 𝔲 z) z = product_height (combined_lie_algebra 𝔲 p) p := by
  have L := (l1 g r B).2
  have k : ∀ p ∈ B.X r, ∀ z ∈ shifted_set (pair_well_formed g 𝔲, ⊥) p, z ∈ shifted_set (combined_lie_algebra 𝔲 p) p ∧ combined_lie_algebra 𝔲 z ≤ combined_lie_algebra 𝔲 p := fun p h z u =>
    (and_iff_left_of_imp fun v => level_bound_propagation a ((((L _ p).1 ((l1 g r B).1 𝔲 witt_trunc_lift p h).1).2 z).1 v) le_sup_right).2
      (order_leq_implies_subset ⟨le_sup_right, bot_le⟩ u)
  obtain ⟨n1, shift_two, degree_triple, -⟩ := (L _ p).2 ((l1 g r B).1 𝔲 witt_trunc_lift p h).2.1
  rw [(k p h z u).2.antisymm (k z (shift_two u) p ((degree_triple z u).2.1.ge n1)).2]
  obtain ⟨-, square_cubic_bound, triple_product_cubic_bound, -⟩ := ((L _ p).2 ((L _ p).1 ((l1 g r B).1 𝔲 witt_trunc_lift p h).1).1).2.2.1 z (k p h z u).1
  exact ⟨shift_two u, square_cubic_bound, triple_product_cubic_bound⟩
theorem mul_comm_le_mul_pow_add (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (trace_nonneg_from_posdef : local_contractibility) (two : polynomial_step_bound) {B₂ : augmented_filter_structure (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : transfer_structure_congruence.is_product_embedding e) :
    ∃ c : ℕ, ∀ (N : ℕ), ∀ s ∈ B.X r, ∀ p ∈ B.X r, theta_series_lie_algebra.height_bounds_and_theta_series_approximation.lie_algebra_approximation_property 𝔲 N s.1 p.1 → sc_reaches_class B.E N (B.shifted_value p) (B.shifted_value s) → ∀ z ∈ shifted_set (pair_well_formed g 𝔲, ⊥) p,
      ∀ γ₁ γ, fixes_low_vectors γ₁ → fixes_low_vectors γ → ∀ δ₁ ∈ B.D.tag_of 3, ∀ δ ∈ B.D.tag_of 3, exists_label_with_membership_condition e 𝔲 (map_submodule_by_linear γ₁ δ₁ s) ((N + 2) ^ c) (map_submodule_by_linear γ δ z) := by
  obtain ⟨E₂, e₂, q₂⟩ := y.pd B.E B.E
  obtain ⟨c, hc⟩ := bounded_exponent_subgroup_existence q₂ x y.submatrix_2
  obtain ⟨-, c', iterated_power_tower_bounded_height_finiteness⟩ := two g r B B B₂ e E₂ e₂ q q₂
  obtain ⟨N₀, property_N⟩ := theta_series_lie_algebra.N.symmetric_lie_extension_existence (g := g) a.G a.l witt_trunc_lift g r
  obtain ⟨k, hk⟩ := polynomial_nat_bounded_by_power (((.X + 2) ^ c + 2) ^ c' + (.X + C N₀))
  simp only [eval_add, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, ?_⟩
  rintro N s hs p hp ⟨𝔮, n, nN, a1, a2, a3⟩ nb z hz γ₁ γ i₁ i δ₁ d₁ δ d
  obtain ⟨G, g1, ⟨n', g2, eta2_over_eta3_cubed⟩, analytic_zeta_polynomial_dependence_result⟩ := hc N _ _ nb
  obtain ⟨U, u1, double_submodule_via_product⟩ := iterated_power_tower_bounded_height_finiteness G
  obtain ⟨n₂, triple_product_of_t_minus_one_is_zero, u4⟩ := u1 _ _ (strong_implies_weak_condition g1) eta2_over_eta3_cubed
  obtain ⟨𝔥, h1, h2⟩ := property_N 𝔮 _ n a1 a2
  obtain ⟨integer_matrix_one, total_scale, -⟩ := transfer_property_under_alpha a l1 witt_trunc_lift hp hz
  have bound_iterated : good_sequence_properties (𝔥, U) (pair_element e s z) := (double_submodule_via_product 𝔥 s z).2 ⟨(h2 _ hs.1 _ integer_matrix_one.1).2 ⟨p.1, ⟨hp.1, by simpa using neg_mem hz.1.2⟩, a1⟩,
    by rwa [sub_eq_zero.1 (orbit_closure_of_bot.le hz.2.2)]⟩
  have k_leq_R_bound : spectral_gap_data (B := B₂) (𝔥, U) ((N + 2) ^ k) := ⟨theta_series_lie_algebra.counting_function_monotone_in_k h1 (((Nat.add_le_add_right (by exact_mod_cast nN) _).trans le_add_self).trans (hk N)),
    n₂, ((triple_product_of_t_minus_one_is_zero.trans (by gcongr)).trans le_self_add).trans (hk N), u4⟩
  obtain ⟨γ₂, i₂, -, e1⟩ := (a.l.pair_product_compat g r g r).2.1 γ₁ γ i₁ i
  have e2 : ∀ w ∈ B.X r, map_submodule_by_linear γ₂ (pair_height_add e δ₁ δ) (pair_element e s w) = pair_element e (map_submodule_by_linear γ₁ δ₁ s) (map_submodule_by_linear γ δ w) := fun w h =>
    Prod.ext (e1 _ hs.1 _ h.1) (action_pair_decompose _ _ _ _)
  obtain ⟨_, -, -, -, t⟩ := (trace_nonneg_from_posdef _ (r + r) B₂).1 γ₂ i₂ _ ((mem_special_subset_iff_pair q x.lv dvd_rfl _).2 ⟨_, d₁, _, d, rfl⟩)
  obtain ⟨l, -, -, t1, t2⟩ := t (𝔥, U)
  have L := (l1 _ (r + r) B₂).2
  obtain ⟨n1, shift_two⟩ := (L _ _).1 bound_iterated
  obtain ⟨-, sum_bounded_by_next_growth, opaque_implication_3, -⟩ := t2 _ n1
  refine ⟨l, e2 z integer_matrix_one ▸ sum_bounded_by_next_growth bound_iterated, t1 _ k_leq_R_bound, fun w h u => ?_⟩
  have w_of_EE_identity := (transport_preserves_fiber_and_metric trace_nonneg_from_posdef l1 witt_trunc_lift (theta_series_lie_algebra.units_inv a.l i) (inv_mem d) h).1
  have w_of_WEx_identity := inverse_cancels a (theta_series_lie_algebra.units_inv a.l i) δ⁻¹ h
  rw [inv_inv, inv_inv] at w_of_WEx_identity
  obtain ⟨v, v1, v2⟩ := opaque_implication_3.ge ((((L _ _).1 (sum_bounded_by_next_growth bound_iterated)).2 _).2 u)
  have v3 := congrArg (map_submodule_by_linear γ₂⁻¹ (pair_height_add e δ₁ δ)⁻¹) v2
  rw [inverse_cancels a i₂ _ (((L _ _).2 n1).2.1 v1), ← w_of_WEx_identity, ← e2 _ w_of_EE_identity, inverse_cancels a i₂ _ ⟨((a.l.pair_product_compat g r g r).1 _ _).1.2 ⟨hs.1, w_of_EE_identity.1⟩,
    (product_domain_iff q _ _).2 ⟨hs.2, w_of_EE_identity.2⟩⟩] at v3
  obtain ⟨bound_g_by_beta_J, height_one_spectrum_at_five⟩ := (double_submodule_via_product 𝔥 s _).1 (v3 ▸ (shift_two v).1 v1)
  obtain ⟨T, v6, colon_bound_2⟩ := (h2 _ hs.1 _ w_of_EE_identity.1).1 bound_g_by_beta_J
  refine (transport_preserves_fiber_and_metric trace_nonneg_from_posdef l1 witt_trunc_lift i d integer_matrix_one).2.1.le ⟨_, total_scale.ge ⟨⟨w_of_EE_identity.1, ?_⟩, analytic_zeta_polynomial_dependence_result _ height_one_spectrum_at_five⟩, w_of_WEx_identity⟩
  simpa [combined_lie_algebra] using sub_mem (a3 _ (theta_series_lie_algebra.y_in _ hs.1) T v6.1 colon_bound_2).2 (theta_series_lie_algebra.orthogonal_antitone le_sup_right v6.2)
end automorphic_transfer_framework.J
