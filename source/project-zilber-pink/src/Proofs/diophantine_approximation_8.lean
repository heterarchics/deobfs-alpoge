import Proofs.diophantine_approximation_props
import Proofs.neighborhood_counting_approximation
import Proofs.poly_separation_growth_bounds
import Proofs.bounded_approximation_existence
import Proofs.matrix_spectrum_degree_bound
import Proofs.sc_iterate_growth
import Proofs.annihilator_pairing_span
import Proofs.bounded_function_subalgebra

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.J
section
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.L augmented_filter_structure Matrix Polynomial
open almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure (vec_concat matrix_sum_linear_map pair_height_add action_pair_decompose mem_special_subset_iff_pair sumElimReindex_surjective sum_embedding_injective block_diag_add_function_class_preservation_and_block_diagonal_maps block_diag_int_cast product_domain_iff)
open almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result (mono lift_equiv)
open theta_series_lie_algebra (combine_integrals pair_well_formed fixes_low_vectors)
open fast_growing_bounds_algebraic.K (Sc count_in_set)
open fast_growing_bounds_algebraic.gl_scaling_invariance (apply_to_D)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def eigendecomposition_data (D : data_bundle_almost_complex_lattice_automorphic) (C : ℕ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.tag_of 3, ∀ U N, D.compatible_tau_lie U (multiplicative_action_instance γ y) → D.valuation_divisibility_property_bounded_integer_matrix_constructions U N → transfer_structure_congruence.bounded_rational_submodule U (C * N ^ 2)
theorem bounded_approximation_from_condition {D : data_bundle_almost_complex_lattice_automorphic} {b c : ℕ} (h : fast_growing_bounds_algebraic.uniform_bounded_approximation D b) (k : fast_growing_bounds_algebraic.lie_lattice_approximation_property D b c) : eigendecomposition_data D c := fun y m => (h y m).imp fun _ u =>
  ⟨u.1, fun U N o d => by
    obtain ⟨v, p⟩ := transfer_structure_congruence.existence_of_v_under_D d
    refine transfer_structure_congruence.bounded_approximation_properties.computable_pred_nat_le_computable_function_closure_5 p o fun i => Submodule.subset_span ⟨(p.2 _).1, _, rfl, fun j => ?_⟩
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact_mod_cast k U _ N v u.2 o p j i⟩
def approximation_height_bounds {E E₂ : data_bundle_almost_complex_lattice_automorphic} (e : Fin E.n ⊕ Fin E.n ≃ Fin E₂.n) (c : ℕ) : Prop := ∀ (N : ℕ) y y', sc_reaches_class E N y y' → ∃ G, E₂.good_sequence_properties G (vec_concat e y' y) ∧
  (∃ N' ≤ (N + 2) ^ c, E₂.valuation_divisibility_property_bounded_integer_matrix_constructions G N') ∧ ∀ w, E₂.good_sequence_properties G (vec_concat e y' w) → w ∈ E.shifted_set (E.minimal_sub_object y) y
theorem equivariant_approximation_existence (𝔰 : Sc) {E E₂ : data_bundle_almost_complex_lattice_automorphic} {e : Fin E.n ⊕ Fin E.n ≃ Fin E₂.n} (q : transfer_structure_congruence.is_product_embedding e) (x : full_theorem_hypotheses) {c a b : ℕ} (R : eigendecomposition_data E c) (ha : apply_to_D E a)
    (hb : apply_to_D E₂ b) (i_two_ge_one : fast_growing_bounds_algebraic.K.sc_reaches_class 𝔰 c 5) (inv_gamma_mul_eq_one : fast_growing_bounds_algebraic.K.sc_reaches_class 𝔰 a 5) (iterate_three_eq_compose : fast_growing_bounds_algebraic.K.sc_reaches_class 𝔰 b 5) : ∃ k, fast_growing_bounds_algebraic.K.sc_reaches_class 𝔰 k 12 ∧ approximation_height_bounds e k := by
  obtain ⟨k, iterate_four_eq_compose, hk⟩ : ∃ k, fast_growing_bounds_algebraic.K.sc_reaches_class 𝔰 k 12 ∧ ∀ N : ℕ, ((c * N ^ 2 + 2) ^ a + c * N ^ 2 + 2) ^ b ≤ (N + 2) ^ k :=
    ⟨((c * 2 ^ 2 + 2) ^ a + c * 2 ^ 2 + 2) ^ b, ⟨count_in_set 𝔰 _ _⟩, fun N => by
      have := (fast_growing_bounds_algebraic.equivariant_pair_congruence.int_poly_eval_abs_bound (((C c * .X ^ 2 + 2) ^ a + C c * .X ^ 2 + 2) ^ b) N).le
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at this
      exact this⟩
  refine ⟨k, iterate_four_eq_compose, ?_⟩
  rintro N y _ ⟨U, n, ⟨o, -⟩, hm, d, nN, η, hη, v, m, rfl⟩
  obtain ⟨γ, hγ, r⟩ := R y o.1
  have g := (((x.lv E 3).1 γ).1 hγ).1
  obtain ⟨o', t, -⟩ := bounded_lattice_approximation.transpose_2 x.lv x.action_preserves_subspace_and_rank g o
  have s1 := mono (Y := c * N ^ 2) (r _ n o' (bounded_lattice_approximation.map_preserves_dependence g d)) (by gcongr; exact_mod_cast nN)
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
variable {g r : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r}
theorem main_approximation_result_integrality_and_diophantine_approximation (𝔰 : Sc) (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (l1 : dimension_and_lattice_properties) (witt_trunc_lift : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲) (x : full_theorem_hypotheses) (trace_nonneg_from_posdef : local_contractibility) {B₂ : augmented_filter_structure (g + g)}
    {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : transfer_structure_congruence.is_product_embedding e) {E₂ : data_bundle_almost_complex_lattice_automorphic} {e₂ : Fin B.E.n ⊕ Fin B.E.n ≃ Fin E₂.n} {c c' N₀ : ℕ} (hc : approximation_height_bounds e₂ c)
    (iterated_power_tower_bounded_height_finiteness : diophantine_approximation_bounds_7.pair_reduction_property r B B B₂ e e₂ c') (snoc_extend : theta_series_lie_algebra.bounded_rational_submodule 𝔲 N₀) (i_two_ge_one : fast_growing_bounds_algebraic.K.sc_reaches_class 𝔰 c 12) (inv_gamma_mul_eq_one : fast_growing_bounds_algebraic.K.sc_reaches_class 𝔰 c' 3) (iterate_three_eq_compose : fast_growing_bounds_algebraic.K.sc_reaches_class 𝔰 N₀ 0) :
    ∃ k : ℕ, fast_growing_bounds_algebraic.K.sc_reaches_class 𝔰 k 17 ∧ ∀ (N : ℕ), ∀ s ∈ B.X r, ∀ p ∈ B.X r, theta_series_lie_algebra.height_bounds_and_theta_series_approximation.lie_algebra_approximation_property 𝔲 N s.1 p.1 → sc_reaches_class B.E N (B.shifted_value p) (B.shifted_value s) →
      ∀ z ∈ shifted_set (pair_well_formed g 𝔲, ⊥) p, ∀ γ₁ γ, fixes_low_vectors γ₁ → fixes_low_vectors γ → ∀ δ₁ ∈ B.D.tag_of 3, ∀ δ ∈ B.D.tag_of 3,
        exists_label_with_membership_condition e 𝔲 (map_submodule_by_linear γ₁ δ₁ s) ((N + 2) ^ k) (map_submodule_by_linear γ δ z) := by
  have property_N := theta_series_lie_algebra.lie_algebra_polynomial_separation.lie_algebra_double_extension (g := g) a.G a.l witt_trunc_lift snoc_extend g r
  obtain ⟨k, iterate_four_eq_compose, hk⟩ : ∃ k, fast_growing_bounds_algebraic.K.sc_reaches_class 𝔰 k 17 ∧ ∀ N : ℕ, ((N + 2) ^ c + 2) ^ c' + (N + N₀) ≤ (N + 2) ^ k :=
    ⟨((2 + 2) ^ c + 2) ^ c' + (2 + N₀), ⟨count_in_set 𝔰 _ _⟩, fun N => by
      simpa only [eval_add, eval_pow, eval_C, eval_X, eval_ofNat] using (fast_growing_bounds_algebraic.equivariant_pair_congruence.int_poly_eval_abs_bound (((.X + 2) ^ c + 2) ^ c' + (.X + C N₀)) N).le⟩
  refine ⟨k, iterate_four_eq_compose, ?_⟩
  rintro N s hs p hp ⟨𝔮, n, nN, a1, a2, a3⟩ alg_indep_tactic z hz γ₁ γ i₁ i δ₁ d₁ δ d
  obtain ⟨G, g1, ⟨n', g2, eta2_over_eta3_cubed⟩, analytic_zeta_polynomial_dependence_result⟩ := hc N _ _ alg_indep_tactic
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
end

open almost_complex_lattice_automorphic automorphic_transfer_framework.L augmented_filter_structure MvPolynomial
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open theta_series_lie_algebra (fixes_low_vectors hom_preserves_smul)
open theta_series_lie_algebra.N (eval_monomial_eq)
open approximation_growth_bounds (complex_structure_matrix definable_set_via_polynomials)
theorem homogeneous_composition_vanishing {α κ α' κ' : Type} {u : α' → MvPolynomial α ℂ} {w : κ' → MvPolynomial κ ℂ} {n k : ℕ} (hu : ∀ i, (u i).IsHomogeneous n)
    (hw : ∀ j, (w j).IsHomogeneous 1) {P : MvPolynomial (α' × κ') ℂ} (hP : P.IsHomogeneous k) : ∃ f : α × κ → MvPolynomial (α × κ) ℂ,
      (∀ c, (f c).IsHomogeneous ((n + 1) * k)) ∧ ∀ x y x' y', x ≠ 0 → y ≠ 0 → valid_params_probabilistic_independence_bounds (fun i => eval x (u i)) x' → valid_params_probabilistic_independence_bounds (fun j => eval y (w j)) y' →
        ((∀ c, eval (fun i => x i.1 * y i.2) (f c) = 0) ↔ eval (fun i => x' i.1 * y' i.2) P = 0) := by
  refine ⟨fun c => aeval (fun i => rename (·, c.2) (u i.1) * rename (Prod.mk c.1) (w i.2)) P,
    fun c => hP.aeval _ fun i => (hu _).rename_isHomogeneous.mul (hw _).rename_isHomogeneous, ?_⟩
  rintro x y _ _ x0 y0_in_domain_X ⟨s, s0, rfl⟩ ⟨t, t0, rfl⟩
  have e1 : ∀ c : α × κ, eval (fun i : α × κ => x i.1 * y i.2) (aeval (fun i => rename (·, c.2) (u i.1) * rename (Prod.mk c.1) (w i.2)) P) =
      (y c.2 ^ n * x c.1) ^ k * eval (fun i : α' × κ' => eval x (u i.1) * eval y (w i.2)) P := fun c => by
    rw [← hom_preserves_smul hP]
    refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · P) (funext fun i => ?_))
    change eval (fun i : α × κ => x i.1 * y i.2) _ = _
    rw [map_mul, eval_rename, eval_rename, show (fun i : α × κ => x i.1 * y i.2) ∘ (·, c.2) = y c.2 • x from funext fun _ => mul_comm _ _,
      show (fun i : α × κ => x i.1 * y i.2) ∘ Prod.mk c.1 = x c.1 • y from rfl, hom_preserves_smul (hu _), hom_preserves_smul (hw _), Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : eval (fun i : α' × κ' => (s • fun i => eval x (u i)) i.1 * (t • fun j => eval y (w j)) i.2) P =
      (s * t) ^ k * eval (fun i : α' × κ' => eval x (u i.1) * eval y (w i.2)) P := by
    rw [← hom_preserves_smul hP]
    exact congrArg (eval · P) (funext fun i => mul_mul_mul_comm s (eval x (u i.1)) t (eval y (w i.2)))
  obtain ⟨⟨i, evaluated_family_in_kernel⟩, j, yj⟩ := And.intro (Function.ne_iff.1 x0) (Function.ne_iff.1 y0_in_domain_X)
  rw [e2]
  simp only [e1]
  exact ⟨fun h => by rw [(mul_eq_zero.1 (h (i, j))).resolve_left (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ yj) evaluated_family_in_kernel)), mul_zero],
    fun h c => by rw [(mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (mul_ne_zero s0 t0)), mul_zero]⟩
variable {g r M : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r}
theorem period_determinant_power_identity (Y : theta_series_lie_algebra.B.growth_data_sorting_network_permutation_bounds) (hM : 0 < M) (h2 : 2 ∣ M) (D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) {n : ℕ} (d : ∀ i, (D.α i).degree = n) {γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)}
    (h : fixes_low_vectors γ) : ∃ u : Fin D.n → MvPolynomial (theta_series_lie_algebra.coefficient_sum_type g r M) ℂ, (∀ i, (u i).IsHomogeneous n) ∧
      ∀ T ∈ theta_series_lie_algebra.extended_siegel_domain g r, valid_params_probabilistic_independence_bounds (fun i => eval (theta_series_lie_algebra.co M T) (u i)) (D.θ (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T)) := by
  obtain ⟨π, m, H⟩ := Y.existence_permutation_phase_factor hM h2 h
  refine ⟨fun i => aeval (fun k => C (matrix_quadratic_form_bounds.ex (m (k.1, π.symm k.2) / (4 * M))) * X (k.1, π.symm k.2)) (monomial (D.α i) (1 : ℂ)),
    fun i => by simpa only [one_mul] using (isHomogeneous_monomial (1 : ℂ) (d i)).aeval _ fun k => isHomogeneous_C_mul_X _ _, fun T hT => ?_⟩
  obtain ⟨s, s0, e⟩ := H T hT
  refine ⟨s ^ n, pow_ne_zero _ s0, funext fun i => ?_⟩
  have e' : theta_series_lie_algebra.co M (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T) = s • fun k => eval (theta_series_lie_algebra.co M T) (C (matrix_quadratic_form_bounds.ex (m (k.1, π.symm k.2) / (4 * M))) * X (k.1, π.symm k.2)) :=
    funext fun k => by
      have := e (k.1, π.symm k.2)
      simp only [Equiv.apply_symm_apply] at this
      refine this.trans ?_
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, eval_C, eval_X, mul_assoc]
  rw [← theta_series_lie_algebra.lie_algebra_polynomial_separation.eval_monomial_eq_theta, e']
  exact (hom_preserves_smul (isHomogeneous_monomial (1 : ℂ) (d i)) _ _).trans (congrArg (s ^ n * ·) (eval₂Hom_bind₁ _ _ _ _).symm)
theorem existence_linear_forms_for_shifted_vanishing (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (h_algebra_closure_prop : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) {D : data_bundle_almost_complex_lattice_automorphic} {k m : ℕ} {θ : vec_2 D.n ℝ → Fin m → ℂ} (bs : galois_descent_framework.cartan_matrix_condition M k θ) {δ : gl_int D.n}
    (h : almost_complex_lattice_automorphic.preserves_structure D.L D.y₀ δ) : ∃ w : Fin m → MvPolynomial (Fin m) ℂ, (∀ j, (w j).IsHomogeneous 1) ∧
      ∀ y ∈ D.X, valid_params_probabilistic_independence_bounds (fun j => eval (θ y) (w j)) (θ (multiplicative_action_instance δ y)) := by
  choose w w_of_EE_identity w_of_WEx_identity using fun j => bs.2.2.2.2 1 (matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D δ k (θ · j)) (by rw [mul_one]; exact ((h_algebra_closure_prop D).2.2 δ k _ h).2.1 M (bs.2.2.1 j))
  refine ⟨w, w_of_EE_identity, fun y m => ⟨_, pow_ne_zero k (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.vector_x cn h m).1, funext fun j => ?_⟩⟩
  rw [Pi.smul_apply, smul_eq_mul, ← w_of_WEx_identity j y m, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, mul_div_cancel₀ _ (pow_ne_zero k (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.vector_x cn h m).1)]
theorem homogeneous_polynomial_separation (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x₀ : full_theorem_hypotheses) (trace_nonneg_from_posdef : local_contractibility) (l1 : dimension_and_lattice_properties) (h_algebra_closure_prop : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (hM : 0 < M) (h2 : 2 ∣ M) {𝒯} (graded_alg_hom_iterated : theta_series_lie_algebra.main_structural_conditions_theta_series_lie_algebra g r M 𝒯)
    (D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) {k₀ m R d : ℕ} {θ : vec_2 B.D.n ℝ → Fin m → ℂ} (bs : galois_descent_framework.cartan_matrix_condition M k₀ θ) (d1 : ∀ i, (D.α i).degree ≤ R) {V}
    (hV : definable_set_via_polynomials (B.X r) (slice_by_index D.θ θ) Set.univ R V) (d2 : 4 * M ≤ d) (d3 : (R + 1) * R ≤ d) (γ) (i : fixes_low_vectors γ) (δ) (j : δ ∈ B.D.tag_of 3)
    (Z : theta_series_lie_algebra.poly_degree_bound_structure g r M 𝔲) (D4_vec_mul_injective : ∀ i, (Z.β' i).degree = 4 * M) : ∃ (β : Type) (f : β → MvPolynomial (theta_series_lie_algebra.coefficient_sum_type g r M × Fin m) ℂ),
      (∀ k, complex_structure_matrix Set.univ d (f k)) ∧ ∀ z ∈ B.X r, (∀ k, eval (slice_by_index (theta_series_lie_algebra.co M) θ z) (f k) = 0) ↔ z ∈ map_submodule_by_linear γ δ '' V ∧ z.1 ∈ Z.Z := by
  obtain ⟨𝒢, h1, rfl⟩ := hV
  obtain ⟨n, n1, shift_two⟩ : ∃ n ≤ R, ∀ i, (D.α i).degree = n := by
    rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
    exacts [⟨0, R.zero_le, isEmptyElim⟩, ⟨_, d1 i, fun j => (D.hom j i).1⟩]
  choose k matrix_right_inverse matrix_left_inverse using fun P : 𝒢 => (h1 P.1 P.2).1
  obtain ⟨u, u1, double_submodule_via_product⟩ := period_determinant_power_identity (theta_series_lie_algebra.lie_algebra_polynomial_separation.lie_representation_data a.G a.l a.b) hM h2 D shift_two (theta_series_lie_algebra.units_inv a.l i)
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := existence_linear_forms_for_shifted_vanishing x₀.cone h_algebra_closure_prop bs (((x₀.lv B.D 3).1 _).1 (inv_mem j)).1
  choose f f1 f2 using fun P : 𝒢 => homogeneous_composition_vanishing u1 w_of_EE_identity (matrix_left_inverse P)
  have def_delta_weighted_term := fun n => (isHomogeneous_monomial (1 : ℂ) (Z.deg n)).sub (isHomogeneous_monomial 1 rfl)
  refine ⟨_, Sum.elim (fun c : 𝒢 × _ => f c.1 c.2) fun c : _ × Fin m => rename (·, c.2) (monomial (Z.β c.1) 1 - monomial (Z.β' c.1) 1),
    ?_, fun z h => ?_⟩
  · rintro (c | c)
    exacts [⟨⟨_, (Nat.mul_le_mul (Nat.succ_le_succ n1) (matrix_right_inverse c.1)).trans d3, f1 _ _⟩, fun _ => trivial⟩,
      ⟨⟨_, (D4_vec_mul_injective c.1).trans_le d2, (def_delta_weighted_term c.1).rename_isHomogeneous⟩, fun _ => trivial⟩]
  obtain ⟨hl_bound, hb, -⟩ := bs.1
  have e := inverse_cancels a (theta_series_lie_algebra.units_inv a.l i) δ⁻¹ h
  rw [inv_inv, inv_inv] at e
  have l_fixes_vector_c : ∀ P, (∀ c, eval (slice_by_index (theta_series_lie_algebra.co M) θ z) (f P c) = 0) ↔ eval (slice_by_index D.θ θ (map_submodule_by_linear γ⁻¹ δ⁻¹ z)) P.1 = 0 := fun P => f2 P _ _ _ _
    (let ⟨_, v⟩ := (graded_alg_hom_iterated.off _ h.1).2 none; Function.ne_iff.2 ⟨_, v⟩) (hb.model.ne _ h.2) (double_submodule_via_product _ h.1) (w_of_WEx_identity _ h.2)
  have h_self_of_nhds_2 : ∀ j, slice_by_index (theta_series_lie_algebra.co M) θ z ∘ (·, j) = θ z.2 j • theta_series_lie_algebra.co M z.1 := fun j => funext fun _ => mul_comm _ _
  obtain ⟨j₀, h_zero_set_cover⟩ := Function.ne_iff.1 (hb.model.ne _ h.2)
  refine Sum.forall.trans (and_congr (Prod.forall.trans ((forall_congr' l_fixes_vector_c).trans ⟨fun v => ⟨_, ⟨(transport_preserves_fiber_and_metric trace_nonneg_from_posdef l1 D.symm (theta_series_lie_algebra.units_inv a.l i)
    (inv_mem j) h).1, fun P c => v ⟨P, c⟩⟩, e⟩, ?_⟩)) ⟨fun v => ⟨h.1, funext fun n => ?_⟩, fun v c => ?_⟩)
  · rintro ⟨z', v, rfl⟩ P
    rw [inverse_cancels a i δ v.1]
    exact v.2 P.1 P.2
  · have := v (n, j₀)
    rw [Sum.elim_inr, eval_rename, h_self_of_nhds_2, hom_preserves_smul (def_delta_weighted_term _), map_sub, ← eval_monomial_eq, ← eval_monomial_eq] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ h_zero_set_cover))
  · rw [Sum.elim_inr, eval_rename, h_self_of_nhds_2, hom_preserves_smul (def_delta_weighted_term _), map_sub, ← eval_monomial_eq, ← eval_monomial_eq, v.2, sub_self, mul_zero]
end automorphic_transfer_framework.J
