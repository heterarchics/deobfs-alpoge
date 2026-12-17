import Proofs.homogeneous_ideal_approximation
import Proofs.nonvanishing_integrability
import Proofs.cone_pullback_descent

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.iterate_growth_properties
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix almost_complex_lattice_automorphic.smoothness_elimination_density.K almost_complex_lattice_automorphic.descent_approximation_framework.filtered_ring_approximation Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open W (integrality_conditions_main over_morphism_component_properties embedding_data_automorphic_transfer_framework)
section
variable {κ κ' : Type} {a a' a'' : κ → ℂ} {b b' c c' : κ' → ℂ}
theorem embed_to_r_vector : valid_params_probabilistic_independence_bounds a a' → valid_params_probabilistic_independence_bounds a' a := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem scaled_y0 : valid_params_probabilistic_independence_bounds a a' → valid_params_probabilistic_independence_bounds a' a'' → valid_params_probabilistic_independence_bounds a a'' := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ => ⟨t * s, mul_ne_zero h' h, by rw [e', e, smul_smul]⟩
theorem sum_of_coefficients (h : valid_params_probabilistic_independence_bounds a a') (n : a ≠ 0) : a' ≠ 0 := let ⟨_, h, e⟩ := h; e ▸ smul_ne_zero h n
theorem rel_from_commuting_products (n : a ≠ 0) (n' : a' ≠ 0) (h : ∀ i j, a i * a' j = a j * a' i) : valid_params_probabilistic_independence_bounds a a' := by
  obtain ⟨i, hi : a i ≠ 0⟩ := Function.ne_iff.1 n
  have e : a' = (a' i / a i) • a := funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]; linear_combination h i j
  exact ⟨_, fun z => n' (by rw [e, z, zero_smul]), e⟩
theorem rel_triple_componentwise (n : reindexed_product_function a b c ≠ 0) (h : valid_params_probabilistic_independence_bounds (reindexed_product_function a b c) (reindexed_product_function a' b' c')) : valid_params_probabilistic_independence_bounds a a' ∧ valid_params_probabilistic_independence_bounds b b' ∧ valid_params_probabilistic_independence_bounds c c' := by
  obtain ⟨⟨i, j, k⟩, u : a i * (b j * c k) ≠ 0⟩ := Function.ne_iff.1 n
  obtain ⟨t, t0, e⟩ := h
  replace e : ∀ i j k, a' i * (b' j * c' k) = t * (a i * (b j * c k)) := fun i j k => congrFun e (i, j, k)
  have v := (e i j k).trans_ne (mul_ne_zero t0 u)
  simp only [mul_ne_zero_iff] at u v
  obtain ⟨⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩, v1, v2, v3⟩ := And.intro u v
  refine ⟨⟨t * (b j * c k) / (b' j * c' k), by positivity, funext fun l => ?_⟩, ⟨t * (a i * c k) / (a' i * c' k), by positivity,
    funext fun l => ?_⟩, t * (a i * b j) / (a' i * b' j), by positivity, funext fun l => ?_⟩ <;>
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  exacts [by linear_combination e l j k, by linear_combination e i l k, by linear_combination e i j l]
variable [Fintype κ] [Fintype κ']
theorem trace_JAJA {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C) (h : ∀ i, ‖a i‖ * t ≤ C) : ‖a‖ * t ≤ C := by
  have e : ∀ x : ℝ, x * t = ‖t‖ * x := fun x => by rw [Real.norm_of_nonneg ht, mul_comm]
  rw [e, ← norm_smul]
  exact (pi_norm_le_iff_of_nonneg hC).2 fun i => (norm_smul t (a i)).trans_le (e _ ▸ h i)
theorem norm_triple_product_lower_bound : ‖a‖ * (‖b‖ * ‖c‖) ≤ ‖reindexed_product_function a b c‖ := by
  refine trace_JAJA (by positivity) (norm_nonneg _) fun i => ?_
  rw [mul_left_comm]
  refine trace_JAJA (by positivity) (norm_nonneg _) fun j => ?_
  rw [← mul_assoc, mul_comm]
  refine trace_JAJA (by positivity) (norm_nonneg _) fun k => le_of_eq_of_le ?_ (norm_le_pi_norm (reindexed_product_function a b c) (i, j, k))
  simp only [reindexed_product_function, norm_mul]; ring
theorem single_dot_product_factorization [DecidableEq κ'] (i : κ') : reindexed_product_function a (Pi.single i 1) (Pi.single i 1) ⬝ᵥ reindexed_product_function a' b c = (a ⬝ᵥ a') * (b i * c i) := by
  rw [dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => (Finset.sum_eq_single (i, i) (fun p _ h => ?_) (by simp)).trans (by simp [reindexed_product_function, mul_assoc])
  obtain h | h := not_and_or.1 (mt Prod.ext_iff.2 h) <;> simp [reindexed_product_function, Pi.single_eq_of_ne h]
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {x y : vec_2 D.n ℝ} {α : sq_matrix D.n ℚ} {M M' w w' r Δ : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ}
theorem condition_divisibility (E : embedding_data_automorphic_transfer_framework D M w z Δ) (p : 0 < M') (d : M ∣ M') : schmidt_subspace_conditions D M' w z :=
  ⟨fun i => bound_monotone_in_modulus (E.theta_specialization i) d, fun k f h => descent_approximation_framework.cone_pullback_descent.bounded_ratio_by_degree_k (E.int M' k f p h)⟩
theorem condition_pointwise_triple {κ κ' : Type} [Fintype κ] [Fintype κ'] {a : vec_2 D.n ℝ → κ → ℂ} {b c : vec_2 D.n ℝ → κ' → ℂ} (p : 0 < w) (ha : schmidt_subspace_conditions D M w a)
    (hb : schmidt_subspace_conditions D M w' b) (hc : schmidt_subspace_conditions D M w' c) : schmidt_subspace_conditions D M (w + (w' + w')) fun x => reindexed_product_function (a x) (b x) (c x) := by
  refine ⟨fun i => bounded_fn_mul (ha.1 _) (bounded_fn_mul (hb.1 _) (hc.1 _)), fun k f h => ?_⟩
  obtain ⟨⟨C₁, h1⟩, ⟨C₂, h2⟩, C₃, h3⟩ := And.intro (ha.2 _ _ (power_of_bounded_function_q_submodule_and_formal_series h w)) (And.intro (hb.2 _ _ (power_of_bounded_function_q_submodule_and_formal_series h w')) (hc.2 _ _ (power_of_bounded_function_q_submodule_and_formal_series h w')))
  refine ⟨|C₁| * (|C₂| * |C₃|) + 1, fun y hy => le_of_pow_le_pow_left₀ (n := w + (w' + w')) (by omega) (by positivity) ?_⟩
  have u : ∀ {s C t : ℝ}, s ≤ C * t → 0 ≤ t → s ≤ |C| * t := fun h t => h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) t)
  have matrix_right_inverse := u (h1 y hy) (by positivity)
  have matrix_left_inverse := u (h2 y hy) (by positivity)
  have unit_shift_lemma := u (h3 y hy) (by positivity)
  rw [norm_pow] at matrix_right_inverse matrix_left_inverse unit_shift_lemma
  rw [mul_pow, ← pow_mul, mul_comm k, pow_add ‖f y‖, pow_add ‖f y‖]
  generalize (w + (w' + w')) * k = n at matrix_right_inverse matrix_left_inverse unit_shift_lemma
  calc _ ≤ |C₁| * ‖a y‖ ^ n * (|C₂| * ‖b y‖ ^ n * (|C₃| * ‖c y‖ ^ n)) := by gcongr
    _ = |C₁| * (|C₂| * |C₃|) * (‖a y‖ * (‖b y‖ * ‖c y‖)) ^ n := by ring
    _ ≤ _ := mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) (by omega)))
      (pow_le_pow_left₀ (by positivity) norm_triple_product_lower_bound n) (by positivity) (by positivity)
theorem eigenspace_fixed_point_trivial {V : Type} [AddCommGroup V] [Module ℂ V] {T : Module.End ℂ V} {p : ℂ → Prop} (h : ¬p 1) {u : V} (e : T u = u)
    (m : u ∈ ⨆ l, ⨆ _ : p l, T.eigenspace l) : u = 0 := by
  have l : (⨆ l, ⨆ _ : p l, T.eigenspace l) ≤ ⨆ l, ⨆ _ : l ≠ 1, T.eigenspace l := biSup_mono fun l a b => h (b ▸ a)
  exact Submodule.disjoint_def.1 (T.eigenspaces_iSupIndep 1) u (Module.End.mem_eigenspace_iff.2 (e.trans (one_smul _ _).symm)) (l m)
theorem projection_decomposition_identity {v : vec_2 D.n ℝ} (hy : y ∈ D.X) (vp : v ∈ D.pp y) : D.pm y *ᵥ unit_conjugate v = (2 : ℂ)⁻¹ • (Complex.I • unit_conjugate (ad D.L ℝ y *ᵥ v) + unit_conjugate v) := by
  have e : unit_conjugate (-v) = -unit_conjugate v := funext fun _ => Complex.ofReal_neg _
  rw [data_bundle_almost_complex_lattice_automorphic.pm, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ← mat_vec_mul_commutes_real_embedding, ← mat_vec_mul_commutes_real_embedding, ad_y_squared_neg_one hy vp, e, sub_neg_eq_add]
theorem equiv_fixed_point_identity (gp : matrix_determinant_diophantine_approximation.gl_n_over_l) (N : approx_pair_polynomial_approximation_bounds_2 D y α) (hy : y ∈ D.X) (hx : x ∈ D.X) (e : integrality_conditions_main α x = x) : x = y := by
  obtain ⟨g1, g2, eta2_over_eta3_cubed, O, π, -, p1, le⟩ := N
  obtain ⟨v, vp, ex, h⟩ := ((gp D).2.2.2.2 y hy).2.2.1 x hx
  replace h : map_to_real_x α *ᵥ v = v := h (map_to_real_x α) ((gp D).2.2.1 (map_to_real_x α) g2).1 e eta2_over_eta3_cubed
  have h2 : map_to_real_x α *ᵥ ad D.L ℝ y *ᵥ v = ad D.L ℝ y *ᵥ v := by
    rw [mulVec_mulVec, hom_equivariance_of_ad g1.1.2.2, show map_to_real_x α *ᵥ y = y from eta2_over_eta3_cubed, ← mulVec_mulVec, h]
  have m := le (LinearMap.mem_range_self _ (unit_conjugate v))
  rw [mulVecLin_apply, projection_decomposition_identity hy vp] at m
  generalize ad D.L ℝ y *ᵥ v = u at h2 m
  have k : ∀ a, map_to_real_x α *ᵥ a = a → (galois_descent_framework.le_pow_base_bound D α).mulVecLin (unit_conjugate a) = unit_conjugate a := fun a h => (mat_vec_mul_commutes_real_embedding (map_to_real_x α) a).symm.trans (congrArg unit_conjugate h)
  have z := eigenspace_fixed_point_trivial (fun a => p1.ne (a.symm.trans (map_one _))) (by rw [map_smul, map_add, map_smul, k u h2, k v h]) m
  have v0 : v = 0 := funext fun i => by
    have : Complex.I * (u i : ℂ) + (v i : ℂ) = 0 := congrFun ((smul_eq_zero.1 z).resolve_left (by norm_num)) i
    simpa using congrArg Complex.re this
  rw [ex, v0, ad_zero_simultaneous_diagonalization_lie, NormedSpace.exp_zero, one_mulVec]

theorem limit_continuity_hypotheses_hold : limit_continuity_hypotheses_chain := fun commutator_x gp eval_at_o directional_derivative_via_chart_jacobian_chart_auxiliary D M w r z z' Δ M₁ w₁ r₁ z₁ Δ₁ α y hy E E₁ N dvd_map dl smul_zero_is_zero => by
  classical
  obtain ⟨-, M0, d3, w_is_grade_zero, -⟩ := E₁.pos
  have combine_tori := condition_pointwise_triple w_is_grade_zero (condition_divisibility E₁ M0 dvd_rfl) (condition_divisibility E M0 dvd_map) dl
  obtain ⟨nz, -, coeff_matrix_eigenvector_relation⟩ := eval_at_o D M₁ _ _ _ M0 d3 (by omega) combine_tori
  obtain ⟨β, hβ⟩ := (commutator_x D).1
  obtain ⟨cd, c⟩ := smoothness_elimination_density.K.ex commutator_x hβ
  have m_divisible_by_three : ∀ {M}, 3 ∣ M → D.tag_of M ≤ D.tag_of 3 := fun d =>
    Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  refine ⟨combine_tori, fun p₁ p q_bracket_bound q => ?_⟩
  obtain ⟨a, a0, inverse_determinant_scalar⟩ := E₁.uniform_bound_product_norm y hy
  obtain ⟨i, hi : p i ≠ 0⟩ := Function.ne_iff.1 (sum_of_coefficients q (zeta_one_nonzero E hy))
  have n0 : 0 < ‖(a ⬝ᵥ p₁) * (p i * p i)‖ := norm_pos_iff.2 (mul_ne_zero (by
    obtain ⟨s, s0, rfl⟩ := q_bracket_bound
    rw [dotProduct_smul]; exact mul_ne_zero s0 a0) (mul_ne_zero hi hi))
  obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt n0 ‖reindexed_product_function p₁ p p‖
  obtain ⟨K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := inverse_determinant_scalar ε ε0
  have U : ∀ᶠ x in 𝓝 y, x ∈ D.X → ∀ γ ∈ D.tag_of 3, integrality_conditions_main α x = multiplicative_action_instance γ x → γ = 1 := ((continuous_id.prodMk
    (continuous_const.matrix_mulVec continuous_id : Continuous (integrality_conditions_main α))).tendsto' y (y, y) (Prod.ext rfl N.2.2.1)).eventually (directional_derivative_via_chart_jacobian_chart_auxiliary D y hy)
  have V := matrix_left_inverse.eventually_forall_of_forall_eventually (x₀ := (p₁, p)) (P := fun q x => x ∈ D.X → valid_params_probabilistic_independence_bounds (z₁ x) q.1 → ∃ γ ∈ D.tag_of M₁,
      multiplicative_action_instance γ x ∈ D.X → ∀ γ' ∈ D.tag_of 3, integrality_conditions_main α (multiplicative_action_instance γ x) = multiplicative_action_instance γ' (multiplicative_action_instance γ x) → γ' = 1) fun x hx => by
    by_cases h : valid_params_probabilistic_independence_bounds (z₁ x) p₁
    · obtain ⟨γ, g, e⟩ := E₁.sep x (matrix_right_inverse hx) y hy (scaled_y0 h (embed_to_r_vector q_bracket_bound))
      exact (((continuous_const.matrix_mulVec continuous_snd : Continuous fun t : _ × _ => multiplicative_action_instance γ t.2).tendsto' ((p₁, p), x) y e.symm).eventually U).mono
        fun t u _ _ => ⟨γ, g, u⟩
    · obtain ⟨j, l, ne⟩ : ∃ j l, z₁ x j * p₁ l - z₁ x l * p₁ j ≠ 0 := by_contra fun n =>
        h (rel_from_commuting_products (zeta_one_nonzero E₁ (matrix_right_inverse hx)) (sum_of_coefficients q_bracket_bound (zeta_one_nonzero E₁ hy)) fun j l => by_contra fun m => n ⟨j, l, sub_ne_zero.2 m⟩)
      have matrix_entry_bound_conjTranspose : ∀ j l, ContinuousWithinAt (fun t : ((Fin r₁ → ℂ) × (Fin r → ℂ)) × vec_2 D.n ℝ => z₁ t.2 j * t.1.1 l) {t | t.2 ∈ D.X} ((p₁, p), x) :=
        fun j l => ContinuousWithinAt.mul (f := fun t : _ × _ => z₁ t.2 j) (g := fun t : ((Fin r₁ → ℂ) × _) × _ => t.1.1 l)
          (ContinuousWithinAt.comp (g := fun x => z₁ x j) (f := Prod.snd) (x := ((p₁, p), x)) (c.matrix_content (E₁.theta_specialization j).1.1 x (matrix_right_inverse hx))
            continuousWithinAt_snd fun _ => id) (Continuous.continuousWithinAt (by fun_prop))
      refine (eventually_nhdsWithin_iff.1 (((matrix_entry_bound_conjTranspose j l).sub (matrix_entry_bound_conjTranspose l j)).tendsto.eventually_ne ne)).mono fun t u m ⟨s, _, e⟩ => (u m ?_).elim
      change z₁ t.2 j * t.1.1 l - z₁ t.2 l * t.1.1 j = 0
      rw [show t.1.1 = s • z₁ t.2 from e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  have W : ∀ᶠ t : (Fin r₁ → ℂ) × (Fin r → ℂ) in 𝓝 (p₁, p), ‖reindexed_product_function t.1 t.2 t.2‖ * ε < ‖(a ⬝ᵥ t.1) * (t.2 i * t.2 i)‖ :=
    (isOpen_lt (f := fun t : (Fin r₁ → ℂ) × (Fin r → ℂ) => ‖reindexed_product_function t.1 t.2 t.2‖ * ε) (g := fun t => ‖(a ⬝ᵥ t.1) * (t.2 i * t.2 i)‖)
      (by unfold reindexed_product_function; fun_prop) (by fun_prop)).mem_nhds hε
  filter_upwards [V, W] with t v u int_to_real_matrix_map
  obtain ⟨x, hx, pa⟩ := coeff_matrix_eigenvector_relation (reindexed_product_function a (Pi.single i 1) (Pi.single i 1)) _ ε K matrix_right_inverse matrix_left_inverse (fun x hx => by
    rw [single_dot_product_factorization, norm_mul, norm_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left norm_triple_product_lower_bound ε0.le)
    rw [← mul_assoc ε]
    gcongr
    exacts [unit_shift_lemma x hx, norm_le_pi_norm _ i, norm_le_pi_norm _ i]) int_to_real_matrix_map (by rwa [single_dot_product_factorization, mul_comm ε])
  obtain ⟨γ, g, v⟩ := v x hx (matrix_right_inverse hx) (rel_triple_componentwise (nz x (matrix_right_inverse hx)) pa).1
  have m := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.group_action_preserves_subset (gamma_in_level3_implies_L_property (m_divisible_by_three d3 g)) (matrix_right_inverse hx)
  have e : reindexed_product_function _ _ _ = D.twisted_determinant (γ.1.map Int.cast) x ^ _ • reindexed_product_function _ _ _ := funext fun o => (combine_tori.1 o).2 γ g x (matrix_right_inverse hx)
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := rel_triple_componentwise (nz _ m) (scaled_y0 (embed_to_r_vector ⟨_, fun h => nz _ m (by rw [e, h, zero_smul]), e⟩) pa)
  obtain ⟨γ', g', e'⟩ := E.sep _ m _ (N.1.1.2.2.2 _ m) (scaled_y0 k_leq_R_bound (embed_to_r_vector (scaled_y0 (smul_zero_is_zero _ m) card_le_two_pow_T)))
  have := equiv_fixed_point_identity gp N hy m (by rw [show integrality_conditions_main α _ = _ from e', v m γ' (m_divisible_by_three E.pos.2.2.1 g') e']; exact (congrArg (· *ᵥ _) gl_int_to_matrix_R_one).trans (one_mulVec _))
  exact this ▸ ⟨bound_iterated, k_leq_R_bound⟩

end fast_growing_bounds_algebraic.irreducible_triple_structure.iterate_growth_properties
