import Proofs.root_of_unity_valuation
import Proofs.integral_closure_valuation

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.valuation_gauss_sum_transcendence
open Matrix matrix_quadratic_form_bounds matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans complex_exponential_at_rational bounded_prime_ideal lift_zmod_equidistribution_approximation)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting)
variable {g r : ℕ}

lemma absolute_value_entry_bound {F Λ : Type} [Field F] (R : Subring F) [IsLocalRing R] {z : F} (z0 : z ≠ 0) (x : Λ → F)
    (key : ∀ V : ValuationSubring F, R ≤ V.toSubring → ∃ (m : Λ) (D : ℕ) (k : ℤ), 0 < D ∧
      (∀ m', V.valuation (x m') ≤ V.valuation (x m)) ∧ V.valuation (x m) ^ D = V.valuation z ^ k)
    {ι : Type} [Finite ι] [Nonempty ι] (O : ι → ValuationSubring F) (hO : ∀ i, R ≤ (O i).toSubring)
    (hz : ∀ i, (O i).valuation z < 1)
    (hR : ∀ m (D : ℕ) (k : ℤ), (∀ i, x m ^ D / z ^ k ∈ O i) → x m ^ D / z ^ k ∈ R) :
    ∃ (m : Λ) (D : ℕ) (k : ℤ), 0 < D ∧ ∃ f ∈ R, f⁻¹ ∈ R ∧ f ≠ 0 ∧ f * z ^ k = x m ^ D := by
  have indicator_index : ∀ V : ValuationSubring F, 0 < V.valuation z := fun V => by simpa [zero_lt_iff] using z0
  choose m D k zero_pos_def top eq using fun i => key (O i) (hO i)
  obtain ⟨j, hj⟩ := Finite.exists_min fun i => (k i : ℚ) / D i
  have mem : ∀ m', x m' ^ D j / z ^ k j ∈ R := fun m' => hR _ _ _ fun i => by
    have := hj i
    rw [div_le_div_iff₀ (by exact_mod_cast zero_pos_def j) (by exact_mod_cast zero_pos_def i)] at this
    have le : k j * D i ≤ k i * D j := by exact_mod_cast this
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow, map_zpow₀, div_le_one₀ (zpow_pos (indicator_index _) _)]
    refine (pow_le_pow_left₀ zero_le' (top i m') _).trans
      ((pow_le_pow_iff_left₀ zero_le' zero_le' (zero_pos_def i).ne').1 ?_)
    rw [pow_right_comm, eq, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul]
    exact zpow_le_zpow_right_of_le_one₀ (indicator_index _) (hz i).le le
  obtain ⟨V, hV, h_subring_refinement, hl⟩ := valuation_subring_refinement R (O j) (hO j)
  obtain ⟨m', D', k', D1, top', eq'⟩ := key V hV
  have e1 : (O j).valuation (x m') = (O j).valuation (x (m j)) := le_antisymm (top j m') (valuation_order_preserving_valuation_gauss_sum_transcendence h_subring_refinement (top' _))
  have e2 : (O j).valuation (x m') ^ D' = (O j).valuation z ^ k' := by
    rw [← map_pow, ← map_zpow₀] at eq' ⊢
    exact le_antisymm (valuation_order_preserving_valuation_gauss_sum_transcendence h_subring_refinement eq'.le) (valuation_order_preserving_valuation_gauss_sum_transcendence h_subring_refinement eq'.ge)
  have g_inverse_lipschitz : k' * D j = k j * D' := zpow_right_injective₀ (indicator_index _) (hz j).ne (by
    change (O j).valuation z ^ _ = (O j).valuation z ^ _
    rw [_root_.zpow_mul, _root_.zpow_mul, ← e2, ← eq, e1, zpow_natCast, zpow_natCast, pow_right_comm])
  have eventually_property_c_at_top : V.valuation (x m') ^ D j = V.valuation z ^ k j :=
    (pow_left_inj₀ zero_le' zero_le' D1.ne').1 (by
      rw [pow_right_comm, eq', ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, g_inverse_lipschitz])
  have bounded_height_and_index_main_implication : V.valuation (x m' ^ D j / z ^ k j) = 1 := by
    rw [map_div₀, map_pow, map_zpow₀, eventually_property_c_at_top, div_self (zpow_pos (indicator_index V) _).ne']
  refine ⟨m', D j, k j, zero_pos_def j, _, mem m', hl _ (mem m') ?_, fun c => ?_, div_mul_cancel₀ _ (zpow_ne_zero _ z0)⟩
  · rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, bounded_height_and_index_main_implication, inv_one]
  · rw [c, map_zero] at bounded_height_and_index_main_implication; exact zero_ne_one bounded_height_and_index_main_implication

theorem system_action_property (sys : theta_function_existence_statement) (act : special_element_action_statement) (transcendence_basis_implies_intermediate_field_generation : field_extension_bound_statement) (H : linear_recurrence_and_polynomial_bounds.base_case_congruence_lift) : valuation_transfer_property_height_bounds_and_theta_series_approximation := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C t T₁ T₂ S X Z T ξ ev N L e G 𝓗 w O D _ hL ok gt val_in_ring_of_int t0 v1 hw mm hO hz coefficient_true_branch ex
  have h := D.mod
  obtain ⟨κ, kappa_witness, hκ, v2, -, infinite_place_nat_eq_id⟩ := tag_of lw.1 v1
  obtain ⟨c, hs⟩ := transcendence_basis_implies_intermediate_field_generation g r M m n lw
  obtain ⟨-, hU, fd, -⟩ := hs 𝕃 I c₀ C t S X Z T ξ ev N G L D hL ok
  have h_zero_smul := hL.pos
  have common_zero_exists_for_analytic_family : w.valuation (((2 * N) ^ X ^ c : ℕ) : ℂ) = 1 := by
    rw [Nat.cast_pow, Nat.cast_mul, map_pow, map_mul, Nat.cast_ofNat, v2, infinite_place_nat_eq_id, one_mul, one_pow]
  have g_at_base : (2 * N) ^ X ^ c ≠ 0 := by have := h.pos; positivity
  have cast_vec_int_to_rat : ∀ {b y : 𝕃}, (2 * N) ^ X ^ c * b * y ∈ over_element_in_subring T → ((2 * N) ^ X ^ c : ℕ) * (b * y) ∈ over_element_in_subring T := fun hy => by
    rwa [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc]
  have x : ∀ i, ξ i ∈ PerfectoidData (G.K L T ξ) ev w := fun i => integer_multiple_in_integral_closure infinite_place_nat_eq_id (h.hs i).1
  have x_i_in_e : ∀ i, ξ i ∈ G.K L T ξ := fun i => IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨i, rfl⟩)))
  have e1 : ∀ a, bounded_strip_region L a → G.U L a ∈ G.K L T ξ := fun a b => IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨a, b, rfl⟩))
  have e2 : ∀ a, bounded_strip_region L a → G.U' L a ∈ G.K L T ξ := fun a b => IntermediateField.subset_adjoin _ _ (.inr ⟨a, b, rfl⟩)
  have root_group_element := xi_in_integral_closure_valuation_gauss_sum_transcendence h
  have diagonal_torus_element_root_group_frobenius := linear_recurrence_and_polynomial_bounds.mem_adjoin_of_mem_transcendence_valuation_bounds T 0
  rcases t with ⟨U, c₁⟩ | ⟨Z', a', c₁⟩
  · obtain ⟨γ, st, k, hk⟩ := ex rfl
    refine ⟨γ, st, ⟨k, hk⟩, mm γ st ⟨k, fun y hy => ?_⟩⟩
    have hy' := weight_invariant hy (weight_preserved_by_unit_action ((act g r M lw c₀ γ st.1 fun i j => dvd_trans (by norm_num) (st.2 i j)).2.1 L) y)
    have a1 := cast_vec_int_to_rat (hU y hy 0 (.inl rfl)).1
    have a2 := cast_vec_int_to_rat (hU _ hy' 0 (.inl rfl)).2
    rw [pow_zero, one_mul] at a1 a2
    have q_bracket_bound := mem_of_int_mul g_at_base a1
    have pm_identity := mem_of_int_mul g_at_base a2
    have bound_iterated := (gt.2 y hy).1
    have k_leq_R_bound := (gt.2 _ hy').2
    rw [linear_recurrence_and_polynomial_bounds.val_map_mul _ (pow_mem diagonal_torus_element_root_group_frobenius e) q_bracket_bound, linear_recurrence_and_polynomial_bounds.val_map_pow _ diagonal_torus_element_root_group_frobenius, mul_right_inj' (pow_ne_zero e t0)] at bound_iterated
    rw [linear_recurrence_and_polynomial_bounds.val_map_mul _ (pow_mem diagonal_torus_element_root_group_frobenius e) pm_identity, linear_recurrence_and_polynomial_bounds.val_map_pow _ diagonal_torus_element_root_group_frobenius, mul_right_inj' (pow_ne_zero e t0)] at k_leq_R_bound
    have := valuation_lt_one_transfer_valuation_gauss_sum_transcendence (generators_in_valuation_subring hO) coefficient_true_branch (sub_mem (integer_multiple_in_integral_closure common_zero_exists_for_analytic_family a1) (mul_mem (pow_mem (x _) k) (integer_multiple_in_integral_closure common_zero_exists_for_analytic_family a2)))
      (sub_mem (e1 y hy) (mul_mem (pow_mem (x_i_in_e _) k) (e2 _ hy'))) (sub_mem q_bracket_bound (mul_mem (pow_mem (root_group_element _) k) pm_identity)) (hk y hy)
    rwa [linear_recurrence_and_polynomial_bounds.val_map_sub _ q_bracket_bound (mul_mem (pow_mem (root_group_element _) k) pm_identity), linear_recurrence_and_polynomial_bounds.val_map_mul _ (pow_mem (root_group_element _) k) pm_identity,
      linear_recurrence_and_polynomial_bounds.val_map_pow _ (root_group_element _), h.eval_linear_map_equals_eval, bound_iterated, k_leq_R_bound] at this
  · obtain ⟨N', s, hs, coordinate_cell, hH, hq⟩ := mm
    refine ⟨N', s, hs, coordinate_cell, hH, fun a ha => ?_⟩
    obtain ⟨-, a0, -, -, psi_alpha, one_point_weighted_sum_probabilistic_independence_bounds, hρ, -⟩ := D.ty
    obtain ⟨Q, -, modular_e4⟩ := D.div
    obtain ⟨⟨-, hT, -, n0, -, rat⟩, ok⟩ := ok
    obtain ⟨root, witt_trunc_lift⟩ := ok L hL
    obtain ⟨S0, triangular_action_conditions⟩ := co_nonvanishing_power sys h_zero_smul.ne' hT n0
    have S1 : theta_function_properties_trace_identities_and_valuation_bounds (2 * L) (G.ζ L) (G.U' L) := theta_function_properties_trace_identities_and_valuation_bounds.preimage_2 G.j G.j.injective (by
      simpa only [root, fun a => (witt_trunc_lift a).2] using S0)
    have height_bound_implications : nondegenerate_shift (2 * L) (G.U' L) := fun a => (triangular_action_conditions a).imp fun m hm c => hm (by rw [← (witt_trunc_lift _).2, c, map_zero])
    have low_level_map_evaluation_maps_and_complement_decomposition_3 : ξ I.z ≠ 0 := fun c => D.ne (by rw [← h.eval_linear_map_equals_eval, c, linear_recurrence_and_polynomial_bounds.val_phi_zero])
    have block_matrix_assembly : bounded_strip_region L ((4 : ℤ) • a) := ⟨a, ha, fun j => rfl⟩
    have holomorphic_deriv_fn : ∀ η, bounded_strip_region L ((4 : ℤ) • a + (2 * L : ℤ) • p_is_unit η) := fun η =>
      weight_invariant block_matrix_assembly (by rw [map_add, map_smul wt (2 * L : ℤ), torsion2_of_inl_zero, smul_zero, add_zero])
    obtain ⟨o, μ, hμ, weight_shift_formula_graded_module_commutators⟩ := characterization_of_trace_identities_and_valuation_bounds.1 block_matrix_assembly
    have := integral_closure_is_local_ring (E := G.K L T ξ) h hw
    have key : ∀ V : ValuationSubring 𝕃, PerfectoidData (G.K L T ξ) ev w ⊓ (G.K L T ξ).toSubring ≤ V.toSubring →
        ∃ (η : lie_algebra_basis_structure g) (D : ℕ) (k : ℤ), 0 < D ∧ (∀ η', V.valuation (G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • p_is_unit η')) ≤
          V.valuation (G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • p_is_unit η))) ∧
          V.valuation (G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • p_is_unit η)) ^ D = V.valuation (ξ I.z) ^ k := fun V hV => by
      obtain ⟨ψ, t⟩ := S1.witt_vector_twist V.valuation height_bound_implications (by omega) (valuation_unit_in_ring V (ofNat_mem V 2)
        (hV ⟨integer_multiple_in_integral_closure (k := 2) (by simpa using v2) (by simpa using one_mem (over_element_in_subring T)), (G.K L T ξ).inv_mem (ofNat_mem _ 2)⟩)
        (mul_inv_cancel₀ two_ne_zero))
      have base : ∀ o c, ∃ n : ℤ, ψ ((L : ℤ) • p_is_unit c + (L : ℤ) • (4 : ℤ) • -embed_torsion g (indicator_index o)) ^ a' (none, c₁) =
          V.valuation (ξ I.z) ^ n := fun o c => by
        obtain ⟨η, hη⟩ := t.ex ((L : ℤ) • p_is_unit c + (L : ℤ) • (4 : ℤ) • -embed_torsion g (indicator_index o))
        obtain ⟨c', k, kappa_injective, hk⟩ := co_power_equality_L sys hT n0 hκ h_zero_smul.ne' kappa_witness o (c + (2 : ℤ) • η)
        have eq : V.valuation (G.U' L ((L : ℤ) • p_is_unit (c + (2 : ℤ) • η) + (L : ℤ) • (4 : ℤ) • -embed_torsion g (indicator_index o))) =
            V.valuation (ξ (I.u (o, c'))) := valuation_equal_powers _ kappa_injective (G.j.injective (by
          rw [map_pow, map_pow, (witt_trunc_lift _).2, hk, ← psi_alpha]; exact congrArg (· ^ k) (rat _).2.symm))
        rw [show (L : ℤ) • p_is_unit c + (L : ℤ) • (4 : ℤ) • -embed_torsion g (indicator_index o) + (2 * L : ℤ) • p_is_unit η =
          (L : ℤ) • p_is_unit (c + (2 : ℤ) • η) + (L : ℤ) • (4 : ℤ) • -embed_torsion g (indicator_index o) by (try simp only [inclusion_additive, embedding_preserves_subtraction_trace_identities_and_valuation_bounds, embedding_preserves_negation, inclusion_smul, embedding_preserves_zero_trace_identities_and_valuation_bounds]) <;> module, eq] at hη
        have nz : (o, c') ∉ Z' := fun m => t.ne _ (by rw [← hη, one_point_weighted_sum_probabilistic_independence_bounds _ m, map_zero])
        refine ⟨a' (o, c'), ?_⟩
        rw [← hη, ← map_pow, (hρ _ nz).1, map_mul, map_pow,
          valuation_unit_in_ring V (hV ⟨x _, x_i_in_e _⟩) (hV ⟨x _, x_i_in_e _⟩) (hρ _ nz).2, mul_one, zpow_natCast]
      obtain ⟨D', zero_pos_def, hD⟩ := t.matrix_image (by exact_mod_cast hL) (by omega) ((4 : ℤ) • -embed_torsion g (indicator_index o))
        ((Valuation.ne_zero_iff _).2 low_level_map_evaluation_maps_and_complement_decomposition_3) _ fun c => ⟨by
          simpa only [map_none_is_zero, neg_zero, smul_zero, add_zero] using base none c, base o c⟩
      obtain ⟨k, hk⟩ := hD (pp ((4 : ℤ) • a)) (-μ) (by rwa [abs_neg])
      rw [t.congr (b := (4 : ℤ) • a)
        (by simp only [map_add, map_smul, map_neg, proj_free_of_inl, proj_free_of_embed_zero, neg_zero, smul_zero, add_zero])
        (by rw [weight_shift_formula_graded_module_commutators]; simp only [map_add, map_smul, map_neg, torsion2_of_inl_zero, torsion2_of_embed_id]; module)] at hk
      obtain ⟨η, hη⟩ := t.ex ((4 : ℤ) • a)
      exact ⟨η, _, k, Nat.mul_pos zero_pos_def a0, fun η' => (t.le _ η').trans hη.ge, by rw [hη, hk]⟩
    let ι := {φ : G.K L T ξ →ₐ[kernel_sub T] 𝕃 // ∃ σ : 𝕃 ≃ₐ[kernel_sub T] 𝕃, lift_zmod_equidistribution_approximation (G.K L T ξ) σ = φ ∧ O.valuation (σ (ξ I.z)) < 1 ∧
      bounded_prime_ideal T (G.K L T ξ) ev w (number_theoretic_transfer.filter_add_step O σ)}
    choose σ s1 s2 cancellation_mod_three using fun i : ι => i.2
    have : Nonempty ι := ⟨⟨_, 1, rfl, hz, coefficient_true_branch⟩⟩
    obtain ⟨η, D', k, zero_pos_def, f, f1, f2, f_i_nonzero, eval_shifted⟩ := absolute_value_entry_bound _ low_level_map_evaluation_maps_and_complement_decomposition_3 _ key (fun i : ι => number_theoretic_transfer.filter_add_step O (σ i))
      (fun i => le_trans inf_le_left (integral_closure_le_valuation_subring (generators_in_mapped_valuation_subring hO _) (cancellation_mod_three i))) (fun i => (valuation_lt_one_comap_iff O _ _).2 (s2 i)) fun η D k hi => by
        have lift_to_zmod_p_pow := (G.K L T ξ).div_mem (pow_mem (e2 _ (holomorphic_deriv_fn η)) D) (zpow_mem (x_i_in_e I.z) k)
        have u1 : T 0 ^ X ^ c * G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • p_is_unit η) ∈ PerfectoidData (G.K L T ξ) ev w :=
          integer_multiple_in_integral_closure common_zero_exists_for_analytic_family (cast_vec_int_to_rat (hU _ (holomorphic_deriv_fn η) _ (.inr le_rfl)).2)
        obtain ⟨j, hj⟩ : ∃ j : ℕ, T 0 ^ j / ξ I.z ^ k ∈ PerfectoidData (G.K L T ξ) ev w := by
          obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
          · refine ⟨j, ?_⟩
            rw [zpow_natCast, ← div_pow, div_eq_of_eq_mul low_level_map_evaluation_maps_and_complement_decomposition_3 (modular_e4.trans (mul_comm _ _))]
            exact pow_mem (linear_recurrence_and_polynomial_bounds.aeval_in_subfield _ x Q) j
          · refine ⟨0, ?_⟩
            rw [_root_.zpow_neg, zpow_natCast, pow_zero, div_inv_eq_mul, one_mul]; exact pow_mem (x _) j
        refine ⟨root_in_subring_closure_with_valuation H h hw hO lift_to_zmod_p_pow (k := X ^ c * D + j) ?_ fun ρ t => ?_, lift_to_zmod_p_pow⟩
        · have := mul_mem (pow_mem u1 D) hj
          rw [mul_pow, ← pow_mul] at this
          rw [pow_add]; convert this using 1; ring
        · have le := integral_closure_le_valuation_subring (generators_in_mapped_valuation_subring hO ρ) t
          rcases (((number_theoretic_transfer.filter_add_step O ρ).valuation_le_one_iff _).2 (le (x I.z))).eq_or_lt with c | c
          · obtain ⟨η', D', k', D1, top, eq⟩ := key _ (le_trans inf_le_left le)
            rw [c, _root_.one_zpow, pow_eq_one_iff_of_nonneg zero_le' D1.ne'] at eq
            refine ((number_theoretic_transfer.filter_add_step O ρ).valuation_le_one_iff _).1 ?_
            rw [map_div₀, map_zpow₀, c, _root_.one_zpow, div_one, map_pow]
            exact pow_le_one' ((top η).trans eq.le) D
          · have c' := (valuation_lt_one_comap_iff O _ _).1 c
            have e := DFunLike.congr_fun (s1 ⟨_, ρ, rfl, c', t⟩) ⟨_, lift_to_zmod_p_pow⟩
            exact (congrArg (· ∈ O) e).mp (hi ⟨_, ρ, rfl, c', t⟩)
    have le := integral_closure_le_valuation_subring (generators_in_valuation_subring hO) coefficient_true_branch
    refine ⟨η, D', k, ⟨zero_pos_def, ?_⟩, hq a η D' k ha ⟨zero_pos_def, ?_⟩⟩
    · rw [← map_pow, ← eval_shifted, map_mul, map_zpow₀, valuation_unit_in_ring O (le f1.1) (le f2.1) (mul_inv_cancel₀ f_i_nonzero), one_mul]
    · obtain ⟨i, j, rfl⟩ : ∃ i j : ℕ, k = i - j := ⟨k.toNat, (-k).toNat, (Int.toNat_sub_toNat_neg k).symm⟩
      have rho_image_in_adjoin := mul_mem (pow_mem (val_in_ring_of_int _ (holomorphic_deriv_fn η)).2 D') (pow_mem (root_group_element I.z) j)
      have rho_image_in_ball := mul_mem (pow_mem (pow_mem diagonal_torus_element_root_group_frobenius e) D') (pow_mem (root_group_element I.z) i)
      have e' : f * ((T 0 ^ e) ^ D' * ξ I.z ^ i) =
          (T 0 ^ e * G.U' L ((4 : ℤ) • a + (2 * L : ℤ) • p_is_unit η)) ^ D' * ξ I.z ^ j := by
        rw [mul_pow, ← eval_shifted, zpow_sub₀ low_level_map_evaluation_maps_and_complement_decomposition_3, zpow_natCast, zpow_natCast]; field_simp
      have := le_antisymm (valuation_inequality_from_factorization h hw f1.1 rho_image_in_adjoin rho_image_in_ball e') (valuation_inequality_from_factorization h hw f2.1 rho_image_in_ball rho_image_in_adjoin (by rw [← e', inv_mul_cancel_left₀ f_i_nonzero]))
      rw [linear_recurrence_and_polynomial_bounds.val_map_mul _ (pow_mem (val_in_ring_of_int _ (holomorphic_deriv_fn η)).2 D') (pow_mem (root_group_element I.z) j),
        linear_recurrence_and_polynomial_bounds.val_map_mul _ (pow_mem (pow_mem diagonal_torus_element_root_group_frobenius e) D') (pow_mem (root_group_element I.z) i), linear_recurrence_and_polynomial_bounds.val_map_pow _ (val_in_ring_of_int _ (holomorphic_deriv_fn η)).2,
        linear_recurrence_and_polynomial_bounds.val_map_pow _ (pow_mem diagonal_torus_element_root_group_frobenius e), linear_recurrence_and_polynomial_bounds.val_map_pow _ diagonal_torus_element_root_group_frobenius, linear_recurrence_and_polynomial_bounds.val_map_pow _ (root_group_element _), linear_recurrence_and_polynomial_bounds.val_map_pow _ (root_group_element _), h.eval_linear_map_equals_eval,
        (gt.2 _ (holomorphic_deriv_fn η)).2, mul_pow, mul_assoc, map_mul, map_mul w.valuation (_ ^ D') (_ ^ i),
        mul_right_inj' ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ (pow_ne_zero _ t0))), map_mul, map_pow, map_pow,
        map_pow] at this
      have s0 := (Valuation.ne_zero_iff w.valuation).2 D.ne
      rw [zpow_sub₀ s0, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ s0), this]

end theta_series_lie_algebra.valuation_gauss_sum_transcendence
