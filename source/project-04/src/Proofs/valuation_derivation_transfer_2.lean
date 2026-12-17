import Proofs.valuation_submodule_constructions
import Proofs.integral_subalgebra_valuation
import Proofs.valuation_bound_lemmas

set_option autoImplicit false
namespace transcendence_main_conjectures.integral_element_degree_bounds.C
open IntermediateField Set derivation_approximation_framework transcendence_bounded_freeness.dual_pair_separation.J transcendence_main_conjectures.W transcendence_main_conjectures.dvr_valuation_independence.W
open reduction_valuation_roth (Over)

theorem block_to_move_alt (W_property_transfer : transcendence_main_conjectures.W.uniform_bounded_configuration) (tag_of : derivation_approximation_framework.uniform_bounded_property) {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {u : σ → K}
    {E : σ → Derivation k K K} (f : tangent_space_structure u E) {T : Finset K} (valuation_subring_integral : 0 ∉ T) {O : ValuationSubring K} (o : Over k O) :
    ∃ (A : Finset K) (β : K) (h : σ → K), (∀ b ∈ A, b ∈ O) ∧ valuation_triviality_structure k (T : Set K) A β h := by
  obtain ⟨c, -, hc⟩ := W_property_transfer
  have f' := reindex_preserves_structure_valuation_bound_lemmas f (Fintype.equivFin σ).symm
  obtain ⟨s, θ, a, b, d, e, g⟩ := subtype_structure_instance tag_of f' T
  obtain ⟨Ξ, -, -, color_branch_selection⟩ := hc s _ k K _ θ T ⟨a, f'.tb, b, d, e, valuation_subring_integral, fun t m => g t (by simpa using m)⟩
  obtain ⟨A, β, h, -, m, ⟨p, q, D, linear_combination_derivatives_root_height_bounds_3, r⟩⟩ := color_branch_selection O o
  exact ⟨A, β, h ∘ Fintype.equivFin σ, m, ⟨p.1, p.2.1, fun i => p.2.2 _⟩, fun O o m v t ht => q O o m v t (ht.imp_right fun x => range_comp_subset_range _ _ x),
    _, reindex_preserves_structure_valuation_bound_lemmas linear_combination_derivatives_root_height_bounds_3 _, fun i => r _⟩

theorem ring_hom_sum_decomposition (W_property_transfer : transcendence_main_conjectures.W.uniform_bounded_configuration) (algebraic_integral_closure_valuation_characterization : transcendence_main_conjectures.W.algebraic_integral_closure) (weierstrass_main_theorem : transcendence_main_conjectures.W.reduction_condition_transcendence_bounded_freeness) (instance_derivation : transcendence_main_conjectures.W.derivation_scaling_condition) (main_result_12 : transcendence_main_conjectures.valuation_discriminant_nonzero_bound) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (derivation_valuation_dichotomy : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (shift_deriv : derivation_approximation_framework.derivation_vanishing_on_adjoin_derivation_approximation_framework)
    (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (tag_of : derivation_approximation_framework.uniform_bounded_property) (log : derivation_approximation_framework.godel_class_exists) : transcendence_main_conjectures.C.local_ring_approximation_property := by
  intro k _ _ L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε w Δ _ lo cs f d p reduction_mod_W f' A μ g m m0 ⟨_, _, ⟨pi_pow_mem_A, D, linear_combination_derivatives_root_height_bounds_3, derivation_value_valuation_bound⟩, bounded_degree_galois_centralizer, only⟩ ⟨T, hT⟩ one gl_int_to_matrix_R
  obtain rfl : D = E := (lifted_char_poly_eval k L f.fg σ u f.tb).1.unique linear_combination_derivatives_root_height_bounds_3 f
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  have u0 := f.tb.1.ne_zero i
  have int : stabilized_up_to_n k A (u i ^ (m + 1) * g) := algebraic_integral_closure_valuation_characterization k L f.fg σ u D f A (valuation_integral_closure_2.W.algebraic_identity_TEPQ f.tb pi_pow_mem_A) _ fun U pa => by
    have alg_struct := fun a => (weierstrass_main_theorem k L f.fg σ A U (D a) pa).1 (subalgebra_of_integral_elements k A) (fun b => member_is_integral) (adjoin_integral_set_is_top f.tb pi_pow_mem_A)
    obtain ⟨theta_series_lie_algebra, t, j, dt, -⟩ := pa
    obtain ⟨o, -, ⟨π, q⟩, -⟩ := valuation_extension_property_instance k L f.fg σ U t j dt
    have eval_shifted := (main_result_12 k L f.fg σ u D f U u o.2 ⟨fun j => theta_series_lie_algebra _ (pi_pow_mem_A j), D, f, fun a => alg_struct a fun x hx => ⟨hx U o.2 theta_series_lie_algebra, derivation_value_valuation_bound a x hx⟩⟩).2.1
    simp only [valuation_of_unit_is_one_valuation_bound_lemmas f, map_one, one_pow, mul_one] at eval_shifted
    have a := valuation_bound_finite_family_g (gl_int_to_matrix_R U o π q)
    rcases ((U.valuation_le_one_iff _).2 (theta_series_lie_algebra _ (pi_pow_mem_A i))).eq_or_lt with e | l
    · rw [one U o theta_series_lie_algebra e, nat_sub_ceil_div_one, pow_zero, mul_one, eval_shifted] at a
      exact mul_mem (pow_mem (theta_series_lie_algebra _ (pi_pow_mem_A i)) _) ((U.valuation_le_one_iff _).1 a)
    · refine (U.valuation_le_one_iff _).1 (le_trans ?_ ((eval_shifted _ _ _).1 (valuation_bound_weakening q a)))
      rw [mul_comm, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul' le_rfl (pow_le_pow_left' (q.2.2 _ l) _)
  have nhds_eventually : Over k O := fun c => (cs c).1
  refine ⟨fun U n o => ?_, int O nhds_eventually bounded_degree_galois_centralizer, fun P o π q => ?_⟩
  · have pl : (∀ a ∈ A, a ∈ U) → cone_small_valuation D U 1 (u i)⁻¹ 1 := fun theta_series_lie_algebra => (valuation_log_sup lifted_char_poly_eval valuation_extension_property_instance derivation_valuation_dichotomy shift_deriv f o fun j => theta_series_lie_algebra _ (pi_pow_mem_A j)).resolve_right fun x => n (only U theta_series_lie_algebra x)
    refine ⟨fun π q => ?_, pl⟩
    rw [nat_succ_sub_ceil_div_succ]
    by_cases theta_series_lie_algebra : ∀ a ∈ A, a ∈ U
    · have := ((pl theta_series_lie_algebra).pow (m + 1)).smul (g' := u i ^ (m + 1) * g * π ^ m) (γ' := 1) (by
        rw [one_pow, mul_one, U.valuation_le_one_iff]
        exact mul_mem (int U o.2 theta_series_lie_algebra) (pow_mem ((U.valuation_le_one_iff _).1 q.2.1.le) _))
      rwa [mul_one, mul_comm, mul_assoc, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ u0)] at this
    · obtain ⟨a, x⟩ := not_forall.1 theta_series_lie_algebra
      obtain ⟨ha, x⟩ := Classical.not_imp.1 x
      exact valuation_bound_step_down_valuation_bound_lemmas q x (valuation_bound_finite_family (valuation_bound_weakening q (gl_int_to_matrix_R U o π q)) ⟨a, ha⟩)
  rw [nat_succ_sub_ceil_div_succ]
  obtain ⟨Q, hQ⟩ := comp φ P
  have over_k_q : Over k Q := fun c => (hQ _).2 ⟨(cs c).1, (cs c).2 ▸ o.2 c⟩
  have h_pi_in_p : π ∈ P := (P.valuation_le_one_iff _).1 q.2.1.le
  by_cases integral_closure_with_rationals : ∀ a ∈ A, a ∈ Q
  · refine valuation_bound_from_integral_elements f' (fun j => ?_) (mul_mem ((hQ _).1 (int Q over_k_q integral_closure_with_rationals)).2 (pow_mem h_pi_in_p _))
    obtain ⟨j, rfl⟩ := ε.surjective j
    exact (reduction_mod_W j).2 ▸ ((hQ _).1 (integral_closure_with_rationals _ (pi_pow_mem_A j.1))).2
  obtain ⟨a, x⟩ := not_forall.1 integral_closure_with_rationals
  obtain ⟨ha, x⟩ := Classical.not_imp.1 x
  classical
  obtain ⟨B, β, h, local_basis, norm_ratio_bound_special⟩ := block_to_move_alt W_property_transfer tag_of f (Finset.notMem_erase 0 T) over_k_q
  obtain ⟨D', paired_weight_bracket_h_e_op_o, -⟩ := norm_ratio_bound_special.shift_deriv
  have eisenstein_lambert_series := ((lifted_char_poly_eval k L f.fg σ h paired_weight_bracket_h_e_op_o.tb).2 u D f).1
  have H : stabilized_up_to_n k B (a * g * ((∏ j, h j) / wronskian_det_derivation_valuation_bounds_6 D h) ^ (m + 1)) := algebraic_integral_closure_valuation_characterization k L f.fg σ u D f B (valuation_integral_closure_2.W.algebraic_identity_TEPQ paired_weight_bracket_h_e_op_o.tb norm_ratio_bound_special.mem.2.2) _ fun U pa => by
    obtain ⟨c1, c2⟩ := (instance_derivation k L f.fg σ h D' paired_weight_bracket_h_e_op_o _ B β norm_ratio_bound_special).2 U pa
    obtain ⟨bounded_connected_decomposition, t, j, dt, -⟩ := pa
    obtain ⟨o, -, ⟨π, q⟩, -⟩ := valuation_extension_property_instance k L f.fg σ U t j dt
    rcases ((U.valuation_le_one_iff _).2 (bounded_connected_decomposition _ norm_ratio_bound_special.mem.1)).eq_or_lt with e | l
    · have b := valuation_bound_finite_family (gl_int_to_matrix_R U o π q) ⟨a, ha⟩
      rw [hT U o fun t m => ?_, nat_sub_ceil_div_one, pow_zero, mul_one, (main_result_12 k L f.fg σ u D f U h o.2 (c1 e)).2.1, one_mul, ← map_pow,
        ← valuation_integral_closure_2.W.monomial_weight (pow_ne_zero _ eisenstein_lambert_series)] at b
      · rw [div_pow, mul_div_left_comm]
        exact mul_mem (pow_mem (prod_mem fun j _ => bounded_connected_decomposition _ (norm_ratio_bound_special.mem.2.2 j)) _) b
      · by_cases z : t = 0
        · exact z ▸ U.zero_mem
        · exact (U.valuation_le_one_iff _).1 (norm_ratio_bound_special.unit U o.2 bounded_connected_decomposition e t (Or.inl (Finset.mem_erase.2 ⟨z, m⟩))).le
    · exact log_cubed_bound lifted_char_poly_eval valuation_extension_property_instance height_function_diameter_properties_from_analyticity f paired_weight_bracket_h_e_op_o dt (c2 l) fun π q => (mul_assoc a g _).symm ▸ valuation_bound_finite_family (valuation_bound_weakening q (gl_int_to_matrix_R U o π q)) ⟨a, ha⟩
  obtain ⟨h_exists_9, HP⟩ := (hQ _).1 (H Q over_k_q local_basis)
  obtain ⟨r, scaled_lambda, hr⟩ := modular_count_bound lifted_char_poly_eval valuation_extension_property_instance derivation_valuation_dichotomy shift_deriv log φ lo ε cs f d p reduction_mod_W f' (fun b => ((hQ _).1 (local_basis _ (norm_ratio_bound_special.mem.2.2 b))).1) paired_weight_bracket_h_e_op_o.tb.1.ne_zero
  refine valuation_bound_step_down_valuation_bound_lemmas q (a := φ ⟨a, bounded_degree_galois_centralizer a ha⟩) (fun y => x ((hQ a).2 ⟨_, y⟩)) ?_
  have := ((hr P π o q).pow (m + 1)).smul (γ' := 1) (by rw [one_pow, mul_one]; exact (P.valuation_le_one_iff _).2 HP)
  rw [mul_one, mul_pow, ← mul_assoc, ← map_pow, ← map_mul] at this
  rw [← mul_assoc, ← map_mul]
  convert this using 3
  have P0 : ∏ j, h j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => paired_weight_bracket_h_e_op_o.tb.1.ne_zero j
  refine Subtype.ext (show a * (u i ^ (m + 1) * g) = a * g * ((∏ j, h j) / wronskian_det_derivation_valuation_bounds_6 D h) ^ (m + 1) * (r : L) ^ (m + 1) from ?_)
  rw [scaled_lambda, mul_assoc _ _ (_ ^ _), ← mul_pow, mul_left_comm _ (u i), div_mul_div_cancel₀ eisenstein_lambert_series, div_self P0]
  ring

end transcendence_main_conjectures.integral_element_degree_bounds.C
