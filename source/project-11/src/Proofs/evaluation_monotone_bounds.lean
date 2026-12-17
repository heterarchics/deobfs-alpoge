import Proofs.tower_equidistribution_conjectures
import Proofs.graded_clifford_algebra_axioms

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula scale_params)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (alg_closure_zmod_p_unitary_approximation_setup sieve_parameter_conditions filtered_measure_data alg_hom_rename gen_set_at_j finset_sum_zf expression_node_count node_count_map_invariant)
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions (tree_node_tree_pullback_submodule computable_with_exp_bound filtration_submodule_graded_ideal_witt_constructions int_to_witt_vector weight_le_submodule_graded_ideal_witt_constructions_2 weight_lt_submodule_graded_ideal_witt_constructions_2 comap_submodule_graded_ideal_witt_constructions indicator_function_graded_ideal_witt_constructions ev mem_closed_sublevel_iff mem_open_sublevel_iff mem_open_superlevel_iff)

section Spaces
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem lower_bound_monotone_strict {ω : ι → ℝ} {γ γ' : ℝ} (h : γ < γ') :
    weight_le_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) ω γ ≤ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) ω γ' :=
  fun _ hQ => mem_open_sublevel_iff.2 fun a ha => lt_of_le_of_lt (mem_closed_sublevel_iff.1 hQ a ha) h

private theorem upper_bound_monotone {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) ω γ ≤ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) ω γ' :=
  fun _ hQ => mem_open_sublevel_iff.2 fun a ha => lt_of_lt_of_le (mem_open_sublevel_iff.1 hQ a ha) h

private theorem evaluation_antitone {y : module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_family p ι (alg_closure_zmod_p_unitary_approximation_setup p)} {ω : ι → ℝ} {θ θ' : ℝ}
    (h : θ' ≤ θ) :
    comap_submodule_graded_ideal_witt_constructions dep (alg_closure_zmod_p_unitary_approximation_setup p) y ω θ ≤ comap_submodule_graded_ideal_witt_constructions dep (alg_closure_zmod_p_unitary_approximation_setup p) y ω θ' :=
  fun _ hQ => mem_open_superlevel_iff.2 fun a ha => lt_of_le_of_lt h (mem_open_superlevel_iff.1 hQ a ha)

private theorem evaluation_mod_reduction {n : ℕ} (not_indep_x : ∀ l, dep l ≤ n) (z : ι → ℤ) :
    ev (alg_closure_zmod_p_unitary_approximation_setup p) dep (int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) fun l => (((z l : ZMod (p ^ n))).val : ℤ)) =
      ev (alg_closure_zmod_p_unitary_approximation_setup p) dep (int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) z) :=
  module_map_teichmuller.graded_ideal_witt_constructions.ev_witt_truncation_invariant fun l =>
    module_map_teichmuller.graded_ideal_witt_constructions.truncate_teichmuller_congr (G.cell_eval_decomposition.zmod_val_congruence_cell_eval_decomposition (not_indep_x l) _)

private theorem k_bound_le_filtration [DecidableEq ι] (N N' : ℝ) :
    ∀ x : boolean_formula (move_type ι (ι → ℤ)), map_to_submodule p dep N N' x ≤ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) 1 N'
  | .atom (.t _ _ _) => inf_le_right
  | .atom (.c _ _) => inf_le_right
  | .sup x _ => inf_le_left.trans (k_bound_le_filtration N N' x)
  | .inf x y => sup_le (k_bound_le_filtration N N' x) (k_bound_le_filtration N N' y)
end Spaces

section evaluation_continuity_factorization
variable {ι : Type}

private theorem transform_commutes_with_map_power_of_two_bounds {V V' : Type} (e : ℝ) (g : V → V') (w : V) (ws : List V)
    (T : Finset ι) (c : ℝ) :
    ((atom_with_mapped_list w ws T c).map (affine_interpolation_map e)).map (G.map_3 g) =
      atom_with_mapped_list (g w) (ws.map g) T ((1 - e) * c - e) := by
  induction ws with
  | nil => rfl
  | cons v ws ih =>
    simp only [atom_with_mapped_list, boolean_formula.supList, List.map_cons, List.foldr_cons] at ih ⊢
    exact congrArg (boolean_formula.sup _) ih

private theorem map_preserves_vanishing_power_of_two_bounds {V : Type} (e : ℝ) (g : V → ι → ℤ) {k : ℕ} {K : boolean_formula (move_type ι V)}
    (hK : K.holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol k)) : ((K.map (affine_interpolation_map e)).map (G.map_3 g)).holds_free_lattice_evaluation valid_params_structure := by
  have h : (K.map (affine_interpolation_map e)).holds_free_lattice_evaluation fun a => valid_params_structure (G.map_3 g a) :=
    boolean_formula.holds_free_lattice_evaluation.bind_2 (fun a ha => by
      cases a with
      | t z T θ => exact ha.1
      | c ω γ => exact ha.1) hK
  exact boolean_formula.holds_free_lattice_evaluation.bind_2 (fun _ ha => ha) h
end evaluation_continuity_factorization

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ}
  {X : G.is_norm_on_R2 dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)}

private theorem eval_eq_mapped_polynomial (d : filtered_measure_data ζ κ (alg_hom_rename dep) X) (Y : extends_concentration_data p W.M (alg_hom_rename dep) κ)
    (hY : Y.tomain_structure_unitary_approximation_setup = d.is_isometric_embedding_convex_comb) {s : scale_params} {P : sieve_parameter_conditions} {σ : ℝ} (kernel_nonzero : Nonempty (G.partition_block dep))
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {V : Type} (y : V → ι → ℤ)
    (x : boolean_formula (move_type ι V)) :
    G.eval_measure_bound s ζ X σ y x =
      (x.map (G.map_3 fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))).eval (extract_node_data Y.tomain_structure_unitary_approximation_setup P) := by
  unfold G.eval_measure_bound
  rw [boolean_formula.eval_bind_free_lattice_evaluation, boolean_formula.eval_map_determinant, hY]
  congr 1
  funext a
  cases a with
  | t z T θ => exact G.graded_clifford_algebra_axioms_hold.sS_t_eval d kernel_nonzero hA hN hΔ _ T θ
  | c ω γ => exact G.graded_clifford_algebra_axioms_hold.sS_c_eval d kernel_nonzero hA hN hΔ ω γ
end Prime

theorem final_conclusion : final_conclusion_power_of_two_bounds := by
  intro scale is_isometric_embedding_convex_comb submodule_pi_construction cells upper lower unit congruent_kernel_inclusion_trivial bound ι _ _ dep n c E kernel_nonzero not_indep_x hc hE
  obtain ⟨analytic_equiv_property_implication, exp_nilpotent_intertiner, top_val_eq, h_norm_bound⟩ := bound ι dep n c E (auxiliary_bound_param (c * n))
    (Fintype.card (tree_node_tree_pullback_submodule dep)) (error_bound_expression_power_of_two_bounds c n E) kernel_nonzero not_indep_x hc hE rfl rfl rfl
  set b : ℝ := (Fintype.card (tree_node_tree_pullback_submodule dep) : ℝ) with hb
  set a : ℝ := (auxiliary_bound_param (c * n) : ℝ) with ha
  set F : ℝ := (error_bound_expression_power_of_two_bounds c n E : ℝ) with hF
  have h_nonempty : Nonempty (G.partition_block dep) := ⟨⟨(kernel_nonzero.some, 0), (not_indep_x kernel_nonzero.some).1⟩⟩
  have hb1 : 1 ≤ Fintype.card (tree_node_tree_pullback_submodule dep) := Fintype.card_pos_iff.2 h_nonempty
  have h_eq_3 : (1 : ℝ) ≤ b := by rw [hb]; exact_mod_cast hb1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (not_indep_x kernel_nonzero.some).1.trans_le (not_indep_x kernel_nonzero.some).2
  have weight_decomp_proximity : (4 : ℝ) ≤ E := by exact_mod_cast hE
  set e : ℝ := 1 / (E : ℝ) with he
  have he0 : 0 < e := by positivity
  have h_component_weight_2 : e ≤ 1 / 4 := by rw [he]; exact one_div_le_one_div_of_le (by norm_num) weight_decomp_proximity
  have sorted_enumeration_tail : (E : ℝ) = 1 / e := by rw [he, one_div_one_div]
  have hna : 0 < (n : ℝ) * a := by positivity
  let s : scale_params := ⟨n * a, e / (2 * b), hna, by positivity⟩
  have hsN : s.N = e / (2 * b) / (n * a) := rfl
  have h_growth_bound_5 : b ≤ b ^ 3 := le_self_pow₀ h_eq_3 (by norm_num)
  have na_lower_bound : 3 ≤ (n : ℝ) * a := by nlinarith only [hn1, analytic_equiv_property_implication]
  have implies_euclidean_plane : (E : ℝ) ≤ (E : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have cubic_expression_nonneg : 0 ≤ b ^ 3 * ((n : ℝ) * a) * (E : ℝ) := by positivity
  have h_height_valuation : 5 * b ≤ F := by
    have pow_k_eq_16 : (16 : ℝ) ≤ (E : ℝ) ^ 2 := by nlinarith only [weight_decomp_proximity]
    have h1 := mul_le_mul na_lower_bound pow_k_eq_16 (by norm_num) hna.le
    have hx := mul_le_mul h_growth_bound_5 h1 (by norm_num) (by positivity)
    linarith only [hx, h_norm_bound, h_eq_3]
  have spectrum_map_composition_2 : 1 ≤ F := by linarith
  have h_bna_le_fe : 2 * b * (n * a) ≤ F * e := by
    rw [he, mul_one_div, le_div_iff₀ (by positivity)]
    have h_b_le_e :=
      mul_le_mul_of_nonneg_left (mul_le_mul h_growth_bound_5 implies_euclidean_plane (by positivity) (by positivity)) hna.le
    have h0 : 0 ≤ (n : ℝ) * a * (b * E) := by positivity
    linarith only [h_b_le_e, h0, h_norm_bound]
  refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
  · change (n : ℝ) * a ≤ F
    linarith only [h_bna_le_fe, mul_nonneg hna.le (by linarith : 0 ≤ 2 * b - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ F) (by linarith : 0 ≤ 1 - e)]
  · change e / (2 * b) ≤ 1
    rw [div_le_one (by positivity)]
    linarith
  · change e / (2 * b) / (n * a) ≤ 1
    rw [div_le_one hna, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul na_lower_bound h_eq_3 zero_le_one hna.le, h_component_weight_2]
  · change 1 ≤ F * (e / (2 * b) / (n * a))
    rw [← mul_div_assoc, ← mul_div_assoc, div_div, le_div_iff₀ (by positivity)]
    linarith
  intro p _ _ W ζ σ X V y k hk ex pair_AD_satisfies hσ hp
  have hσ' : ((k : ℝ) + 1) * F ^ 2 ≤ σ := by rw [hF]; exact_mod_cast hσ
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have sigma_2 : (k : ℝ) * F * F ≤ σ := by linarith only [hσ', sq_nonneg F]
  have h_le_hi : F ≤ k * F * F := by
    have := mul_le_mul from_membership (le_mul_of_one_le_left (by linarith) spectrum_map_composition_2 : F ≤ F * F) (by linarith)
      (by linarith)
    linarith only [this]
  have h_sigma_ge_five : 5 ≤ σ := by linarith only [h_le_hi, sigma_2, h_height_valuation, h_eq_3]
  have h_sigma_exists : 0 < σ := by linarith
  have h_vanishing_graded : 320 * b ^ 3 * n * a / e ^ 2 ≤ σ := by
    have e2_intertwining : e ^ 2 = 1 / (E : ℝ) ^ 2 := by rw [he, div_pow, one_pow]
    rw [e2_intertwining, div_div_eq_mul_div, div_one]
    linarith only [h_norm_bound, h_le_hi, sigma_2]
  have sizes : approximation_condition_weighted_triple_approximation (Fintype.card (tree_node_tree_pullback_submodule dep)) n a e σ :=
    ⟨hb1, (not_indep_x kernel_nonzero.some).1.trans_le (not_indep_x kernel_nonzero.some).2, ⟨he0, h_component_weight_2⟩, ⟨analytic_equiv_property_implication, exp_nilpotent_intertiner⟩, h_vanishing_graded⟩
  set P := corner_pair (Fintype.card (tree_node_tree_pullback_submodule dep)) n a e σ with hP
  obtain ⟨h80, -, -, -, -, -, -, h_k_g_snd⟩ := scale _ n a e σ P sizes rfl
  have h_p_ge_125 : (125 : ℝ) ≤ p := by
    have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) h_sigma_ge_five 3
    norm_num at h5
    linarith only [h5, hp]
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at h_p_ge_125
  have h_dep_le_n : ∀ l, dep l ≤ n := fun l => (not_indep_x l).2
  have lt : ∀ β : tree_node_tree_pullback_submodule dep, alg_hom_rename dep β < n := fun β => lt_of_lt_of_le β.2 (not_indep_x β.1.1).2
  obtain ⟨interleaved_element_construction⟩ := ex.blocks (alg_hom_rename dep) X lt pair_AD_satisfies
  let d : filtered_measure_data ζ (σ ^ 2) (alg_hom_rename dep) X := ⟨ex, lt, pair_AD_satisfies, interleaved_element_construction⟩
  obtain ⟨Y, hY⟩ := is_isometric_embedding_convex_comb p W n ζ (σ ^ 2) (tree_node_tree_pullback_submodule dep) (alg_hom_rename dep) X d
  obtain ⟨option_indexed_sequence, h_aeval_eq_submodule⟩ := d.existence_nonempty_structure_for_large_D hp2
  obtain ⟨D, ⟨wd⟩, hD⟩ :=
    (h_aeval_eq_submodule.and (submodule_pi_construction p (tree_node_tree_pullback_submodule dep) (alg_hom_rename dep) W.M (σ ^ 2) Y.tomain_structure_unitary_approximation_setup P option_indexed_sequence (1 / (4 * σ))
      (by positivity))).exists
  obtain ⟨M⟩ := hD (by rw [hY]; exact wd)
  obtain ⟨π, nonvanishing_product_lambda_action_and_filtration, hdist, hcell⟩ := cells p ι dep
  have sum_nonneg_3 : 0 ≤ P.R + P.Δ := by
    have hR : P.R = σ ^ 2 := rfl
    rw [hR]
    linarith only [sq_nonneg σ, h80, h_eq_3]
  obtain ⟨Z⟩ := hcell W.M (σ ^ 2) Y.tomain_structure_unitary_approximation_setup P D (1 / (4 * σ)) sum_nonneg_3 (h_k_g_snd.trans_le hp) M
  let S : full_setup_data p dep n a e σ := ⟨not_indep_x, sizes, hp, W.M, Y, nonvanishing_product_lambda_action_and_filtration, ⟨π, hdist⟩, Z⟩
  have shift_span_pair_third : P.A = s.A * σ := rfl
  have hPN : P.N = s.N * σ := rfl
  have h_delta_eq_2 : P.Δ = s.ε * P.N := rfl
  have h_p_num_pos : 0 < P.N := by rw [hPN]; exact mul_pos s.ratio_pos_x h_sigma_exists
  have homogeneous_form_eval_diophantine_approximation_main_2 := eval_eq_mapped_polynomial d Y hY h_nonempty shift_span_pair_third hPN h_delta_eq_2 y
  have hF0 : 0 ≤ F := by linarith
  refine ⟨fun _ _ => mul_nonneg hF0 (valued_lattice.rel_nonneg_modular_lattice_metric_2 _ _), fun _ _ _ => ?_,
    fun _ _ _ => ?_, ?_, ?_⟩
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (valued_lattice.rel_triangle_inequality_modular_lattice_metric_3 _ _ _) hF0
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (valued_lattice.rel_meet_inequality _ _ _) hF0
  · intro z w ws T T' a' c' hT hTT' hyp
    rw [homogeneous_form_eval_diophantine_approximation_main_2, homogeneous_form_eval_diophantine_approximation_main_2, transform_commutes_with_map_power_of_two_bounds]
    have key := upper p ι dep n a e σ S (fun l => (((y z l : ZMod (p ^ n))).val : ℤ))
      (fun l => (((y w l : ZMod (p ^ n))).val : ℤ))
      (ws.map fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))
      T T' ((1 - e) * (c' - a') - e) ((1 - e) * a' - e) hT hTT' (fun Q hQ boolean_component_weight => ?_)
    · rw [show (1 - e) * (c' - a') - e + ((1 - e) * a' - e) + e = (1 - e) * c' - e by ring] at key
      calc F * valued_lattice.rel _ _ ≤ F * (5 * b / σ) := mul_le_mul_of_nonneg_left key hF0
        _ ≤ 1 / k := by
          rw [mul_div_assoc', div_le_div_iff₀ h_sigma_exists (by positivity)]
          have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_height_valuation hF0)
            (by linarith : (0 : ℝ) ≤ k)
          linarith only [h5, sigma_2]
    · have hQ' : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) 1 ((1 + 3 * e) * ((1 - e) * (s.N * σ))) := by
        refine upper_bound_monotone ?_ hQ
        rw [← hPN]
        linarith only [mul_nonneg (mul_nonneg he0.le h_p_num_pos.le) (by linarith : 0 ≤ 1 - 3 * e)]
      have h0 := hyp Q hQ' fun v hv' => by
        refine evaluation_antitone (θ := ((1 - e) * (c' - a') - e) * P.N) ?_ ?_
        · rw [← hPN]
          linarith only [mul_nonneg (mul_nonneg he0.le h_p_num_pos.le) (by linarith : 0 ≤ 1 - 2 * e)]
        · rw [G.graded_clifford_algebra_axioms_hold.zmod_lift_invariance_cell_eval_decomposition h_dep_le_n]
          refine boolean_component_weight _ ?_
          rcases List.mem_cons.1 hv' with rfl | h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h)
      rw [← evaluation_mod_reduction h_dep_le_n] at h0
      exact h0
  · intro z T a' K Q hT ha' hK hwK hQ hA
    rw [homogeneous_form_eval_diophantine_approximation_main_2, homogeneous_form_eval_diophantine_approximation_main_2]
    have hx : e ≤ (1 - e) * a' - e := by
      linarith only [mul_nonneg (by linarith : 0 ≤ 1 - e) (by linarith : 0 ≤ a' - 3 * e),
        mul_nonneg he0.le (by linarith : 0 ≤ 1 - 3 * e)]
    have key := lower p ι dep n a e σ S (fun l => (((y z l : ZMod (p ^ n))).val : ℤ)) T
      ((1 - e) * a' - e)
      ((K.map (affine_interpolation_map e)).map (G.map_3 fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))) hT hx
      (map_preserves_vanishing_power_of_two_bounds e _ hK) (fun G' hG' => ?_)
    · set K' := (K.map (affine_interpolation_map e)).map (G.map_3 fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))
        with hK'
      have hw : (expression_node_count K' : ℝ) ≤ k := by
        rw [hK', node_count_map_invariant, node_count_map_invariant]
        exact_mod_cast hwK
      have h_sum_bound_2 : F * ((expression_node_count K' + 1) * (5 * b / σ)) ≤ 1 := by
        rw [← mul_div_assoc, mul_div_assoc', div_le_one h_sigma_exists]
        have h1 : ((expression_node_count K' : ℝ) + 1) * (5 * b) ≤ ((k : ℝ) + 1) * F :=
          mul_le_mul (by linarith) h_height_valuation (by positivity) (by positivity)
        linarith only [mul_le_mul_of_nonneg_left h1 hF0, hσ']
      calc (1 : ℝ) ≤ F * compute_bound_expression_power_of_two_bounds dep n a e - F * ((expression_node_count K' + 1) * (5 * b / σ)) := by linarith
        _ = F * (compute_bound_expression_power_of_two_bounds dep n a e - (expression_node_count K' + 1) * (5 * b / σ)) := by ring
        _ ≤ F * valued_lattice.rel _ _ := mul_le_mul_of_nonneg_left key hF0
    · have hQ' :
          ev (alg_closure_zmod_p_unitary_approximation_setup p) dep (int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) fun l => (((y z l : ZMod (p ^ n))).val : ℤ)) Q ≠ 0 := by
        rw [evaluation_mod_reduction h_dep_le_n]
        exact hQ
      obtain ⟨H, hH, hGH⟩ := unit p ι dep _ Q G' (2 * e * P.N) hQ'
      obtain ⟨h, hmem⟩ := hA H (lower_bound_monotone_strict (by
        rw [← hPN]
        linarith only [mul_pos (mul_pos he0 h_p_num_pos) (show 0 < 1 - 3 * e by linarith)]) hH)
      have hFH := congruent_kernel_inclusion_trivial p ι V dep (s.N * σ) e y
        (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) K
        (fun v l => (G.cell_eval_decomposition.zmod_val_congruence_cell_eval_decomposition (not_indep_x l).2 _).symm) ⟨Q * H, h⟩ hmem
      rw [show G' = Q * H + (G' - Q * H) by ring]
      exact Submodule.add_mem_sup hFH ⟨hGH, Submodule.sub_mem _ hG' (k_bound_le_filtration _ _ _ hFH)⟩

end bounded_height_framework.power_of_two_bounds_2
