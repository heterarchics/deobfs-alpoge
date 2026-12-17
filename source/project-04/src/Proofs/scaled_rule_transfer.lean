import Proofs.power_of_two_error_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions E
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula ultrafilter_limit_structure_reduction_valuation_roth)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count node_count_map_invariant)

section evaluation_continuity_factorization
variable {ι V : Type} {e : ℝ}

def scale_record_by_e (e : ℝ) (r : rule_2 ι V) : rule_2 ι V :=
  { r with
    θ := (1 - e) * r.θ - e
    γ := (1 - e) * r.γ + e
    pl := r.pl.map fun f => ⟨f.ϖ, (1 - e) * f.g, f.P.map (affine_interpolation_map e)⟩ }

theorem scale_record_K_map (o : V) (r : rule_2 ι V) : (scale_record_by_e e r).K o = (r.K o).map (affine_interpolation_map e) := by
  unfold rule_2.K boolean_formula.map
  rw [boolean_formula.cons_map_x, List.map_map]
  refine congrArg _ ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
  show _ ⊓ boolean_formula.atom (move_type.t o {f.ϖ} ((1 - e) * f.g + ((1 - e) * r.θ - e))) =
    _ ⊓ boolean_formula.atom (move_type.t o {f.ϖ} ((1 - e) * (f.g + r.θ) - e))
  rw [mul_add, add_sub_assoc]
  rfl

theorem scaled_theta_bounds {θ k : ℝ} (he : 0 ≤ e) (coroot_commutes_with_other_e : e ≤ 1 / 4) (h : 2 * e ≤ θ) (h' : θ ≤ k) :
    0 ≤ (1 - e) * θ - e ∧ (1 - e) * θ - e ≤ k := ⟨by nlinarith, by nlinarith⟩

theorem map_preserves_degree_and_membership {k : ℕ} {A : Set V} (he : 0 ≤ e) (coroot_commutes_with_other_e : e ≤ 1 / 4) (hk : 1 ≤ k) {x : boolean_formula (move_type ι V)}
    (h : x.holds_free_lattice_evaluation fun a => a.valid_encoding_structure_conditional_midpoint_protocol k ∧ a.stabilized_up_to_n A) (h' : x.holds_free_lattice_evaluation (threshold_predicate (2 * e))) :
    (x.map (affine_interpolation_map e)).holds_free_lattice_evaluation fun a => a.valid_encoding_structure_conditional_midpoint_protocol k ∧ a.stabilized_up_to_n A := by
  induction x with
  | atom a =>
    cases a with
    | t z T θ => exact ⟨⟨h.1.1, scaled_theta_bounds he coroot_commutes_with_other_e h' h.1.2.2⟩, h.2⟩
    | c ω γ =>
      have large_exponent_constant : (1 : ℝ) ≤ k := by exact_mod_cast hk
      obtain ⟨⟨h₁, h₂, h₃, h₄⟩, -⟩ := h
      exact ⟨⟨h₁, h₂, by nlinarith, by nlinarith⟩, trivial⟩
  | sup x y ih ih' => exact ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
  | inf x y ih ih' => exact ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
end evaluation_continuity_factorization

@[reducible] def scale_rules (e : ℝ) (T : problem_data) : problem_data := { T with rules := T.rules.map (scale_record_by_e e) }

variable {T : problem_data} {fin_prod_embedding : T.V → ℝ} {e : ℝ}

theorem scaled_rules_preserve_property (wf : T.problem_valid) (he : 0 ≤ e) (coroot_commutes_with_other_e : e ≤ 1 / 4) (sp : rule_bound_condition T fin_prod_embedding e) : (scale_rules e T).problem_valid := by
  refine ⟨wf.card, wf.ne, wf.dep, wf.tau, wf.zero, ?_, fun r' hr' => ?_⟩
  · refine le_trans (le_of_eq (congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun r _ => ?_)))) wf.size
    exact (congrArg expression_node_count (scale_record_K_map T.o r)).trans (node_count_map_invariant _ _)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    obtain ⟨h₁, h₂, h₃⟩ := wf.rule r hr
    obtain ⟨-, -, s₁, s₂⟩ := sp r hr
    refine ⟨⟨h₁.1, scaled_theta_bounds he coroot_commutes_with_other_e s₁ h₁.2.2⟩, ?_, fun f' hf' => ?_⟩
    · rw [scale_record_K_map]
      exact map_preserves_degree_and_membership he coroot_commutes_with_other_e wf.card.2.2 h₂ s₂
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
      exact ⟨(h₃ f hf).1, mul_nonneg (by linarith) (h₃ f hf).2⟩

theorem scaled_preserves_power_of_two_bounds_2 {Q q : ℕ} {J : ℝ} {y : T.V → T.ι → ℤ} {a : T.V → T.ι → ℕ} (h : admissible_data_approximation_framework_2 T Q J q y a) :
    admissible_data_approximation_framework_2 (scale_rules e T) Q J q y a := by
  refine ⟨h.zero, h.adm, h.small, fun r' hr' => ?_, fun r' hr' => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    exact h.wt r hr
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    refine ⟨fun f' hf' => ?_, List.pairwise_map.2 (h.index_to_variable r hr).2⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
    exact (h.index_to_variable r hr).1 f hf

theorem potential_function_transfer {len : boolean_formula (move_type T.ι T.V) → boolean_formula (move_type T.ι T.V) → ℝ} {dp : T.V → T.ι → ℝ} {F η η' : ℝ}
    (he : 0 ≤ e) (coroot_commutes_with_other_e : e ≤ 1 / 4) (hF : 0 ≤ F) (hη : F * η ≤ (1 - e) * η')
    (pos : ∀ x x', 0 ≤ F * len (boolean_formula.map (affine_interpolation_map e) x) (boolean_formula.map (affine_interpolation_map e) x'))
    (h : rule_satisfaction_bound (scale_rules e T) (fun v => (1 - e) * fin_prod_embedding v - e) len dp 0 η) :
    rule_satisfaction_bound T fin_prod_embedding (fun x x' => F * len (x.map (affine_interpolation_map e)) (x'.map (affine_interpolation_map e))) dp (2 * e) η' := by
  intro r hr
  have h₀ := h _ (List.mem_map.2 ⟨r, hr, rfl⟩)
  rw [scale_record_K_map] at h₀
  have h₁ : ((scale_record_by_e e r).pl.map fun f => dp r.z f.ϖ * f.g).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => mul_left_comm _ _ _))
  have h₂ : F * ((scale_record_by_e e r).pl.map fun f => dp r.z f.ϖ * f.g * (len ((evaluated_atom fin_prod_embedding r).map (affine_interpolation_map e)) f.P +
      len ((evaluated_atom fin_prod_embedding r).map (affine_interpolation_map e)) (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g * (F * len ((evaluated_atom fin_prod_embedding r).map (affine_interpolation_map e)) (f.P.map (affine_interpolation_map e)) +
        F * len ((evaluated_atom fin_prod_embedding r).map (affine_interpolation_map e)) (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
    simp only [Function.comp]
    ring
  have h₃ := mul_le_mul_of_nonneg_left h₀ hF
  have h₄ := pos (evaluated_atom fin_prod_embedding r) (r.K T.o)
  change F * ((((scale_record_by_e e r).pl.map fun f => dp r.z f.ϖ * f.g).sum - ((1 - e) * r.γ + e) - 0) *
    len ((evaluated_atom fin_prod_embedding r).map (affine_interpolation_map e)) ((r.K T.o).map (affine_interpolation_map e))) ≤ _ at h₃
  rw [mul_add, h₁, mul_left_comm] at h₃
  refine le_of_mul_le_mul_left (a := 1 - e) ?_ (by linarith)
  rw [mul_add]
  refine le_trans ?_ (h₃.trans (add_le_add h₂.le hη))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) h₄

theorem implies_bounded_complexity_main : main_implication_five_arg := by
  intro hD L hL T fin_prod_embedding c E wf hτ hc hE sp J left_kernel_of_one_minus_eps M hM h_main_3
  obtain ⟨s, sc_from_ack_two, h_scaled_bound_2, scaled_partial_sum_probabilistic_independence_bounds_2, sF, f_is_additive⟩ := hD T.dep T.n c E wf.ne wf.dep hc hE
  have coordinate_projection_convergence : 4 ≤ error_bound_expression_power_of_two_bounds c T.n E := by
    have pos : 0 < error_bound_expression_power_of_two_bounds c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold scaled_argument_function at left_kernel_of_one_minus_eps ⊢
  generalize error_bound_expression_power_of_two_bounds c T.n E = F at *
  have weight_decomposition_proximity : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have he : (0 : ℝ) ≤ 1 / E := by positivity
  have coroot_commutes_with_other_e : (1 : ℝ) / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) weight_decomposition_proximity
  generalize (1 : ℝ) / E = e at *
  have drop_first_var_aeval : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have four_le_f : (4 : ℝ) ≤ F := by exact_mod_cast coordinate_projection_convergence
  have hm : (((T.k + 1) * F ^ 2 : ℕ) : ℝ) = (T.k + 1) * F * F := by push_cast; ring
  have local_system_index_fintype : 4 * ((T.k : ℝ) + 1) ≤ (T.k + 1) * F := by nlinarith
  have tangent_space_structure : (F : ℝ) ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have km : (T.k : ℝ) + 1 ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have eisenstein_lambert_series : 0 ≤ J := (Nat.cast_nonneg _).trans left_kernel_of_one_minus_eps
  obtain ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, hy⟩ := hL (scale_rules e T) (fun v => (1 - e) * fin_prod_embedding v - e) s ((T.k + 1) * F ^ 2) J
    ⟨scaled_rules_preserve_property wf he coroot_commutes_with_other_e sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km), sc_from_ack_two.trans tangent_space_structure, h_scaled_bound_2, scaled_partial_sum_probabilistic_independence_bounds_2,
      sF.trans (mul_le_mul_of_nonneg_right tangent_space_structure s.ratio_pos_x.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact scaled_theta_bounds he coroot_commutes_with_other_e (sp r hr).1 (sp r hr).2.1)
    left_kernel_of_one_minus_eps M hM (h_main_3.trans (mul_le_mul_of_nonneg_right (by linarith) eisenstein_lambert_series))
  refine ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, h_mem_filter_snd, ex, un, h_sigma_in_tepq, h_bound_result_2, rules⟩ := hy y a (scaled_preserves_power_of_two_bounds_2 hV)
  have σ1 : 1 ≤ σ := by linarith
  have valuation_bound_submodule := s.ratio_pos_x
  have low : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hm ▸ h_sigma_in_tepq) valuation_bound_submodule.le
  have high : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) scaled_partial_sum_probabilistic_independence_bounds_2
  refine ⟨p, hp, (1 - e) * (s.N * σ), h_mem_filter_snd, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans h_sigma_in_tepq).trans ((le_self_pow₀ σ1 (by norm_num)).trans h_bound_result_2)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans h_bound_result_2
  · have law := f_is_additive p W ζ σ X y' T.k wf.card.2.2 ex un h_sigma_in_tepq h_bound_result_2
    refine ⟨_, law, potential_function_transfer he coroot_commutes_with_other_e (by linarith) ?_ law.nonneg (rules y' hy')⟩
    rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) drop_first_var_aeval, ← mul_assoc, mul_comm (F : ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)

end bounded_height_framework.power_of_two_bounds_2
