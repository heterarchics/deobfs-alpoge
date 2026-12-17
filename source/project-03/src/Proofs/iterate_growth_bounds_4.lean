module
public import Proofs.iterated_derivation_integrality

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_3.matrix_filtration_data

section Bounds
variable {G : ℕ → ℕ}

private theorem iterate_monotone_heights_valuations_kahler_3 (hB : growth_hierarchy_axioms_algebraic_independence_bounding) (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (hB G hG).2.2.2.1 i j b b' hij hb

private theorem iterate_bound_monotone_heights_valuations_kahler (hB : growth_hierarchy_axioms_algebraic_independence_bounding) (hG : good_function_structure_probabilistic_independence_bounds G) {x i j b : ℕ} (hx : x ≤ G^[i] b)
    (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (iterate_monotone_heights_valuations_kahler_3 hB hG hij le_rfl)

private theorem iterate_bound_self (hB : growth_hierarchy_axioms_algebraic_independence_bounding) (hG : good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) : b ≤ G^[i] b :=
  iterate_monotone_heights_valuations_kahler_3 hB hG (Nat.zero_le i) le_rfl

private theorem iterate_exceeds_1000 (hB : growth_hierarchy_axioms_algebraic_independence_bounding) (hG : good_function_structure_probabilistic_independence_bounds G) {c i : ℕ} (b : ℕ) (hc : c ≤ 10 ^ 9)
    (hi : 3 ≤ i) : c ≤ G^[i] b :=
  iterate_bound_monotone_heights_valuations_kahler hB hG (hc.trans ((hB G hG).2.2.2.2.2.1 b)) hi

private theorem iterate_bound_add_heights_valuations_kahler (hB : growth_hierarchy_axioms_algebraic_independence_bounding) (hG : good_function_structure_probabilistic_independence_bounds G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b :=
  ((hB G hG).2.2.2.2.1 i b x y hx hy).1

private theorem iterate_bound_mul_heights_valuations_kahler (hB : growth_hierarchy_axioms_algebraic_independence_bounding) (hG : good_function_structure_probabilistic_independence_bounds G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b :=
  ((hB G hG).2.2.2.2.1 i b x y hx hy).2.1

private theorem iterate_bound_pow_heights_valuations_kahler (hB : growth_hierarchy_axioms_algebraic_independence_bounding) (hG : good_function_structure_probabilistic_independence_bounds G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x ^ y ≤ G^[i + 1] b :=
  ((hB G hG).2.2.2.2.1 i b x y hx hy).2.2.1

private theorem iterate_bound_iterate (hB : growth_hierarchy_axioms_algebraic_independence_bounding) (hG : good_function_structure_probabilistic_independence_bounds G) {x i b : ℕ} (k : ℕ)
    (hx : x ≤ G^[i] b) : G^[k] x ≤ G^[k + i] b := by
  rw [Function.iterate_add_apply]
  exact iterate_monotone_heights_valuations_kahler_3 hB hG le_rfl hx

private theorem iterate_bound_succ_heights_valuations_kahler (hB : growth_hierarchy_axioms_algebraic_independence_bounding) (hG : good_function_structure_probabilistic_independence_bounds G) {x i b : ℕ} (hx : x ≤ G^[i] b)
    (hi : 3 ≤ i) : 1 + x ≤ G^[i + 1] b :=
  iterate_bound_add_heights_valuations_kahler hB hG (iterate_exceeds_1000 hB hG b (by norm_num) hi) hx

private theorem iterate_bound_one (hB : growth_hierarchy_axioms_algebraic_independence_bounding) (hG : good_function_structure_probabilistic_independence_bounds G) {i : ℕ} (b : ℕ) (hi : 0 < i) :
    1 ≤ G^[i] b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [Function.iterate_succ_apply']
  exact (Nat.zero_le _).trans_lt ((hB G hG).1 _)

end Bounds

private theorem nat_mul_one_add_nonneg {c : ℕ} {X : ℝ} (hX : 0 ≤ X) : 0 ≤ (c : ℝ) * (1 + X) :=
  mul_nonneg (Nat.cast_nonneg _) (by linarith)

private theorem le_nat_mul_one_add {c : ℕ} {X : ℝ} (hc : 1 ≤ c) (hX : 0 ≤ X) : X ≤ (c : ℝ) * (1 + X) := by
  have : (1 : ℝ) ≤ c := by exact_mod_cast hc
  nlinarith

private theorem chain_antitone {c c' : ℕ} {X H : ℝ} (hH : 0 ≤ H) (hX : X ≤ (c' : ℝ) * (1 + H)) :
    (c : ℝ) * (1 + X) ≤ ((c * (1 + c') : ℕ) : ℝ) * (1 + H) := by
  have h1 : 1 + X ≤ (1 + (c' : ℝ)) * (1 + H) := by nlinarith
  push_cast
  calc (c : ℝ) * (1 + X) ≤ c * ((1 + c') * (1 + H)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = c * (1 + c') * (1 + H) := by ring

private theorem nat_mul_one_add_mono {c c' : ℕ} {X X' : ℝ} (hc : c ≤ c') (hX : X ≤ X') (h_log_height_nonneg_4 : 0 ≤ X) :
    (c : ℝ) * (1 + X) ≤ (c' : ℝ) * (1 + X') :=
  mul_le_mul (by exact_mod_cast hc) (by linarith) (by linarith) (Nat.cast_nonneg _)

section approximation_condition_weighted_triple_approximation
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem condition_monotone_in_parameters {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : homogeneous_eval_membership_relation F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : homogeneous_eval_membership_relation F t y g' H' f := by
  obtain ⟨A, B, hB0, hA, h_l1_norm_height, h_chart_def, hBc, heq⟩ := h
  exact ⟨A, B, hB0, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_l1_norm_height.trans hg,
    fun i j => (h_chart_def i j).trans hH, fun j => (hBc j).trans hH, heq⟩

private theorem trivial_lifted_homomorphism {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) : homogeneous_eval_membership_relation F t y g H 1 := by
  refine ⟨1, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [Polynomial.coeff_one]
    split_ifs <;> simp
  · rw [Polynomial.coeff_one]
    split_ifs
    · rw [Polynomial.coeff_one]
      split_ifs <;> simp [diophantine_approximation_height_bounds.ht, hH]
    · simp [diophantine_approximation_height_bounds.ht, hH]
  · rw [Polynomial.coeff_one]
    split_ifs <;> simp [diophantine_approximation_height_bounds.ht, hH]

end approximation_condition_weighted_triple_approximation

private theorem natDegree_le_of_le {k : Type} [Field k] {P : k[X][X]} {g g' : ℕ} (h : bounded_bivariate_polynomial P g)
    (hg : g ≤ g') : bounded_bivariate_polynomial P g' :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

theorem base_case : main_assembly_heights_valuations_kahler := by
  intro h_extra_53 h_local_analytic_frac prop_chain_lattice h_extra h_intro_102 theta_span_submodule_2 h_nonvanishing_frame hRS hB hRE rank_bound_inequality G hG hr_applied F K _ _ _ _ t y P e g H
    hK hM h_nat_degree_bound_3 total_coeff_degree h_approx_bound_11 he hH hinf hrep
  have hlift : Lift G G^[99] := ⟨hG, fun _ => le_rfl⟩
  have pred_trace : Transcendental F t := hM.transcendental
  have height_of_finite_family_nonneg : t ≠ 0 := fun h => pred_trace (h ▸ isAlgebraic_zero)
  have hH₁ : (0 : ℝ) ≤ (G^[3] g : ℕ) * (1 + H) := nat_mul_one_add_nonneg hH
  obtain ⟨hΔ, h_degree_bound_42, h_delta_3, r, h_15, h_delta_bound_9, h_witness_83, h_last_component_26⟩ :=
    h_extra_53 G G^[99] hlift F K P t y (G^[3] g) _ hM h_nat_degree_bound_3 total_coeff_degree h_approx_bound_11
  have eventually_good : aeval t P.discr ≠ 0 := fun h0 => pred_trace ⟨P.discr, hΔ, h0⟩
  obtain ⟨h_pred_trace, pred_trace_result, -, -⟩ := hRE F K hK t pred_trace
  have h_diff_det_2 : h_pred_trace.D t = 1 := pred_trace_result ▸ h_pred_trace.det_t_eq_one
  have log_ratio_nonneg := h_local_analytic_frac rank_bound_inequality
  have hInt := prop_chain_lattice log_ratio_nonneg F K P t y r h_pred_trace.D P.discr.natDegree (P.natDegree * P.discr.natDegree)
    hK hM h_nat_degree_bound_3 h_diff_det_2 h_15 h_witness_83 le_rfl
  have h_span_ideal := h_extra log_ratio_nonneg F K P t y r h_pred_trace.D P.discr.natDegree (P.natDegree * P.discr.natDegree)
    hK hM h_nat_degree_bound_3 h_diff_det_2 h_15 h_witness_83 le_rfl
  have hn : P.natDegree ≤ G^[3] g := total_coeff_degree.1
  have hδ : P.discr.natDegree ≤ G^[5] g := h_degree_bound_42.trans
    (iterate_bound_mul_heights_valuations_kahler hB hG (iterate_exceeds_1000 hB hG g (by norm_num) (by norm_num))
      (iterate_bound_pow_heights_valuations_kahler hB hG le_rfl (iterate_exceeds_1000 hB hG g (by norm_num) le_rfl)))
  have h_field_condition : P.natDegree * P.discr.natDegree ≤ G^[6] g :=
    iterate_bound_mul_heights_valuations_kahler hB hG (iterate_bound_monotone_heights_valuations_kahler hB hG hn (by norm_num)) hδ
  have hr : r.natDegree ≤ P.discr.natDegree := natDegree_le_of_dvd h_delta_bound_9 hΔ
  have h_radical_pos : G^[3] g ≤ G^[6] g := iterate_monotone_heights_valuations_kahler_3 hB hG (by norm_num) le_rfl
  have h_pow_le_pow : G^[5] g ≤ G^[6] g := iterate_monotone_heights_valuations_kahler_3 hB hG (by norm_num) le_rfl
  obtain ⟨H₂, hH₂⟩ : ∃ X : ℝ, X = (G^[99] (G^[3] g) : ℕ) * (1 + (G^[3] g : ℕ) * (1 + H)) :=
    ⟨_, rfl⟩
  rw [← hH₂] at h_delta_3 h_last_component_26
  have h2_nonneg : 0 ≤ H₂ := hH₂ ▸ nat_mul_one_add_nonneg hH₁
  have height_sum_le : bounded_level_bound P ≤ H₂ := hH₂ ▸ h_approx_bound_11.trans (le_nat_mul_one_add (iterate_bound_one hB hG _ (by norm_num)) hH₁)
  have h_bound_60 := h_intro_102 G hG hr_applied F K P t y r h_pred_trace.D (G^[6] g) (P.natDegree * P.discr.natDegree) H₂ hM
    h_diff_det_2 (natDegree_le_of_le total_coeff_degree h_radical_pos) height_sum_le h2_nonneg hΔ (hδ.trans h_pow_le_pow) (hr.trans (hδ.trans h_pow_le_pow)) h_field_condition h_delta_3 h_last_component_26
  obtain ⟨a, ha⟩ : ∃ a, a = (G^[6] g + 2) ^ 9 + 6 := ⟨_, rfl⟩
  obtain ⟨g₃, hg₃⟩ : ∃ x, x = G^[(G^[6] g + 2) ^ 9] (G^[6] g) := ⟨_, rfl⟩
  rw [← hg₃] at h_bound_60
  have g3_iterate_eq : g₃ = G^[a] g := by rw [hg₃, ha, Function.iterate_add_apply]
  have h_iterate_bound_16 : a ≤ G^[9] g := ha ▸ iterate_bound_add_heights_valuations_kahler hB hG
    (iterate_bound_pow_heights_valuations_kahler hB hG
      (iterate_bound_add_heights_valuations_kahler hB hG le_rfl (iterate_exceeds_1000 hB hG g (by norm_num) (by norm_num)))
      (iterate_exceeds_1000 hB hG g (by norm_num) (by norm_num)))
    (iterate_exceeds_1000 hB hG g (by norm_num) (by norm_num))
  have a_le_seven : 7 ≤ a := by
    have : 1 ≤ (G^[6] g + 2) ^ 9 := Nat.one_le_pow _ _ (by omega)
    omega
  have h_lie_struct : G^[7] g ≤ g₃ := g3_iterate_eq ▸ iterate_monotone_heights_valuations_kahler_3 hB hG a_le_seven le_rfl
  obtain ⟨H₃, h_def_4⟩ : ∃ X : ℝ, X = (g₃ : ℝ) * (1 + H₂) := ⟨_, rfl⟩
  rw [← h_def_4] at h_bound_60
  have h_three_nonneg : 0 ≤ H₃ := h_def_4 ▸ nat_mul_one_add_nonneg h2_nonneg
  have h_g3_ge_one : 1 ≤ g₃ := (iterate_bound_one hB hG g (by norm_num : 0 < 7)).trans h_lie_struct
  have height_sum_le_h3 : bounded_level_bound P ≤ H₃ := h_def_4 ▸ height_sum_le.trans (le_nat_mul_one_add h_g3_ge_one h2_nonneg)
  have h_iterate_g_le_g3 : G^[3] g ≤ g₃ := (iterate_monotone_heights_valuations_kahler_3 hB hG (by norm_num) le_rfl).trans h_lie_struct
  have hSp := theta_span_submodule_2 G G^[99] hlift F K P t y e g₃ H₃ (Fin P.natDegree × Fin (2 * P.discr.natDegree))
    (fun p => double_iterated_derivation h_pred_trace.D t r P.natDegree (P.natDegree * P.discr.natDegree)
      (t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ) / aeval t P.discr)) hK hM h_nat_degree_bound_3 (natDegree_le_of_le total_coeff_degree h_iterate_g_le_g3) height_sum_le_h3
    (he.trans h_iterate_g_le_g3) (by
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact (iterate_bound_mul_heights_valuations_kahler hB hG (iterate_bound_monotone_heights_valuations_kahler hB hG hn (by norm_num))
        (iterate_bound_mul_heights_valuations_kahler hB hG (iterate_exceeds_1000 hB hG g (by norm_num) (by norm_num)) hδ)).trans h_lie_struct)
    hinf hrep (fun p => ⟨hInt _ (C (X ^ (p.2 : ℕ)) * X ^ (p.1 : ℕ)) (by
        rw [mul_div_cancel₀ _ eventually_good, eval₂_mul, eval₂_C, eval₂_X_pow]
        simp), h_bound_60 _ _ p.2.2 p.1.2⟩)
    (fun x hx => by
      obtain ⟨A, c, hx⟩ := h_span_ideal x hx
      refine ⟨A, fun p => c p.1 p.2, ?_⟩
      rw [hx, Fintype.sum_prod_type]
      congr 1
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range])
  choose s hs using hSp
  have house_pow_le_pow_house : ∀ j < P.natDegree,
      IsIntegral (Algebra.adjoin F {t⁻¹}) (y ^ j / t ^ (e * P.natDegree)) := by
    intro j hj
    obtain ⟨k, hk⟩ : ∃ k, e * P.natDegree = e * j + k :=
      ⟨_, (Nat.add_sub_cancel' (Nat.mul_le_mul_left e hj.le)).symm⟩
    have hinv : IsIntegral (Algebra.adjoin F {t⁻¹}) t⁻¹ :=
      isIntegral_algebraMap (R := Algebra.adjoin F {t⁻¹}) (A := K)
        (x := ⟨t⁻¹, Algebra.self_mem_adjoin_singleton F _⟩)
    have heq : y ^ j / t ^ (e * P.natDegree) = (y / t ^ e) ^ j * t⁻¹ ^ k := by
      rw [hk, pow_add, pow_mul, div_pow, inv_pow]
      field_simp
    rw [heq]
    exact (hinf.pow j).mul (hinv.pow k)
  obtain ⟨𝓑, h_basis, hint, h_basis_prop_4, hdl, h_orthogonal_nilpotent, h_last_16⟩ :=
    h_nonvanishing_frame hRE F K P t y (e * P.natDegree) s hK hM h_nat_degree_bound_3 house_pow_le_pow_house
      (fun d _ => ⟨fun b hb => ((hs d).2.1 b hb).1, (hs d).2.2⟩)
  subst h_basis
  have h_norm_bound_6 : e * P.natDegree ≤ G^[4] g :=
    iterate_bound_mul_heights_valuations_kahler hB hG he hn
  obtain ⟨g₄, hg₄⟩ : ∃ x, x = G^[99] (g₃ + e * P.natDegree) := ⟨_, rfl⟩
  have h_degree_bound_24 : g₃ + e * P.natDegree ≤ g₄ := hg₄ ▸ iterate_bound_self hB hG _ _
  obtain ⟨H₄, h_h4_exists⟩ : ∃ X : ℝ, X = (g₄ : ℝ) * (1 + H₃) := ⟨_, rfl⟩
  have h4_nonneg : 0 ≤ H₄ := h_h4_exists ▸ nat_mul_one_add_nonneg h_three_nonneg
  have g4_lower_bound : 1 ≤ g₄ := h_g3_ge_one.trans (le_of_add_le_left h_degree_bound_24)
  have h_height_bound_15 : bounded_level_bound P ≤ H₄ := h_h4_exists ▸ height_sum_le_h3.trans (le_nat_mul_one_add g4_lower_bound h_three_nonneg)
  have h_iterate_bound_32 : G^[3] g ≤ g₄ := h_iterate_g_le_g3.trans (le_of_add_le_left h_degree_bound_24)
  have rs_lift_result := (hRS G G^[99] hlift F K 𝓑 P y g₄ H₄ hK hM h_nat_degree_bound_3 (natDegree_le_of_le total_coeff_degree h_iterate_bound_32) h_height_bound_15
    (fun l => (hdl l).trans (le_of_add_le_right h_degree_bound_24))).1
  obtain ⟨upper_bound_2, h_upper_bound_9⟩ : ∃ x, x = G^[99] g₄ := ⟨_, rfl⟩
  obtain ⟨x_exists_2, h_x_eq⟩ : ∃ X : ℝ, X = (upper_bound_2 : ℝ) * (1 + H₄) := ⟨_, rfl⟩
  rw [← h_upper_bound_9, ← h_x_eq] at rs_lift_result
  have h_g4_le_iterate_bound : g₄ ≤ upper_bound_2 := h_upper_bound_9 ▸ iterate_bound_self hB hG _ _
  have nonneg_mul_x : 0 ≤ x_exists_2 := h_x_eq ▸ nat_mul_one_add_nonneg h4_nonneg
  have h_one_le : 1 ≤ upper_bound_2 := g4_lower_bound.trans h_g4_le_iterate_bound
  have height_sum_bound_5 : bounded_level_bound P ≤ x_exists_2 := h_x_eq ▸ h_height_bound_15.trans (le_nat_mul_one_add h_one_le h4_nonneg)
  have h_homogeneous_eval : ∀ l, homogeneous_eval_membership_relation F 𝓑.t y upper_bound_2 x_exists_2 (𝓑.ω l) := by
    intro l
    by_cases hl : l = 0
    · rw [hl, h_orthogonal_nilpotent]
      exact trivial_lifted_homomorphism nonneg_mul_x
    · obtain ⟨b, hb, heq⟩ := h_last_16 l hl
      rw [heq]
      have h_valuation_bound_2 : G^[99] (g₃ + 𝓑.d l) ≤ g₄ :=
        hg₄ ▸ iterate_monotone_heights_valuations_kahler_3 hB hG le_rfl (Nat.add_le_add_left (hdl l) _)
      exact rs_lift_result b (condition_monotone_in_parameters ((hs _).2.1 b hb).2 h_valuation_bound_2 (h_h4_exists ▸ nat_mul_one_add_mono h_valuation_bound_2 le_rfl h_three_nonneg))
  have rs_result := (hRS G G^[99] hlift F K 𝓑 P y upper_bound_2 x_exists_2 hK hM h_nat_degree_bound_3
    (natDegree_le_of_le total_coeff_degree (h_iterate_bound_32.trans h_g4_le_iterate_bound)) height_sum_bound_5
    (fun l => ((hdl l).trans (le_of_add_le_right h_degree_bound_24)).trans h_g4_le_iterate_bound)).2 h_homogeneous_eval
  obtain ⟨x_nnreal, g_le_iterate⟩ : ∃ x, x = G^[99] upper_bound_2 := ⟨_, rfl⟩
  obtain ⟨x_def, x_exists⟩ : ∃ X : ℝ, X = (x_nnreal : ℝ) * (1 + x_exists_2) := ⟨_, rfl⟩
  rw [← g_le_iterate, ← x_exists] at rs_result
  have h_iterate_bound_9 : upper_bound_2 ≤ x_nnreal := g_le_iterate ▸ iterate_bound_self hB hG _ _
  have h_le_right : x_exists_2 ≤ x_def := x_exists ▸ le_nat_mul_one_add (h_one_le.trans h_iterate_bound_9) nonneg_mul_x
  have left_kernel_of_one_minus_eps : ∀ x k, x ≤ G^[a + k] g → k ≤ 307 → x ≤ iterated_99_composition G g := by
    intro x k hx hk
    have hk' : k ≤ G^[9] g := iterate_exceeds_1000 hB hG g (hk.trans (by norm_num)) (by norm_num)
    have hak : a + k ≤ G^[99] g :=
      iterate_bound_monotone_heights_valuations_kahler hB hG (iterate_bound_add_heights_valuations_kahler hB hG h_iterate_bound_16 hk') (by norm_num)
    exact hx.trans (iterate_monotone_heights_valuations_kahler_3 hB hG hak le_rfl)
  have hc₁ : G^[3] g ≤ G^[a] g := iterate_monotone_heights_valuations_kahler_3 hB hG (by omega) le_rfl
  have hc₂ : G^[99] (G^[3] g) * (1 + G^[3] g) ≤ G^[a + 103] g :=
    iterate_bound_mul_heights_valuations_kahler hB hG (iterate_bound_monotone_heights_valuations_kahler hB hG (iterate_bound_iterate hB hG 99 (le_refl (G^[3] g)))
      (by omega)) (iterate_bound_monotone_heights_valuations_kahler hB hG (iterate_bound_succ_heights_valuations_kahler hB hG hc₁ (by omega)) (by omega))
  have hc₃ : g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g)) ≤ G^[a + 105] g :=
    iterate_bound_mul_heights_valuations_kahler hB hG (iterate_bound_monotone_heights_valuations_kahler hB hG g3_iterate_eq.le (by omega))
      (iterate_bound_succ_heights_valuations_kahler hB hG hc₂ (by omega))
  have h_g4_le_iterate : g₄ ≤ G^[a + 106] g := by
    rw [hg₄]
    refine iterate_bound_monotone_heights_valuations_kahler hB hG (iterate_bound_iterate hB hG 99 (iterate_bound_add_heights_valuations_kahler hB hG g3_iterate_eq.le
      (iterate_bound_monotone_heights_valuations_kahler hB hG h_norm_bound_6 (by omega)))) (by omega)
  have hc₄ : g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g))) ≤ G^[a + 107] g :=
    iterate_bound_mul_heights_valuations_kahler hB hG h_g4_le_iterate (iterate_bound_monotone_heights_valuations_kahler hB hG (iterate_bound_succ_heights_valuations_kahler hB hG hc₃ (by omega)) (by omega))
  have iterate_power_bound : upper_bound_2 ≤ G^[a + 206] g := by
    rw [h_upper_bound_9]
    exact iterate_bound_monotone_heights_valuations_kahler hB hG (iterate_bound_iterate hB hG 99 h_g4_le_iterate) (by omega)
  have h_model_bounded_2 : upper_bound_2 * (1 + g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g)))) ≤ G^[a + 207] g :=
    iterate_bound_mul_heights_valuations_kahler hB hG iterate_power_bound (iterate_bound_monotone_heights_valuations_kahler hB hG (iterate_bound_succ_heights_valuations_kahler hB hG hc₄ (by omega)) (by omega))
  have g_pow_bound : x_nnreal ≤ G^[a + 306] g := by
    rw [g_le_iterate]
    exact iterate_bound_monotone_heights_valuations_kahler hB hG (iterate_bound_iterate hB hG 99 iterate_power_bound) (by omega)
  have c6_ne_zero : x_nnreal * (1 + upper_bound_2 * (1 + g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g))))) ≤
      G^[a + 307] g :=
    iterate_bound_mul_heights_valuations_kahler hB hG g_pow_bound (iterate_bound_monotone_heights_valuations_kahler hB hG (iterate_bound_succ_heights_valuations_kahler hB hG h_model_bounded_2 (by omega)) (by omega))
  have h_continuous_on : x_def ≤ ((x_nnreal * (1 + upper_bound_2 * (1 + g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g))))) :
      ℕ) : ℝ) * (1 + H) := by
    rw [x_exists]; refine chain_antitone hH ?_
    rw [h_x_eq]; refine chain_antitone hH ?_
    rw [h_h4_exists]; refine chain_antitone hH ?_
    rw [h_def_4]; refine chain_antitone hH ?_
    rw [hH₂]; exact chain_antitone hH le_rfl
  have h_height_nonneg_5 : x_def ≤ (iterated_99_composition G g : ℝ) * (1 + H) :=
    h_continuous_on.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast left_kernel_of_one_minus_eps _ _ c6_ne_zero le_rfl) (by linarith))
  have gj_nonneg : x_nnreal ≤ iterated_99_composition G g := left_kernel_of_one_minus_eps _ _ g_pow_bound (by norm_num)
  have hcard : Fintype.card 𝓑.witt_polynomial_data_index_type ≤ P.natDegree * (e * P.natDegree) := by
    have hm : 𝓑.m + 1 = P.natDegree := by
      rw [hM.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
    rw [Fintype.card_sigma]
    calc ∑ l, Fintype.card (Fin (𝓑.d l - 1)) ≤ ∑ _l : Fin (𝓑.m + 1), e * P.natDegree :=
          Finset.sum_le_sum fun l _ => by
            rw [Fintype.card_fin]
            exact (Nat.sub_le _ _).trans (hdl l)
      _ = (𝓑.m + 1) * (e * P.natDegree) := by simp
      _ = P.natDegree * (e * P.natDegree) := by rw [hm]
  refine ⟨𝓑, rfl, hint, h_basis_prop_4, hcard.trans (left_kernel_of_one_minus_eps _ 0 ?_ (by norm_num)),
    fun l => (hdl l).trans (left_kernel_of_one_minus_eps _ 0 (iterate_bound_monotone_heights_valuations_kahler hB hG h_norm_bound_6 (by omega)) (by norm_num)),
    fun l => ⟨condition_monotone_in_parameters (h_homogeneous_eval l) ((h_iterate_bound_9.trans gj_nonneg)) (h_le_right.trans h_height_nonneg_5),
      condition_monotone_in_parameters (rs_result.1 l) gj_nonneg h_height_nonneg_5⟩, fun l l' b j => (rs_result.2 l l' b j).trans h_height_nonneg_5⟩
  exact iterate_bound_monotone_heights_valuations_kahler hB hG
    (iterate_bound_mul_heights_valuations_kahler hB hG (iterate_bound_monotone_heights_valuations_kahler hB hG hn (by norm_num)) h_norm_bound_6) (by omega)

end valuation_height_bounds_3.heights_valuations_kahler
