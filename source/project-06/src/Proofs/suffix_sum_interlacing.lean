import Proofs.inductive_prop_chain

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace main_prop_chain

variable {n : ℕ} {σ B : Type}

theorem prefix_sum_recursive (a : Fin n → ℝ≥0) (i : Fin n) : tag_of a i = a i + tag_of a ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then a j else 0) =
      (if i = j then a j else 0) + if (i : ℕ) + 1 ≤ j then a j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have boolean_component_weight : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [tag_of, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem suffix_sum_out_of_range (a : Fin n → ℝ≥0) {l : ℕ} (h : n ≤ l) : tag_of a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

def suffix_sum_difference (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (β : B) (l : ℕ) : ℝ≥0 :=
  tag_of (fun j => a (top β, j)) l - tag_of (fun j => a (bot β, j)) l

def interleave_map [DecidableEq σ] [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  ∑ x : B × Fin n, suffix_sum_difference top bot a x.1 x.2 • indicator_pair_def (top x.1) (bot x.1) x.2

variable [DecidableEq σ] [Fintype B]

theorem interleave_map_top_eq_diff (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : interleave_map top bot a (top β, i) = suffix_sum_difference top bot a β i := by
  simp only [interleave_map, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (β, i)]
  · simp [indicator_pair_def]
  · rintro ⟨β', j⟩ _ kernel_nonzero
    simp only [indicator_pair_def]
    rw [ite_eq_right, ite_eq_right, mul_zero]
    · rintro ⟨h, _⟩
      exact Sum.inl_ne_inr (@hinj (.inl β) (.inr β') h)
    · rintro ⟨h, hj⟩
      have hb : β = β' := Sum.inl_injective (@hinj (.inl β) (.inl β') h)
      exact kernel_nonzero (by rw [← hb, ← hj])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem interleave_map_bot_eq_diff_shifted (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : interleave_map top bot a (bot β, i) = suffix_sum_difference top bot a β ((i : ℕ) + 1) := by
  classical
  simp only [interleave_map, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have log_height_bound_2 : ∀ x : B × Fin n, suffix_sum_difference top bot a x.1 x.2 * indicator_pair_def (top x.1) (bot x.1) x.2 (bot β, i) =
      if x.1 = β ∧ (i : ℕ) + 1 = x.2 then suffix_sum_difference top bot a β ((i : ℕ) + 1) else 0 := by
    rintro ⟨β', j⟩
    simp only [indicator_pair_def]
    rw [ite_eq_right (fun h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h.1.symm))]
    by_cases h : β' = β ∧ (i : ℕ) + 1 = j
    · obtain ⟨rfl, hj⟩ := h
      simp [hj]
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      rintro ⟨hb, hj⟩
      exact h ⟨Sum.inr_injective (@hinj (.inr β') (.inr β) hb.symm), hj⟩
  simp only [log_height_bound_2]
  by_cases hn : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (β, ⟨(i : ℕ) + 1, hn⟩)]
    · simp
    · rintro ⟨β', j⟩ _ kernel_nonzero
      rw [ite_eq_right]
      rintro ⟨rfl, hj⟩
      exact kernel_nonzero (by rw [Prod.mk.injEq]; exact ⟨rfl, Fin.ext hj.symm⟩)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, suffix_sum_difference, suffix_sum_out_of_range _ (by omega), suffix_sum_out_of_range _ (by omega), tsub_zero]
    rintro ⟨β', j⟩ _
    rw [ite_eq_right]
    rintro ⟨_, hj⟩
    have := j.isLt
    omega

theorem interleave_map_other_zero (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (r : σ) (hr : ∀ β, r ≠ top β ∧ r ≠ bot β)
    (i : Fin n) : interleave_map top bot a (r, i) = 0 := by
  simp only [interleave_map, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [indicator_pair_def]
  rw [ite_eq_right (fun h => (hr x.1).1 h.1), ite_eq_right (fun h => (hr x.1).2 h.1), mul_zero]

theorem interlacing_inequalities {x y : Fin n → ℝ≥0} (hI : interleave_condition x y) (i : Fin n) :
    tag_of x i - tag_of y i ≤ x i ∧ x i - (tag_of x i - tag_of y i) = tag_of y i - tag_of x ((i : ℕ) + 1) ∧
    tag_of x ((i : ℕ) + 1) - tag_of y ((i : ℕ) + 1) ≤ y i ∧
    y i - (tag_of x ((i : ℕ) + 1) - tag_of y ((i : ℕ) + 1)) = tag_of y i - tag_of x ((i : ℕ) + 1) := by
  obtain ⟨h1, -, h3⟩ := hI i
  obtain ⟨h_coeff_eq_8, -, -⟩ := hI ((i : ℕ) + 1)
  have hx := prefix_sum_recursive x i
  have hy := prefix_sum_recursive y i
  have r1 : ((tag_of x i - tag_of y i : ℝ≥0) : ℝ) = tag_of x i - tag_of y i := NNReal.coe_sub h1
  have r2 : ((tag_of x ((i : ℕ) + 1) - tag_of y ((i : ℕ) + 1) : ℝ≥0) : ℝ) = tag_of x ((i : ℕ) + 1) - tag_of y ((i : ℕ) + 1) :=
    NNReal.coe_sub h_coeff_eq_8
  have real_inequality_convexity : ((tag_of y i - tag_of x ((i : ℕ) + 1) : ℝ≥0) : ℝ) = tag_of y i - tag_of x ((i : ℕ) + 1) := NNReal.coe_sub h3
  have hx' : (tag_of x i : ℝ) = x i + tag_of x ((i : ℕ) + 1) := by rw [hx, NNReal.coe_add]
  have hy' : (tag_of y i : ℝ) = y i + tag_of y ((i : ℕ) + 1) := by rw [hy, NNReal.coe_add]
  have h_g3_fixed : (tag_of x ((i : ℕ) + 1) : ℝ) ≤ tag_of y i := NNReal.coe_le_coe.mpr h3
  have lift_seq_one : (tag_of y ((i : ℕ) + 1) : ℝ) ≤ tag_of x ((i : ℕ) + 1) := NNReal.coe_le_coe.mpr h_coeff_eq_8
  have l1 : tag_of x i - tag_of y i ≤ x i := by
    rw [← NNReal.coe_le_coe, r1]; linarith
  have H1_pi_plus_terms_le_exp_T : tag_of x ((i : ℕ) + 1) - tag_of y ((i : ℕ) + 1) ≤ y i := by
    rw [← NNReal.coe_le_coe, r2]; linarith
  refine ⟨l1, ?_, H1_pi_plus_terms_le_exp_T, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_sub l1, r1, real_inequality_convexity]; linarith
  · apply NNReal.eq
    rw [NNReal.coe_sub H1_pi_plus_terms_le_exp_T, r2, real_inequality_convexity]; linarith

theorem interleave_map_le_input (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, interleave_condition (fun i => a (top β, i)) fun i => a (bot β, i)) : interleave_map top bot a ≤ a := by
  rintro ⟨r, i⟩
  by_cases h : ∃ β, r = top β ∨ r = bot β
  · obtain ⟨β, rfl | rfl⟩ := h
    · rw [interleave_map_top_eq_diff top bot hinj]
      exact (interlacing_inequalities (hI β) i).1
    · rw [interleave_map_bot_eq_diff_shifted top bot hinj]
      exact (interlacing_inequalities (hI β) i).2.2.1
  · push Not at h
    rw [interleave_map_other_zero top bot a r h]
    simp

theorem interleave_map_residual_equal (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, interleave_condition (fun i => a (top β, i)) fun i => a (bot β, i)) (β : B) (i : Fin n) :
    (a - interleave_map top bot a) (top β, i) = (a - interleave_map top bot a) (bot β, i) := by
  rw [Pi.sub_apply, Pi.sub_apply, interleave_map_top_eq_diff top bot hinj, interleave_map_bot_eq_diff_shifted top bot hinj]
  exact (interlacing_inequalities (hI β) i).2.1.trans (interlacing_inequalities (hI β) i).2.2.2.symm

end main_prop_chain

open main_prop_chain

theorem base_case_prop_chain_holds : main_prop_chain := by
  intro h_intro_var_29 h_remaining_2 mid_bound h_range_membership h_intro_var_11 intro_hyp h_theta_transform_2 h_intro_var_18 h_intro_11 p _ _ W n ζ ξ κ hn hp2 h_poly_comb_prop h_second_component_12 h_symplectic_invariance h_ring h_complexity_bound
  refine h_intro_var_29 p W n ξ κ ζ h_ring (h_remaining_2 p W n ξ κ ζ h_ring ?_)
  intro A σ B _ _ _ _ _ Z w a top bot k N s hU hF hinj hI hN hs
  classical
  have house_one_le_one_house_function_and_theta_polynomials : ∀ x : B × Fin n, ∃ c, fiber_degree_bound_structure ξ κ Z w top bot N s a
      (suffix_sum_difference top bot a x.1 x.2 • indicator_pair_def (top x.1) (bot x.1) x.2) c := by
    rintro ⟨β, j⟩
    have kernel_nonzero : top β ≠ bot β := fun h => Sum.inl_ne_inr (@hinj (.inl β) (.inr β) h)
    obtain ⟨c, hc⟩ := h_theta_transform_2 h_intro_11 p W n ζ ξ κ hn hp2 h_poly_comb_prop h_second_component_12 h_symplectic_invariance h_ring
      (intro_hyp h_intro_11 h_intro_var_18 p W n ζ ξ κ hn hp2 h_poly_comb_prop h_second_component_12 h_symplectic_invariance h_ring h_complexity_bound) Z w (top β) (bot β) j
      (insert ((s.coeff 0 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (Finset.univ.image fun v => ((N v : witt_vector_over_Zp p).coeff 0 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
      kernel_nonzero hU hF
    exact ⟨_, h_intro_var_11 p W n ξ κ ζ h_ring Z w top bot k N s a β j _ c hU hF hinj hI hc⟩
  choose c hc using house_one_le_one_house_function_and_theta_polynomials
  have hsum : ∀ S : Finset (B × Fin n), ∃ d, fiber_degree_bound_structure ξ κ Z w top bot N s a
      (∑ x ∈ S, suffix_sum_difference top bot a x.1 x.2 • indicator_pair_def (top x.1) (bot x.1) x.2 + (a - interleave_map top bot a)) d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, zero_add]
      exact ⟨_, h_range_membership p W n ξ κ ζ h_ring Z w top bot k N s a _ hU hF hinj (interleave_map_residual_equal top bot hinj a hI)⟩
    | insert x S hx ih =>
      obtain ⟨d, hd⟩ := ih
      rw [Finset.sum_insert hx, add_assoc]
      exact ⟨_, mid_bound p W n ξ κ ζ h_ring Z w top bot k N s a _ _ _ _ hU hF hinj hN (hc x) hd⟩
  obtain ⟨d, hd⟩ := hsum Finset.univ
  rw [← interleave_map, add_tsub_cancel_of_le (interleave_map_le_input top bot hinj a hI)] at hd
  exact ⟨d, hd⟩

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
