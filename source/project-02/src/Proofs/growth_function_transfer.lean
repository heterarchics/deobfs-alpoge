import Proofs.height_approximation_bounds
import Proofs.finite_bad_locus_bound

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open height_bound_conjectures_2 Module NumberField Polynomial

theorem growth_function_property_transfer {G G' : ℕ → ℕ} (fin : finite_bad_locus_property_field_extension_valuation_3) (feasible_set_def : separable_polynomial_pair_statement) (le : ∀ s, G' s ≤ G s)
    (lines : ∀ s : ℕ, ∀ n ≤ s, root_separation_bound_statement n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (G s))
    (weighted_tree_extension : ∀ s g n : ℕ, 0 < g → g + n ≤ s → pair_bound_statement g n s (1 / (s + 1)) (G' s)) : height_upper_bound_with_growth G := by
  intro s F _ _ P deg sum
  have one : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have key (B : ℕ) (hB : B ≤ G s) : bound (fin F P).toFinset (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) B ≤
      finrank ℚ F * ((1 + 1 / (s + 1)) * P.arithmetic_invariant + G s) := by
    rw [(pair_bound_formula (fin F P) _ _).2, mul_add (finrank ℚ F : ℝ)]
    exact add_le_add le_rfl ((Nat.cast_le.2 hB).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) one))
  have good := (pair_bound_formula (fin F P) 0 0).1
  refine ⟨fun E _ _ _ u f n α hu hf => ?_, fun j I pos hj hI => ?_⟩
  · have card : n = P.frame_degree := by
      rw [← (((feasible_set_def F).1 P).2 u f hu).2, ← natDegree_map (algebraMap F E), hf, natDegree_finsetProd_X_sub_C_eq_card]
      simp
    have := (div_le_iff₀' (Nat.cast_pos.2 finrank_pos)).1
      ((lines s n (by omega) F E P u f α _ deg hu hf good).trans (key _ le_rfl))
    rwa [← mul_assoc, ← Nat.cast_mul, mul_comm (finrank F E), finrank_mul_finrank] at this
  · obtain ⟨E, _, _, _, χ, μ, ν, h₁, h₂, h₃, h₄, h₅, h₆⟩ := weighted_tree_extension s _ _ pos sum F P j I _ deg rfl rfl hj hI good
    exact ⟨E, _, ‹_›, _, χ, μ, ν, h₁, h₂, h₃, h₄, h₅,
      h₆.trans (mul_le_mul_of_nonneg_left (key _ (le s)) (Nat.cast_nonneg _))⟩

theorem disc_mordell_implies_height_approximation {G : ℕ → ℕ} (weil_function_preserved : additive_error_bound) (affine_ratio_map : height_upper_bound_with_growth G) : height_approximation_with_error G := by
  rintro γ n hn hyp h ⟨Φ, ν, ν', s, r, k, c, composition_is_well_behaved, -, hk, algebra_presentation_from_quadratic, all⟩
  obtain ⟨c', hc⟩ := weil_function_preserved γ (n - 1) (by omega) Φ ν ν' s r k composition_is_well_behaved hk algebra_presentation_from_quadratic
  refine ⟨c + c', fun d F _ _ deg le P gen card => ?_⟩
  obtain ⟨w, hw, of_target⟩ := all F P gen card
  linarith [(abs_le.1 of_target).2, hc F P w gen hw _ (affine_ratio_map d F P deg (by omega))]

theorem G_le_f_omega {G : ℕ → ℕ} (h : ∀ b, b < G b) (b : ℕ) : G b ≤ V.algebraic_independence_bounding.iterated_99_composition G b := by
  have le (n b : ℕ) : b ≤ G^[n] b := Function.id_le_iterate_of_id_le (fun b => (h b).le) n b
  have pos : 0 < G^[99] b := ((Nat.zero_le b).trans_lt (h b)).trans_le (le 98 (G b))
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 pos
  rw [V.algebraic_independence_bounding.iterated_99_composition, hn]
  exact le n (G b)

theorem monotone_in_first_arg_field_extension_valuation (n b : ℕ) : iterated_ackermann_composite_height_bound_conjectures_3 n b ≤ iterated_ackermann_composite_height_bound_conjectures_3 (n + 1) b := by
  have succ (n : ℕ) : iterated_ackermann_composite_height_bound_conjectures_3 (n + 1) = V.algebraic_independence_bounding.iterated_99_composition (iterated_ackermann_composite_height_bound_conjectures_3 n) := Function.iterate_succ_apply' _ _ _
  have lt (n : ℕ) : ∀ b, b < iterated_ackermann_composite_height_bound_conjectures_3 n b := by
    induction n with
    | zero => exact fun b => (Nat.le_add_right b 5).trans_lt (lt_ack_right _ _)
    | succ n ih => exact fun b => succ n ▸ (ih b).trans_le (G_le_f_omega ih b)
  exact succ n ▸ G_le_f_omega (lt n) b

end bounded_height_framework.smooth_proper_integral_curve
