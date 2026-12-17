module
public import Proofs.box_map_index_formula
public import Proofs.entropy_binary_upper_bound
public import Proofs.box_probability_bound
public import Proofs.entropy_subadditivity
public import Proofs.sqrt_log_inequality
public import Proofs.zmod_filter_bounds
public import Proofs.box_coordinate_ops
public import Proofs.kernel_equivariance_local
public import Proofs.entropy_dependence_restriction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.box_approximation_distance

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness.entropy_box_overflow_bounds

theorem dist_bound_box_approximation {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Pl h_pl_type σ : Type} [Fintype Pl]
    [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ) {N Q : σ → ℕ} [∀ α, NeZero (N α)]
    [∀ α, NeZero (Q α)] (u : ℤ) {analytic_tangent_kernel_series T : ℝ} (left_kernel_of_one_minus_eps : 2 ≤ analytic_tangent_kernel_series) (hT : 100 ≤ T) (sieve_nonzero_cond : h_j_n_bound_condition e N (|u| * analytic_tangent_kernel_series) 1)
    (hQ : ∀ α, (N α : ℝ) * T ^ 8 ≤ Q α) (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N) (h : uniform_random_variable (shifted_pair B' Z)) :
    dist (kernel_quotient_path_construction W (shifted_pair (zmod_from_box_at_up e u Z) (zmod_from_box_at_up e u B')))
      (kernel_quotient_path_construction W (shifted_pair (zmod_from_box_at_up e u fun o => zmod_shift_add (B' o) (Z o)) (zmod_from_box_at_up e u Z))) ≤
        √(Fintype.card σ) * (4 * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + 4 / T) := by
  classical
  have hu : ∀ π, |u| * (N (e.lo π) : ℤ) ≤ N (e.up π) := by
    intro π
    have h1 := sieve_nonzero_cond π
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ N (e.lo π) := Nat.cast_nonneg _
    have ha : (0 : ℝ) ≤ |(u : ℝ)| := abs_nonneg _
    have hk : |(u : ℝ)| * N (e.lo π) * 1 ≤ |(u : ℝ)| * N (e.lo π) * analytic_tangent_kernel_series :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ha valuation_bound_submodule_2)
    have h2 : |(u : ℝ)| * (N (e.lo π) : ℝ) ≤ N (e.up π) := by
      push_cast at h1
      linarith
    have h3 : ((|u| * (N (e.lo π) : ℤ) : ℤ) : ℝ) ≤ ((N (e.up π) : ℤ) : ℝ) := by
      push_cast; exact h2
    exact_mod_cast h3
  have h_val_integrality : ∀ α, N α ≤ Q α := by
    intro α
    have h1 := hQ α
    have cast_expansion_eq : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ (by linarith)
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ N α := Nat.cast_nonneg _
    have h2 : (N α : ℝ) * 1 ≤ N α * T ^ 8 := mul_le_mul_of_nonneg_left cast_expansion_eq valuation_bound_submodule_2
    have : (N α : ℝ) ≤ Q α := by linarith
    exact_mod_cast this
  have hloc : ∀ {Γ : Type} (f : Box Q × Box N → Γ), Loc (fun o => f (B' o, Z o)) := by
    intro Γ f
    obtain ⟨I, hI⟩ := h.1
    exact ⟨I, fun x y hxy => congrArg f (hI hxy)⟩
  have key : ∀ (b : Box Q) (z : Box N) (π : Pl), e.rel_update u (zmod_shift_add b z) (e.up π) =
      e.rel_update u b (e.up π) +
        (((if box_overflow_check e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) -
        (((if box_lower_bound_check e b z π then u * (Q (e.lo π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) +
        (((e.rel_update u z (e.up π)).val : ℕ) : ZMod (Q (e.up π))) := by
    intro b z π
    have h1 : e.rel_update u (zmod_shift_add b z) (e.up π) = box_scaled_subtraction_mod e u b z (e.up π) +
        (((e.rel_update u z (e.up π)).val : ℕ) : ZMod (Q (e.up π))) := by
      simp only [box_scaled_subtraction_mod, sub_add_cancel]
    rw [h1, box_map_upper_index_formula e u b z π (hu π) (h_val_integrality _), e.box_translation_upper_bound_shift u b π]
  have F_a_relation : ∀ (b : Box Q) (z : Box N) (π : Pl), e.rel_update u b (e.up π) =
      e.rel_update u (zmod_shift_add b z) (e.up π) -
        (((if box_overflow_check e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) +
        (((if box_lower_bound_check e b z π then u * (Q (e.lo π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) -
        (((e.rel_update u z (e.up π)).val : ℕ) : ZMod (Q (e.up π))) := by
    intro b z π
    rw [key b z π]
    ring
  have h_loc_shifted_pair : Loc (shifted_pair (zmod_from_box_at_up e u Z) (zmod_from_box_at_up e u B')) :=
    hloc fun p => ((fun π => e.rel_update u p.2 (e.up π)), fun π => e.rel_update u p.1 (e.up π))
  have loc_shifted_pair_2 : Loc (shifted_pair (zmod_from_box_at_up e u fun o => zmod_shift_add (B' o) (Z o)) (zmod_from_box_at_up e u Z)) :=
    hloc fun p => ((fun π => e.rel_update u (zmod_shift_add p.1 p.2) (e.up π)), fun π => e.rel_update u p.2 (e.up π))
  have h_box_checks : Loc (fun o (π : Pl) => (box_overflow_check e u (Z o) π, box_lower_bound_check e (B' o) (Z o) π)) :=
    hloc fun p π => (box_overflow_check e u p.2 π, box_lower_bound_check e p.1 p.2 π)
  have h1 : H (shifted_pair (shifted_pair (zmod_from_box_at_up e u Z) (zmod_from_box_at_up e u B')) (shifted_pair (zmod_from_box_at_up e u fun o => zmod_shift_add (B' o) (Z o))
      (zmod_from_box_at_up e u Z))) - H (shifted_pair (zmod_from_box_at_up e u Z) (zmod_from_box_at_up e u B')) ≤
      H (fun o (π : Pl) => (box_overflow_check e u (Z o) π, box_lower_bound_check e (B' o) (Z o) π)) := by
    have hm := entropy_deterministic_map (hloc fun p => (((fun π => e.rel_update u p.2 (e.up π)), fun π => e.rel_update u p.1 (e.up π)),
        fun π => (box_overflow_check e u p.2 π, box_lower_bound_check e p.1 p.2 π)))
      (Z' := shifted_pair (shifted_pair (zmod_from_box_at_up e u Z) (zmod_from_box_at_up e u B')) (shifted_pair (zmod_from_box_at_up e u fun o => zmod_shift_add (B' o) (Z o))
        (zmod_from_box_at_up e u Z))) (by
        intro x y hxy
        simp only [shifted_pair, Prod.mk.injEq] at hxy ⊢
        obtain ⟨⟨hs, ht⟩, hl⟩ := hxy
        refine ⟨⟨hs, ht⟩, ?_, hs⟩
        funext π
        have hw : box_overflow_check e u (Z x) π = box_overflow_check e u (Z y) π := congrArg Prod.fst (congrFun hl π)
        have hc : box_lower_bound_check e (B' x) (Z x) π = box_lower_bound_check e (B' y) (Z y) π := congrArg Prod.snd (congrFun hl π)
        have hs' : e.rel_update u (Z x) (e.up π) = e.rel_update u (Z y) (e.up π) := congrFun hs π
        have ht' : e.rel_update u (B' x) (e.up π) = e.rel_update u (B' y) (e.up π) := congrFun ht π
        simp only [zmod_from_box_at_up]
        rw [key, key, hw, hc, hs', ht'])
    have hp := entropy_pair_subadditivity h_loc_shifted_pair h_box_checks
    have hm' : H (shifted_pair (shifted_pair (zmod_from_box_at_up e u Z) (zmod_from_box_at_up e u B')) (shifted_pair (zmod_from_box_at_up e u fun o => zmod_shift_add (B' o) (Z o)) (zmod_from_box_at_up e u Z))) ≤
        H (shifted_pair (shifted_pair (zmod_from_box_at_up e u Z) (zmod_from_box_at_up e u B')) (fun o (π : Pl) => (box_overflow_check e u (Z o) π, box_lower_bound_check e (B' o) (Z o) π))) := hm
    linarith
  have h2 : H (shifted_pair (shifted_pair (zmod_from_box_at_up e u Z) (zmod_from_box_at_up e u B')) (shifted_pair (zmod_from_box_at_up e u fun o => zmod_shift_add (B' o) (Z o))
      (zmod_from_box_at_up e u Z))) - H (shifted_pair (zmod_from_box_at_up e u fun o => zmod_shift_add (B' o) (Z o)) (zmod_from_box_at_up e u Z)) ≤
      H (fun o (π : Pl) => (box_overflow_check e u (Z o) π, box_lower_bound_check e (B' o) (Z o) π)) := by
    have hm := entropy_deterministic_map (hloc fun p => (((fun π => e.rel_update u (zmod_shift_add p.1 p.2) (e.up π)),
        fun π => e.rel_update u p.2 (e.up π)), fun π => (box_overflow_check e u p.2 π, box_lower_bound_check e p.1 p.2 π)))
      (Z' := shifted_pair (shifted_pair (zmod_from_box_at_up e u Z) (zmod_from_box_at_up e u B')) (shifted_pair (zmod_from_box_at_up e u fun o => zmod_shift_add (B' o) (Z o))
        (zmod_from_box_at_up e u Z))) (by
        intro x y hxy
        simp only [shifted_pair, Prod.mk.injEq] at hxy ⊢
        obtain ⟨⟨ha, hs⟩, hl⟩ := hxy
        refine ⟨⟨hs, ?_⟩, ha, hs⟩
        funext π
        have hw : box_overflow_check e u (Z x) π = box_overflow_check e u (Z y) π := congrArg Prod.fst (congrFun hl π)
        have hc : box_lower_bound_check e (B' x) (Z x) π = box_lower_bound_check e (B' y) (Z y) π := congrArg Prod.snd (congrFun hl π)
        have hs' : e.rel_update u (Z x) (e.up π) = e.rel_update u (Z y) (e.up π) := congrFun hs π
        have ha' : e.rel_update u (zmod_shift_add (B' x) (Z x)) (e.up π) = e.rel_update u (zmod_shift_add (B' y) (Z y)) (e.up π) :=
          congrFun ha π
        simp only [zmod_from_box_at_up]
        rw [F_a_relation (B' x) (Z x), F_a_relation (B' y) (Z y), hw, hc, hs', ha'])
    have hp := entropy_pair_subadditivity loc_shifted_pair_2 h_box_checks
    have hm' : H (shifted_pair (shifted_pair (zmod_from_box_at_up e u Z) (zmod_from_box_at_up e u B')) (shifted_pair (zmod_from_box_at_up e u fun o => zmod_shift_add (B' o) (Z o)) (zmod_from_box_at_up e u Z))) ≤
        H (shifted_pair (shifted_pair (zmod_from_box_at_up e u fun o => zmod_shift_add (B' o) (Z o)) (zmod_from_box_at_up e u Z)) (fun o (π : Pl) => (box_overflow_check e u (Z o) π, box_lower_bound_check e (B' o) (Z o) π))) := hm
    linarith
  have j_squared_eq_neg_one : (0 : ℝ) < analytic_tangent_kernel_series := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have h_hp_exists : 1 / analytic_tangent_kernel_series ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) left_kernel_of_one_minus_eps
  have hpT : (T ^ 8)⁻¹ ≤ 1 / 2 := by
    have z_sub_x_ne_zero : (2 : ℝ) ≤ T ^ 8 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ T) (by norm_num))
    rw [one_div]
    exact inv_anti₀ (by norm_num) z_sub_x_ne_zero
  have h_swap_eq_sum : ∀ π : Pl, H (fun o => (box_overflow_check e u (Z o) π, box_lower_bound_check e (B' o) (Z o) π)) ≤
      (1 / analytic_tangent_kernel_series) * Real.log (1 / (1 / analytic_tangent_kernel_series)) + 2 * (1 / analytic_tangent_kernel_series) +
        ((T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹) := by
    intro π
    have hw := entropy_upper_bound_binary (hloc fun p => box_overflow_check e u p.2 π) (measure_true_set_bound e u h.snd j_squared_eq_neg_one sieve_nonzero_cond π) h_hp_exists
    have hc := entropy_upper_bound_binary (hloc fun p => box_lower_bound_check e p.1 p.2 π) (box_probability_bound e h valuation_subring_integral hQ π) hpT
    have hp := entropy_pair_subadditivity (hloc fun p => box_overflow_check e u p.2 π) (hloc fun p => box_lower_bound_check e p.1 p.2 π)
    simp only [shifted_pair] at hp
    linarith
  have hΛ := entropy_subadditivity_entropy_box_overflow_bounds (fun (π : Pl) o => (box_overflow_check e u (Z o) π, box_lower_bound_check e (B' o) (Z o) π))
    (fun π => hloc fun p => (box_overflow_check e u p.2 π, box_lower_bound_check e p.1 p.2 π))
  have hsum := Finset.sum_le_sum fun (π : Pl) (_ : π ∈ Finset.univ) => h_swap_eq_sum π
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have eq_inv_right : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective (fun π => e.up π) fun a b hab => by
      simpa [root_continuity_and_factorization.up] using hab
  have hnum := sqrt_h_inequality left_kernel_of_one_minus_eps hT (Nat.cast_nonneg _) eq_inv_right (hΛ.trans hsum)
  have hd := dist_W_triangle_bound (W := W) h_loc_shifted_pair loc_shifted_pair_2
  have hs1 := Real.sqrt_le_sqrt h1
  have pfaffian_as_determinant_of_submatrix := Real.sqrt_le_sqrt h2
  linarith

end spectral_character_approximation.global_zeta_properties.box_approximation_distance
