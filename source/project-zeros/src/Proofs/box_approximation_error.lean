module

public import Proofs.box_lift_integral_sums
public import Proofs.cell_distance_bound
public import Proofs.sieve_weighted_measure
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.box_coordinate_ops
public import Proofs.box_map_index_formula
public import Proofs.zmod_filter_bounds
public import Proofs.box_probability_bound
public import Proofs.entropy_subadditivity
public import Proofs.entropy_binary_upper_bound
public import Proofs.sqrt_log_inequality

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness.box_approximation_error

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness.entropy_box_overflow_bounds

theorem box_approximation_with_error (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ]
    [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ) {N Q : σ → ℕ} [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (u : ℤ)
    {analytic_tangent_kernel_series T : ℝ} (left_kernel_of_one_minus_eps : 2 ≤ analytic_tangent_kernel_series) (hT : 100 ≤ T) (sieve_nonzero_cond : h_j_n_bound_condition e N (|u| * analytic_tangent_kernel_series) 1)
    (hQ : ∀ α, (N α : ℝ) * T ^ 8 ≤ Q α) (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N) (h : uniform_random_variable (shifted_pair B' Z)) :
    ∃ B : product_finite_type → Box Q, uniform_random_variable (shifted_pair B fun o => e.rel_update u (Z o)) ∧
      (∀ o, e.rel_update u (zmod_shift_add (B' o) (Z o)) = zmod_shift_add (B o) (e.rel_update u (Z o))) ∧
      dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤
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
      nlinarith
    have h3 : ((|u| * (N (e.lo π) : ℤ) : ℤ) : ℝ) ≤ ((N (e.up π) : ℤ) : ℝ) := by
      push_cast; exact h2
    exact_mod_cast h3
  have h_val_integrality : ∀ α, N α ≤ Q α := by
    intro α
    have h1 := hQ α
    have cast_expansion_eq : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ (by linarith)
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ N α := Nat.cast_nonneg _
    have : (N α : ℝ) ≤ Q α := by nlinarith
    exact_mod_cast this
  have hloc : ∀ {Γ : Type} (f : Box Q × Box N → Γ), Loc (fun o => f (B' o, Z o)) := by
    intro Γ f
    obtain ⟨I, hI⟩ := h.1
    exact ⟨I, fun x y hxy => congrArg f (hI hxy)⟩
  have norm_sq_eq_3 : ∀ π, ¬ e.is_up (e.lo π) := by
    rintro π ⟨π', h'⟩
    simp [root_continuity_and_factorization.up, root_continuity_and_factorization.lo] at h'
  have hinv : ∀ (b b' : Box Q) (z z' : Box N), box_scaled_subtraction_mod e u b z = box_scaled_subtraction_mod e u b' z' →
      (∀ π, box_overflow_check e u z π = box_overflow_check e u z' π) → (∀ π, box_lower_bound_check e b z π = box_lower_bound_check e b' z' π) → b = b' := by
    intro b b' z z' hm hw hc
    have hlo : ∀ π, b (e.lo π) = b' (e.lo π) := by
      intro π
      have := congrFun hm (e.lo π)
      rwa [box_map_on_non_exceptional e u b z _ (norm_sq_eq_3 π), box_map_on_non_exceptional e u b' z' _ (norm_sq_eq_3 π)] at this
    funext α
    by_cases hα : e.is_up α
    · obtain ⟨π, rfl⟩ := hα
      have := congrFun hm (e.up π)
      rw [box_map_upper_index_formula e u b z π (hu π) (h_val_integrality _), box_map_upper_index_formula e u b' z' π (hu π) (h_val_integrality _), hw π, hc π, hlo π] at this
      linear_combination this
    · have := congrFun hm α
      rwa [box_map_on_non_exceptional e u b z _ hα, box_map_on_non_exceptional e u b' z' _ hα] at this
  have h_remaining_cond : ∀ (b : Box Q) (z z' : Box N), (∀ π, box_overflow_check e u z π = box_overflow_check e u z' π) →
      (∀ π, box_lower_bound_check e b z π = box_lower_bound_check e b z' π) → box_scaled_subtraction_mod e u b z = box_scaled_subtraction_mod e u b z' := by
    intro b z z' hw hc
    funext α
    by_cases hα : e.is_up α
    · obtain ⟨π, rfl⟩ := hα
      rw [box_map_upper_index_formula e u b z π (hu π) (h_val_integrality _), box_map_upper_index_formula e u b z' π (hu π) (h_val_integrality _), hw π, hc π]
    · rw [box_map_on_non_exceptional e u b z _ hα, box_map_on_non_exceptional e u b z' _ hα]
  let f : Box N → Box Q ≃ Box Q := fun z =>
    ((Equiv.addRight (fun α => (((z α).val : ℕ) : ZMod (Q α)))).trans (e.rel_update u)).trans
      (Equiv.subRight (fun α => (((e.rel_update u z α).val : ℕ) : ZMod (Q α))))
  have hf : ∀ b z, f z b = box_scaled_subtraction_mod e u b z := fun b z => rfl
  let Φ : Box Q × Box N ≃ Box Q × Box N :=
    (Equiv.prodComm _ _).trans ((Equiv.prodShear (e.rel_update u) f).trans (Equiv.prodComm _ _))
  refine ⟨fun o => box_scaled_subtraction_mod e u (B' o) (Z o), ?_, ?_, ?_⟩
  · have := h.comp (equiv_is_valid Φ)
    convert this using 1
    funext o
    simp [Φ, hf]
  · intro o
    funext α
    simp only [zmod_shift_add, box_scaled_subtraction_mod, sub_add_cancel]
  have h_loc_4 : Loc B' := hloc Prod.fst
  have h_aeval_in_reflect : Loc (fun o => box_scaled_subtraction_mod e u (B' o) (Z o)) := hloc fun p => box_scaled_subtraction_mod e u p.1 p.2
  have h_box_checks : Loc (fun o (π : Pl) => (box_overflow_check e u (Z o) π, box_lower_bound_check e (B' o) (Z o) π)) :=
    hloc fun p π => (box_overflow_check e u p.2 π, box_lower_bound_check e p.1 p.2 π)
  have h1 : H (shifted_pair B' fun o => box_scaled_subtraction_mod e u (B' o) (Z o)) - H (fun o => box_scaled_subtraction_mod e u (B' o) (Z o)) ≤
      H (fun o (π : Pl) => (box_overflow_check e u (Z o) π, box_lower_bound_check e (B' o) (Z o) π)) := by
    have hm := entropy_deterministic_map (hloc fun p => (box_scaled_subtraction_mod e u p.1 p.2, fun π => (box_overflow_check e u p.2 π, box_lower_bound_check e p.1 p.2 π)))
      (Z' := shifted_pair B' fun o => box_scaled_subtraction_mod e u (B' o) (Z o)) (by
        intro x y hxy
        simp only [shifted_pair, Prod.mk.injEq] at hxy ⊢
        obtain ⟨hb, hl⟩ := hxy
        refine ⟨hinv _ _ _ _ hb (fun π => congrArg Prod.fst (congrFun hl π))
          (fun π => congrArg Prod.snd (congrFun hl π)), hb⟩)
    have hp := entropy_pair_subadditivity h_aeval_in_reflect h_box_checks
    simp only [shifted_pair] at hm hp ⊢
    linarith
  have h2 : H (shifted_pair B' fun o => box_scaled_subtraction_mod e u (B' o) (Z o)) - H B' ≤
      H (fun o (π : Pl) => (box_overflow_check e u (Z o) π, box_lower_bound_check e (B' o) (Z o) π)) := by
    have hm := entropy_deterministic_map (hloc fun p => (p.1, fun π => (box_overflow_check e u p.2 π, box_lower_bound_check e p.1 p.2 π)))
      (Z' := shifted_pair B' fun o => box_scaled_subtraction_mod e u (B' o) (Z o)) (by
        intro x y hxy
        simp only [shifted_pair, Prod.mk.injEq] at hxy ⊢
        obtain ⟨hb, hl⟩ := hxy
        refine ⟨hb, ?_⟩
        have hw : ∀ π, box_overflow_check e u (Z x) π = box_overflow_check e u (Z y) π := fun π => congrArg Prod.fst (congrFun hl π)
        have hc : ∀ π, box_lower_bound_check e (B' y) (Z x) π = box_lower_bound_check e (B' y) (Z y) π := fun π => by
          have := congrArg Prod.snd (congrFun hl π)
          simp only at this
          rw [hb] at this
          exact this
        rw [hb]
        exact h_remaining_cond _ _ _ hw hc)
    have hp := entropy_pair_subadditivity h_loc_4 h_box_checks
    simp only [shifted_pair] at hm hp ⊢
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
  have hd := dist_W_triangle_bound (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_loc_4 h_aeval_in_reflect
  have hs1 := Real.sqrt_le_sqrt h1
  have pfaffian_as_determinant_of_submatrix := Real.sqrt_le_sqrt h2
  linarith

end spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness.box_approximation_error
