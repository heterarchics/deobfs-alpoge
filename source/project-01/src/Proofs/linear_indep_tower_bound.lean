import Proofs.germ_extension_height_bounds_2

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
open MvPolynomial NumberField Module Matrix Height bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.height_bound_roth_theorem
open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 (choice_admissibility)
open Fintype (card)

private theorem four_a_squared_plus_one_le_tower_bound (a β : ℕ) : 4 * (a ^ 2 + 1) ≤ tower_exponent_bound_height_bound_roth_theorem 0 (exponential_bound_height_bound_roth_theorem a β) := by
  have nonvanishing_log_representation : Nat.log 2 (exponential_bound_height_bound_roth_theorem a β) = (a + 11) ^ 163 * (β + 1) := by
    unfold exponential_bound_height_bound_roth_theorem
    exact Nat.log_pow (by norm_num) _
  have ha : a ≤ (a + 11) ^ 163 * (β + 1) :=
    calc a ≤ a + 11 := by omega
      _ ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
      _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold tower_exponent_bound_height_bound_roth_theorem
  rw [nonvanishing_log_representation]
  generalize (a + 11) ^ 163 * (β + 1) = n at ha ⊢
  have h1 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have h2 : 4 * (a ^ 2 + 1) ≤ 2 ^ (a + a + 2) := by
    rw [pow_add, pow_add]
    nlinarith [Nat.mul_le_mul h1 h1]
  exact h2.trans (Nat.pow_le_pow_right (by norm_num) (by norm_num; omega))

private theorem linear_independence_preserved_under_field_extension_germ_extension_and_height_bounds {F κ ι : Type} [Field F] [CharZero F] (M : Matrix κ ι ℚ)
    (h : LinearIndependent F (M.map (Rat.cast : ℚ → F)).row) : LinearIndependent ℚ M.row := by
  have hQ : LinearIndependent ℚ (M.map (Rat.cast : ℚ → F)).row :=
    h.restrict_scalars (by
      intro x y hxy
      simp only [Rat.smul_one_eq_cast] at hxy
      exact_mod_cast hxy)
  refine LinearIndependent.of_comp (AlgHom.compLeft (Algebra.ofId ℚ F) ι).toLinearMap ?_
  convert hQ using 1
  ext i l
  change Algebra.ofId ℚ F (M i l) = _
  simp

theorem germ_pullback_auxiliary_result : germ_pullback_auxiliary := by
  intro hreg hsum group_morphism_eq_of_hom_eq complex_sign_to_zmod2 F σ _ _ _ a β X L N J 𝒢 𝒢' ε c τ hph left_kernel_of_one_minus_eps hs hγ a_jl_decomposition h_val_compat_3 hc hτ hU hli f₀
  have alg_dep_matroid_closure := four_a_squared_plus_one_le_tower_bound a β
  set S := tower_exponent_bound_height_bound_roth_theorem 0 (exponential_bound_height_bound_roth_theorem a β)
  have analytic_bound : iterate_Q a β = S ^ 4 := rfl
  set A := iterate_Q a β
  have hSA : S ≤ A := by rw [analytic_bound]; exact Nat.le_self_pow (by norm_num) S
  have two_s_le_a : 2 * S ≤ A := by
    have h3 : 2 ≤ S ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) S)
    calc 2 * S = S * 2 := mul_comm _ _
      _ ≤ S * S ^ 3 := Nat.mul_le_mul_left _ h3
      _ = A := by rw [analytic_bound]; ring
  have card_sigma_bound : card (σ × Fin (finrank ℚ F)) ≤ a ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact hγ
  have hsA : 𝒢.s ≤ A := h_val_compat_3.1
  have hX : 2 ≤ X := h_val_compat_3.2.2.1
  have card_bound_5 : card (σ × Fin (finrank ℚ F)) ≤ 2 ^ A :=
    card_sigma_bound.trans ((by linarith : a ^ 2 ≤ S).trans (hSA.trans Nat.lt_two_pow_self.le))
  have sl_condition : S ≤ size L :=
    hSA.trans (a_jl_decomposition.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
  have h_j_bound_4 : ∀ l, choice_admissibility X (size L) (τ l) := by
    intro l
    obtain ⟨total_coeff_degree, hnorm⟩ := hτ l
    exact ⟨total_coeff_degree.trans sl_condition, hnorm.trans ((Nat.pow_le_pow_left (by omega) S).trans
      (Nat.pow_le_pow_right (by omega) sl_condition))⟩
  have hmem : ∀ k, c k ∈ 𝒢.z.A := fun k => (hc k).1.1
  have h_valuation_conditions : ∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power A 1) (f₀ l) := fun l =>
    (hreg ℚ 𝒢 A X L).2.2.2.1 _ c (τ l) hsA a_jl_decomposition hX card_bound_5 (fun k => (hc k).1) (h_j_bound_4 l)
  have h_val_cond_l : ∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power A 1 + threshold_power A 1) (f₀ l) := fun l =>
    (hreg ℚ 𝒢 A X (L + threshold_power A 1)).1 X _ (f₀ l) (by omega) le_rfl (by omega) (h_valuation_conditions l)
  obtain ⟨h_intro_var_37, hrows⟩ := group_morphism_eq_of_hom_eq hreg ℚ F 𝒢 𝒢' ε A X (L + threshold_power A 1) (Fin N) f₀ h_val_compat_3 h_valuation_conditions
  have hj : ∀ l, ε.j (f₀ l) = aeval (ε.j ∘ c) (τ l) := fun l =>
    (complex_sign_to_zmod2 ℚ 𝒢 _ c (τ l) hmem).2.2 𝒢'.K ε.j
  have cons_le_sum_pairs : ∀ l, 𝒢.z.val (f₀ l) = aeval (𝒢.z.val ∘ c) (τ l) := fun l =>
    (complex_sign_to_zmod2 ℚ 𝒢 _ c (τ l) hmem).2.1
  have h_uniformizer : ∀ l, 𝒢'.z.val (aeval (ε.j ∘ c) (τ l)) = ((𝒢.z.val (f₀ l) : ℚ) : F) := by
    intro l
    rw [← hj l, h_intro_var_37 l, eq_ratCast]
  have h_sum_equiv_galois : 𝒢'.row_at_label (𝒢'.D ∘ ε.e) (fun l => aeval (ε.j ∘ c) (τ l)) = (𝒢.row_at_label 𝒢.D f₀).map Rat.cast := by
    have h_sum_elim_eq : (fun l => aeval (ε.j ∘ c) (τ l)) = ε.j ∘ f₀ := funext fun l => (hj l).symm
    rw [h_sum_elim_eq, hrows]
    ext i l
    simp [eq_ratCast]
  have kernel_nonzero : ∀ l, 𝒢.z.val (f₀ l) ≠ 0 := fun l h => (hU.2 l).2 (by rw [h_uniformizer l, h, Rat.cast_zero])
  have n_le_two_s : N ≤ 2 * S := by simpa using hU.1
  have hnum : 2 * S * S * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ A := by
    have h1 : 2 * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ S * S :=
      (by linarith : 2 * (1 + 2 * card (σ × Fin (finrank ℚ F))) ≤ S).trans (Nat.le_mul_self S)
    calc 2 * S * S * (1 + 2 * card (σ × Fin (finrank ℚ F)))
        = S * S * (2 * (1 + 2 * card (σ × Fin (finrank ℚ F)))) := by ring
      _ ≤ S * S * (S * S) := Nat.mul_le_mul_left _ h1
      _ = A := by rw [analytic_bound]; ring
  have hH := hsum hph _ N S A τ (𝒢.z.val ∘ c) J hτ (fun k => (hc k).2) left_kernel_of_one_minus_eps n_le_two_s hnum
  have h_log_height_sum : ∑ l, logHeight₁ (𝒢.z.val (f₀ l)) ≤ A * J :=
    calc ∑ l, logHeight₁ (𝒢.z.val (f₀ l)) = ∑ l, logHeight₁ (aeval (𝒢.z.val ∘ c) (τ l)) :=
          Finset.sum_congr rfl fun l _ => by rw [cons_le_sum_pairs l]
      _ ≤ A * J := hH
  rw [h_sum_equiv_galois] at hli
  exact ⟨⟨⟨by rw [Fintype.card_fin]; exact n_le_two_s.trans two_s_le_a, fun l => ⟨h_val_cond_l l, kernel_nonzero l⟩⟩, h_log_height_sum⟩,
    linear_independence_preserved_under_field_extension_germ_extension_and_height_bounds _ hli, h_uniformizer, h_sum_equiv_galois⟩

end bounded_height_framework_2.V.height_bound_roth_theorem.germ_extension_height_bounds.germ_extension_and_height_bounds
