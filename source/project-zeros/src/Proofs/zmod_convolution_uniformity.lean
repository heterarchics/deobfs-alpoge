module
public import Proofs.gauss_sum_digit_lifting
public import Proofs.smoothed_fourier_convolution_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (good_points_density : zeta_measure_structure D)

namespace zmod_convolution_uniformity

variable {n : ℕ} {convolution_arg_2 convolution_arg : product_finite_type → ZMod (p ^ n)}

theorem zmod_lift_injective_zmod_shear_convolutions {x y : ZMod (p ^ (n + 1))}
    (h1 : ((x.val : ℕ) : ZMod (p ^ n)) = ((y.val : ℕ) : ZMod (p ^ n))) (h2 : zmod_digit_extract p n x = zmod_digit_extract p n y) :
    x = y := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  unfold zmod_digit_extract at h2
  rw [ZMod.natCast_eq_natCast_iff'] at h2
  have hlt : ∀ z : ZMod (p ^ (n + 1)), z.val / p ^ n < p := fun z => by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp n), mul_comm, ← pow_succ]
    exact ZMod.val_lt z
  rw [Nat.mod_eq_of_lt (hlt x), Nat.mod_eq_of_lt (hlt y)] at h2
  apply ZMod.val_injective
  rw [← Nat.mod_add_div x.val (p ^ n), ← Nat.mod_add_div y.val (p ^ n), h1, h2]

def zmod_succ_equiv_prod (p n : ℕ) [Fact p.Prime] : ZMod (p ^ (n + 1)) ≃ ZMod (p ^ n) × ZMod p :=
  Equiv.ofBijective (fun x => (((x.val : ℕ) : ZMod (p ^ n)), zmod_digit_extract p n x))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y h => zmod_lift_injective_zmod_shear_convolutions (Prod.mk.inj h).1 (Prod.mk.inj h).2, by
        simp [ZMod.card, pow_succ]⟩)

omit [W.IsDense] in
theorem shift_down_subtract_one {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop (n + 1) a) :
    decreasing_truncated_sequence_prop n (fun i μ => if i < n then a i μ - 1 else 0) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · by_cases hm : m < n
    · simp only [hm, ↓reduceIte]
      exact (ha.1 m).sub measurable_const
    · simp only [hm, ↓reduceIte]
      exact measurable_const
  · dsimp only
    split_ifs
    · exact le_trans tsub_le_self (hB m μ)
    · exact zero_le
  · dsimp only
    split_ifs with h1 h2
    · exact tsub_le_tsub_right (ha.2.2.1 m μ) 1
    · exact absurd (by omega) h2
    · exact zero_le
    · exact le_refl _
  · funext μ
    simp only [show ¬ m < n by omega, ↓reduceIte, Pi.zero_apply]

omit [W.IsDense] in
theorem shift_down_zero_pad {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop (n + 1) a) :
    decreasing_truncated_sequence_prop n (fun i μ => if i < n then a i μ else 0) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · by_cases hm : m < n
    · simp only [hm, ↓reduceIte]
      exact ha.1 m
    · simp only [hm, ↓reduceIte]
      exact measurable_const
  · dsimp only
    split_ifs
    · exact hB m μ
    · exact zero_le
  · dsimp only
    split_ifs with h1 h2
    · exact ha.2.2.1 m μ
    · exact absurd (by omega) h2
    · exact zero_le
    · exact le_refl _
  · funext μ
    simp only [show ¬ m < n by omega, ↓reduceIte, Pi.zero_apply]

omit [W.IsDense] in
theorem constant_one_satisfies_property_zmod_convolution_uniformity (j : ℕ) : decreasing_truncated_sequence_prop j (truncate_at_j j 1) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [truncate_at_j]
    split_ifs
    · exact measurable_const
    · exact measurable_const
  · simp only [truncate_at_j]
    split_ifs <;> simp
  · simp only [truncate_at_j]
    split_ifs with h1 h2 <;> simp
    omega
  · simp only [truncate_at_j]
    simp only [show ¬ m < j by omega, ↓reduceIte]

omit [W.IsDense] in
theorem uniformity_shift_invariant {Γ : Type} [Fintype Γ] {Z : product_finite_type → Γ} (hU : uniform_random_variable fun o => ((convolution_arg_2 o, convolution_arg o), Z o))
    (c : ZMod (p ^ n)) : uniform_random_variable (shifted_pair (shifted_pair (fun o => convolution_arg_2 o + c * convolution_arg o) convolution_arg) Z) := by
  let e : (ZMod (p ^ n) × ZMod (p ^ n)) × Γ ≃ (ZMod (p ^ n) × ZMod (p ^ n)) × Γ :=
    { toFun := fun q => ((q.1.1 + c * q.1.2, q.1.2), q.2)
      invFun := fun q => ((q.1.1 - c * q.1.2, q.1.2), q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  exact independent_family_measure.indep_equiv_map hU e

theorem convolution_decomposition_zmod (hW : prime_interval_and_condition_prop) {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop (n + 1) a) (hc : decreasing_truncated_sequence_prop n c)
    (imaginary_part_inequality : ∀ i ≤ n, ∀ μ ∈ open_interval_one_to_p p, 1 ≤ a i μ) (han : ∀ μ ∈ open_interval_one_to_p p, a n μ ≤ 1)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ] {F₁ F₂ : product_finite_type → ZMod (p ^ (n + 1))} {Q : product_finite_type → ρ}
    {commutes_with_ad commutes_ad : product_finite_type → ZMod (p ^ n)} (hF₁ : uniform_random_variable F₁) (hF₂ : uniform_random_variable F₂)
    (hr₁ : ∀ o, (((F₁ o).val : ℕ) : ZMod (p ^ n)) = commutes_with_ad o) (hr₂ : ∀ o, (((F₂ o).val : ℕ) : ZMod (p ^ n)) = commutes_ad o)
    (hU : uniform_random_variable (shifted_pair (shifted_pair commutes_with_ad commutes_ad) fun o => (zmod_digit_extract p n (F₁ o), Q o))) :
    (mollifier_function_construction good_points_density n (fun i μ => if i < n then a i μ else 0) commutes_with_ad ⊞₂ mollifier_function_construction good_points_density n c commutes_ad) ⊞₂
        kernel_quotient_path_construction W (fun o => (zmod_digit_extract p n (F₁ o), Q o)) =
      (mollifier_function_construction good_points_density (n + 1) a F₁ ⊞₂ mollifier_function_construction good_points_density (n + 1) c F₂) ⊞₂ kernel_quotient_path_construction W Q := by
  set top : product_finite_type → ZMod p := fun o => zmod_digit_extract p n (F₁ o) with htop
  obtain ⟨hLE, h_mem_z, h_ae_linear⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  obtain ⟨h_lo, h_prob_indep_18, h_indep_pair_27⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hLE
  obtain ⟨h_mem_filter, q_rewrite, a_mem_q⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (show uniform_random_variable (shifted_pair top Q) from h_mem_z)
  have fL : measurable_wrt commutes_with_ad (shifted_pair commutes_with_ad commutes_ad) := fun ω ω' h => by
    simp only [shifted_pair, Prod.mk.injEq] at h
    exact h.1
  have measurable_shifted_2 : measurable_wrt commutes_ad (shifted_pair commutes_with_ad commutes_ad) := fun ω ω' h => by
    simp only [shifted_pair, Prod.mk.injEq] at h
    exact h.2
  have param_power : measurable_wrt top (shifted_pair top Q) := fun ω ω' h => by
    simp only [shifted_pair, Prod.mk.injEq] at h
    exact h.1
  have eval_mv_poly_times_discriminant_power : measurable_wrt Q (shifted_pair top Q) := fun ω ω' h => by
    simp only [shifted_pair, Prod.mk.injEq] at h
    exact h.2
  have h_bound_75 : Indep (shifted_pair commutes_with_ad commutes_ad) (shifted_pair top Q) := h_ae_linear
  have h_le_smul_symm : Indep commutes_with_ad top := h_bound_75.mono fL param_power
  have h_intro_var_7 : Indep top (shifted_pair commutes_with_ad commutes_ad) := h_bound_75.symm.mono param_power (independent_family_measure.indep_self _)
  set b : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then a i μ - 1 else 0 with b_def_3
  have hb : decreasing_truncated_sequence_prop n b := shift_down_subtract_one ha
  have hb1 : decreasing_truncated_sequence_prop (n + 1) b := ⟨hb.1, hb.2.1, hb.2.2.1, fun m hm => hb.2.2.2 m (by omega)⟩
  have hA : mollifier_function_construction good_points_density (n + 1) a F₁ = mollifier_function_construction good_points_density n b commutes_with_ad ⊞₂ kernel_quotient_path_construction W F₁ := by
    rw [cone_eq_of_coefficients_agree good_points_density (b := b + truncate_at_j (n + 1) 1) (fun i μ hμ => ?_), cone_construction_additive good_points_density hb1 (constant_one_satisfies_property_zmod_convolution_uniformity _) hF₁,
      cone_constant_one_identity good_points_density hW le_rfl hF₁, (cone_level_compatibility good_points_density hb (Nat.le_succ n) hF₁).2]
    · have e1 : residual_map p n ∘ F₁ = commutes_with_ad := funext fun o => hr₁ o
      have e2 : residual_map p (n + 1) ∘ F₁ = F₁ := funext fun o => reduction_at_n_is_identity _
      rw [e1, e2]
    · simp only [Pi.add_apply, b_def_3, truncate_at_j]
      rcases lt_trichotomy i n with hi | rfl | hi
      · simp only [hi, show i < n + 1 by omega, ↓reduceIte, Pi.one_apply]
        exact (tsub_add_cancel_of_le (imaginary_part_inequality i hi.le μ hμ)).symm
      · simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, Pi.one_apply, zero_add]
        exact le_antisymm (han μ hμ) (imaginary_part_inequality _ le_rfl μ hμ)
      · simp only [show ¬ i < n by omega, show ¬ i < n + 1 by omega, ↓reduceIte, ha.2.2.2 i (by omega)]
        simp
  have hX : mollifier_function_construction good_points_density n (fun i μ => if i < n then a i μ else 0) commutes_with_ad = mollifier_function_construction good_points_density n b commutes_with_ad ⊞₂ kernel_quotient_path_construction W commutes_with_ad := by
    rw [cone_eq_of_coefficients_agree good_points_density (b := b + truncate_at_j n 1) (fun i μ hμ => ?_), cone_construction_additive good_points_density hb (constant_one_satisfies_property_zmod_convolution_uniformity _) h_lo,
      cone_constant_one_identity good_points_density hW le_rfl h_lo]
    · have e2 : residual_map p n ∘ commutes_with_ad = commutes_with_ad := funext fun o => reduction_at_n_is_identity _
      rw [e2]
    · simp only [Pi.add_apply, b_def_3, truncate_at_j]
      by_cases hi : i < n
      · simp only [hi, ↓reduceIte, Pi.one_apply]
        exact (tsub_add_cancel_of_le (imaginary_part_inequality i hi.le μ hμ)).symm
      · simp only [hi, ↓reduceIte, Pi.zero_apply, add_zero]
  have hC : mollifier_function_construction good_points_density (n + 1) c F₂ = mollifier_function_construction good_points_density n c commutes_ad := by
    rw [(cone_level_compatibility good_points_density hc (Nat.le_succ n) hF₂).2]
    congr 1
    exact funext fun o => hr₂ o
  have hFE : kernel_quotient_path_construction W F₁ = kernel_quotient_path_construction W commutes_with_ad ⊞₂ kernel_quotient_path_construction W top := by
    rw [← (indep_pair_map_add_and_orthogonal h_le_smul_symm).1]
    apply W_eq_of_mutual_equiv
    · intro ω ω' h
      simp only [shifted_pair, Prod.mk.injEq] at h
      exact zmod_lift_injective_zmod_shear_convolutions (by rw [hr₁, hr₁, h.1]) h.2
    · intro ω ω' h
      simp only [shifted_pair, Prod.mk.injEq, htop]
      exact ⟨by rw [← hr₁ ω, ← hr₁ ω', h], by rw [h]⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : kernel_quotient_path_construction W (fun o => (zmod_digit_extract p n (F₁ o), Q o)) = kernel_quotient_path_construction W top ⊞₂ kernel_quotient_path_construction W Q := (indep_pair_map_add_and_orthogonal a_mem_q).1
  have h_cone_property_2 := (good_points_density.cone_nonempty_and_members_in_E h_lo).2 _ (cone_construction_forms_cone good_points_density hb (E := commutes_with_ad))
  have h_cone_nonempty := (good_points_density.cone_nonempty_and_members_in_E h_lo).2 _ (cone_construction_forms_cone good_points_density (shift_down_zero_pad ha) (E := commutes_with_ad))
  have fixes_extends_to_complex := (good_points_density.cone_nonempty_and_members_in_E h_prob_indep_18).2 _ (cone_construction_forms_cone good_points_density hc (E := commutes_ad))
  set X := mollifier_function_construction good_points_density n (fun i μ => if i < n then a i μ else 0) commutes_with_ad with h_ratio_quantity_eq
  set B := mollifier_function_construction good_points_density n b commutes_with_ad with b_def
  set C := mollifier_function_construction good_points_density n c commutes_ad with h_c_def_3
  have s1 : B ⊞₂ (kernel_quotient_path_construction W commutes_with_ad ⊞₂ kernel_quotient_path_construction W top) = kernel_quotient_path_construction W top ⊞₂ X := by
    calc B ⊞₂ (kernel_quotient_path_construction W commutes_with_ad ⊞₂ kernel_quotient_path_construction W top) = (kernel_quotient_path_construction W top ⊞₂ kernel_quotient_path_construction W commutes_with_ad) ⊞₂ B := by
          rw [op_commutativity (kernel_quotient_path_construction W commutes_with_ad) (kernel_quotient_path_construction W top), op_commutativity B]
      _ = kernel_quotient_path_construction W top ⊞₂ (kernel_quotient_path_construction W commutes_with_ad ⊞₂ B) :=
          (dist_add_indep_eq h_le_smul_symm.symm (loc_implies_of_construction h_mem_filter.1) (W_Z_satisfies_predicate h_mem_filter.1) (W_Z_satisfies_predicate h_lo.1) h_cone_property_2.2).2.symm
      _ = kernel_quotient_path_construction W top ⊞₂ X := by rw [op_commutativity (kernel_quotient_path_construction W commutes_with_ad) B, hX]
  have s2 : (kernel_quotient_path_construction W top ⊞₂ X) ⊞₂ C = kernel_quotient_path_construction W top ⊞₂ (X ⊞₂ C) :=
    (dist_add_indep_eq h_intro_var_7 (loc_implies_of_construction h_mem_filter.1) (W_Z_satisfies_predicate h_mem_filter.1) (h_cone_nonempty.2.mono fL) (fixes_extends_to_complex.2.mono measurable_shifted_2)).2.symm
  have trace_zero_x : is_nonpositive_on_special_set (X ⊞₂ C) := (indep_box_projection_eq h_indep_pair_27 h_cone_nonempty.1 h_cone_nonempty.2 fixes_extends_to_complex.2).2 fixes_extends_to_complex.1
  have stabilizer_shifted : stabilizer_of_coloring (shifted_pair commutes_with_ad commutes_ad) (X ⊞₂ C) := fun g hg => by
    rw [smul_add_distributive, h_cone_nonempty.2.mono fL g hg, fixes_extends_to_complex.2.mono measurable_shifted_2 g hg]
  have main_theorem_chain_2_main_implication_chains : (X ⊞₂ C) ⊞₂ (kernel_quotient_path_construction W top ⊞₂ kernel_quotient_path_construction W Q) = ((X ⊞₂ C) ⊞₂ kernel_quotient_path_construction W top) ⊞₂ kernel_quotient_path_construction W Q :=
    (dist_add_indep_eq h_bound_75 trace_zero_x stabilizer_shifted ((W_Z_satisfies_predicate h_mem_filter.1).mono param_power) ((W_Z_satisfies_predicate q_rewrite.1).mono eval_mv_poly_times_discriminant_power)).2
  rw [hC, hA, hFE, one_point_weighted_sum_probabilistic_independence_bounds, main_theorem_chain_2_main_implication_chains, op_commutativity (X ⊞₂ C) (kernel_quotient_path_construction W top), ← s2, ← s1]


end zmod_convolution_uniformity

end additive_combinatorics_sieve
