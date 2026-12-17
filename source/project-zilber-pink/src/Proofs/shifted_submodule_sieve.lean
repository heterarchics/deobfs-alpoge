module
public import Proofs.step_filter_decomp

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
namespace matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

theorem monotone_in_basis {𝔟 approx_extension : integral_element_structure M} (h : 𝔟 ≤ approx_extension) (g : Matrix (Fin 2) (Fin 2) K) (c : pair_with_step_bound M) :
    𝔟.proj_map_x g c ≤ approx_extension.proj_map_x g c := by
  unfold integral_element_structure.proj_map_x integral_element_structure.div_nat_map
  exact iSup_mono fun j => inf_le_inf_right _ <| sup_le_sup_right
    (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (inf_le_inf_right _ (integral_element_structure.monotone_in_lattice_order h g _))) _

private theorem map_eq_self_shifted_submodule_hilbert_sieve {n : ℕ} (A : Fin n → M.Sub Unit) (j : Fin n) :
    (singletons_iInf A).map (submodule_finite_support_basis K n j) = A j := by
  refine le_antisymm (injective_order fun w hw => ?_) (injective_order fun w hw => ?_)
  · obtain ⟨x, hx, rfl⟩ := map_sub_carrier_iff_exists_preimage.1 hw
    rw [matrix_transform_commutes_with_pointwise_evaluation]; exact (pi_mem_iff_forall A x).1 hx j
  · refine map_sub_carrier_iff_exists_preimage.2
      ⟨Pi.single j w, (pi_mem_iff_forall A _).2 fun i => ?_, by rw [matrix_transform_commutes_with_pointwise_evaluation, Pi.single_eq_same]⟩
    rcases eq_or_ne i j with rfl | hi
    · rw [Pi.single_eq_same]; exact hw
    · rw [Pi.single_eq_of_ne hi]; exact (A i).1.zero_mem

theorem const_submodule (hg : g.det ≠ 0) (c : pair_with_step_bound M) (S : M.Sub Unit) : (integral_element_structure.const S).proj_map_x g c =
    c.chain_equals Unit S := by
  set f : ℤ → M.Sub Unit := fun m => ((S ⊓ approx_star c.z m) ⊔ approx_star c.z (m + 1)) ⊓ approx_star c.z' (-m) with hf
  have hcell (j : Fin (2 * c.R + 1)) : (integral_element_structure.const S).div_nat_map g c.z c.R j ⊓ approx_star c.z' (-(c.R - j)) =
      f (c.R - j) := by
    unfold integral_element_structure.div_nat_map
    rw [integral_element_structure.const_theta_identity S hg, pi_map_inf, map_eq_self_shifted_submodule_hilbert_sieve]
    simp [hf, approx_star]
  rw [step_decomposition_sup_inf_shifted_submodule_hilbert_sieve, as_supremum_formula, iSup_congr hcell]
  refine le_antisymm (iSup_le fun j => le_iSup f _) (iSup_le fun m => ?_)
  by_cases hm : -(c.R : ℤ) ≤ m ∧ m ≤ c.R
  · refine le_iSup_of_le ⟨(c.R - m).toNat, by omega⟩ (le_of_eq (congrArg f ?_))
    simp; omega
  · rcases not_and_or.1 hm with hm | hm
    · simp only [hf]; rw [step_eq_bot_above_range c.pair_snd_has_int_bound (by omega)]; simp
    · simp only [hf]; rw [step_eq_bot_above_range c.int (by omega), step_eq_bot_above_range c.int (by omega)]; simp

section Cells
variable {c c' : pair_with_step_bound M} {m : ℤ} (hz : c'.z = c.z.translate_step m) (hz' : c'.z' = c.z'.translate_step (-m))
include hz hz'

omit hz' in
private theorem z_shift_by_m (k : ℤ) : approx_star c'.z k = approx_star c.z (k - m) := by
  simp only [approx_star, hz, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, Int.cast_sub]

omit hz in
private theorem z'_shift_by_m (k : ℤ) : approx_star c'.z' k = approx_star c.z' (k + m) := by
  simp only [approx_star, hz', step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, Int.cast_add, sub_neg_eq_add]

omit hz hz' in
private theorem index_shift_invariant {s s' : ℤ → M.Sub Unit} {n : ℕ} {N N' : ℤ}
    (h : ∀ i : ℕ, s (N - i) = s' (N' - i)) :
    holds_for_small_eta s n N = holds_for_small_eta s' n N' := by
  unfold holds_for_small_eta; congr 1; funext i; exact h i

theorem depends_only_on_z_zprime_shifted_submodule_hilbert_sieve_2 (hg : g.det ≠ 0) (𝔟 : integral_element_structure M) : lead_from_matrix 𝔟 g c' = lead_from_matrix 𝔟 g c := by
  have key (n : ℕ) (N : ℤ) (h₀ : (c'.R : ℤ) ≤ N) (h₁ : N + c'.R < n) (h₂ : (c.R : ℤ) ≤ N - m)
      (h₃ : N - m + c.R < n) : lead_from_matrix 𝔟 g c' = lead_from_matrix 𝔟 g c := by
    rw [← lead_graded_equals_module 𝔟 hg h₀ h₁, ← lead_graded_equals_module 𝔟 hg h₂ h₃]
    have e (k : ℤ) : holds_for_small_eta (approx_star c'.z) n k = holds_for_small_eta (approx_star c.z) n (k - m) :=
      index_shift_invariant fun i => by rw [z_shift_by_m hz]; congr 1; ring
    have e₃ : sup_of_scaled_elements c' n N = sup_of_scaled_elements c n (N - m) :=
      index_shift_invariant fun i => by simp only [z_shift_by_m hz, z'_shift_by_m hz']; ring_nf
    unfold lead main_result; rw [e, e, e₃, add_sub_right_comm]
  exact key (2 * (c'.R + c.R + m.natAbs) + 1) (c'.R + c.R + m.natAbs)
      (by omega) (by omega) (by omega) (by omega)

theorem swap_invariant (S : M.Sub Unit) : (swap c').chain_equals Unit S = (swap c).chain_equals Unit S := by
  rw [as_supremum_formula, as_supremum_formula]
  refine ((Equiv.addRight m).iSup_congr fun k => ?_)
  simp only [swap, Equiv.coe_addRight, z_shift_by_m hz, z'_shift_by_m hz']
  ring_nf

theorem evaluation_independent_of_c (hg : g.det ≠ 0) (𝔟 : integral_element_structure M) : 𝔟.proj_map_x g c' = 𝔟.proj_map_x g c := by
  rw [step_map_eq_swap_step, step_map_eq_swap_step, depends_only_on_z_zprime_shifted_submodule_hilbert_sieve_2 hz hz' hg, swap_invariant hz hz']
end Cells

theorem depends_only_on_z_zprime_shifted_submodule_hilbert_sieve_3 (hg : g.det ≠ 0) (𝔟 : integral_element_structure M) {c c' : pair_with_step_bound M} (hz : c'.z = c.z)
    (hz' : c'.z' = c.z') :
    𝔟.proj_map_x g c' = 𝔟.proj_map_x g c :=
  evaluation_independent_of_c (m := 0) (by simp [hz]) (by simp [hz']) hg 𝔟

theorem zero_chain_eq (hg : g.det ≠ 0) (𝔟 : integral_element_structure M) {c : pair_with_step_bound M} (hz : c.z = 0) : 𝔟.proj_map_x g c =
    𝔟.box_sum_over_finite_set (matrix_to_pair g) := by
  obtain ⟨c₀, h₁, h₂, h₃⟩ : ∃ c₀ : pair_with_step_bound M, c₀.z = c.z ∧ c₀.z' = c.z' ∧ c₀.R = 0 :=
    ⟨⟨c.z, c.z', 0, c.weight_inverse_exists, by rw [hz]; exact is_step_function_matrix_step_filtration_foundations.integrable_zero_2⟩, rfl, rfl, rfl⟩
  rw [depends_only_on_z_zprime_shifted_submodule_hilbert_sieve_3 hg 𝔟 (c := c₀) (c' := c) h₁.symm h₂.symm]
  obtain ⟨z, z', R, h_le_two_s_minus_t, hi⟩ := c₀
  have hi' := pair_with_step_bound.pair_snd_has_int_bound ⟨z, z', R, h_le_two_s_minus_t, hi⟩
  simp only at h₃ hi'; subst h₃
  have t₀' : z'.step 0 = ⊤ := by simpa using hi'.2.1
  have e₀ := matrix_transform_commutes_with_pointwise_evaluation (M := M) (0 : Fin 1)
  simp only [Fin.val_zero] at e₀
  have hcell : 𝔟.div_nat_map g z 0 0 = 𝔟.box_sum_over_finite_set (matrix_to_pair g) := by
    rw [← integral_element_structure.map_one_action_eq 𝔟 hg]
    refine le_antisymm (injective_order fun w hw => ?_) (injective_order fun w hw => ?_)
    · obtain ⟨x, hx, -, hw⟩ := (mem_step_filter_characterization (j := ⟨0, by omega⟩)).1 hw
      rw [step_eq_bot_above_range hi (by simp), carrier_bot_iff_eq_zero, sub_eq_zero] at hw
      exact map_sub_carrier_iff_exists_preimage.2 ⟨x, hx, by rw [e₀]; exact hw.symm⟩
    · obtain ⟨x, hx, rfl⟩ := map_sub_carrier_iff_exists_preimage.1 hw
      refine (mem_step_filter_characterization (j := ⟨0, by omega⟩)).2 ⟨x, hx, fun i => ?_, ?_⟩
      · rw [step_eq_top_below_range hi (by simp)]; exact carrier_top_is_universal _
      · rw [step_eq_bot_above_range hi (by simp), carrier_bot_iff_eq_zero, e₀]; exact sub_self _
  unfold integral_element_structure.proj_map_x; dsimp only
  refine le_antisymm (iSup_le fun ⟨j, hj⟩ => ?_) (le_iSup_of_le ⟨0, by omega⟩ ?_)
  · obtain rfl : j = 0 := by omega
    simp [t₀', hcell]
  · simp [t₀', hcell]

section triangular_matrix_determinant_coefficient_number_field_approximation_and_witt_vectors
variable {e : ℕ} {T : Matrix (Fin e) (Fin e) K} (hT : ∀ i k, i < k → T i k = 0) {y : Fin e → M.W}
  {U : Submodule K M.W} {i : Fin e}
include hT

private theorem minus_smul_in_U (h : ∀ k < i, y k ∈ U) : multiplicative_action_instance M.W T y i - T i i • y i ∈ U := by
  rw [mulVec_apply_x, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  refine U.sum_mem fun k hk => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hk | hk
  · exact U.smul_mem _ (h k hk)
  · rw [hT i k hk, zero_smul]; exact U.zero_mem

private theorem in_U (h : ∀ k ≤ i, y k ∈ U) : multiplicative_action_instance M.W T y i ∈ U := by
  simpa using U.add_mem (minus_smul_in_U hT fun k hk => h k hk.le) (U.smul_mem (T i i) (h i le_rfl))
end triangular_matrix_determinant_coefficient_number_field_approximation_and_witt_vectors

private theorem formula_shifted_submodule_hilbert_sieve {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (e : ℕ) (i k : Fin e) :
    left_J_negation τ e i k = if (k : ℕ) ≤
        i then τ 0 0 ^ (k : ℕ) * (matrix_row_to_poly τ 1 ^ (e - 1 - k)).coeff (i - k) else 0 := by
  have hl : matrix_row_to_poly τ 0 = C (τ 0 0) * X := by simp [matrix_row_to_poly, h]
  simp only [left_J_negation, hl, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem upper_triangular_matrix_entry_bound {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (hτ : τ.det ≠ 0)
    (hg : g.det ≠ 0)
    (𝔟 : integral_element_structure M) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) : 𝔟.div_nat_map (τ * g) z R j ≤ 𝔟.div_nat_map g z R j :=
        by
  have h_card_bound_47 : (τ * g).det ≠ 0 := by simp [hτ, hg]
  simp [Matrix.det_fin_two, h] at hτ
  conv_lhs => unfold integral_element_structure.div_nat_map
  refine sup_le ?_ le_sup_right
  have hmono := integral_element_structure.monotone_truncation_map 𝔟 h_card_bound_47 (2 * R + 1)
  rw [integral_element_structure.cons_vector, inf_comm, valued_complete_lattice.inf_distrib_iSup_directed hmono.directed_le, finite_strict_complete_distance.map_sup_commutes]
  refine iSup_le fun e => (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _
      (inf_le_inf_left _ (hmono (Nat.le_add_right e (2 * R + 1))))).trans ?_
  have hE : 2 * R + 1 ≤ e + (2 * R + 1) := Nat.le_add_left _ _
  refine injective_order fun w hw => ?_
  obtain ⟨x, ⟨hxD, a, ha, rfl⟩, rfl⟩ := map_sub_carrier_iff_exists_preimage.1 hw
  set T := left_J_negation τ (e + (2 * R + 1)) with newton_map
  replace ha : multiplicative_action_instance M.W (left_J_negation g _) (multiplicative_action_instance M.W T a) ∈ (𝔟.b _).1 := by rwa [witt_matrix_action_mul, ← mul_anti]
  have hT : ∀ i k, i < k → T i k = 0 :=
      fun i k hik => by simp [newton_map, formula_shifted_submodule_hilbert_sieve h, not_le.2 hik]
  set J : Fin (e + (2 * R + 1)) := Fin.castLE hE j
  set c := T J J with h_c_def
  have hc : c ≠ 0 := by
    simp [h_c_def, newton_map, formula_shifted_submodule_hilbert_sieve h, coeff_zero_eq_eval_zero, matrix_row_to_poly, hτ]
  have hx : ∀ i : Fin (2 * R + 1), multiplicative_action_instance M.W (trunc K _ _) a i = a (Fin.castLE hE i) :=
      fun i => by rw [trunc_cast_identity hE]
  have x_in_support : ∀ i :
      Fin (2 * R + 1), a (Fin.castLE hE i) ∈ (z.step (R - i + if (i : ℕ) < j then 1 else 0)).submodule_of_sub :=
    fun i => by rw [← hx]; exact (pi_mem_iff_forall _ _).1 hxD i
  have tag_of : ∀ k i : ℕ, k ≤ i → (R - i + if i < (j : ℕ) then 1 else 0 : ℝ) ≤ R - k + if k <
      (j : ℕ) then 1 else 0 := by
    intro k i hki; have : (k : ℝ) ≤ i := Nat.cast_le.2 hki
    split_ifs <;> linarith
  have hA : ∀ i : Fin (2 * R + 1), multiplicative_action_instance M.W (trunc K _ _) (multiplicative_action_instance M.W T a) i ∈
      (z.step (R - i + if (i : ℕ) < j then 1 else 0)).submodule_of_sub := fun i => by
    rw [trunc_cast_identity hE]; beta_reduce
    refine in_U hT fun k hk => ?_
    exact sub_le_implies_sub_le (z.anti (tag_of k i hk)) (x_in_support ⟨k, lt_of_le_of_lt hk i.2⟩)
  have hB : multiplicative_action_instance M.W T a J - c • a J ∈ (z.step (R - j + 1)).submodule_of_sub := by
    refine minus_smul_in_U hT fun k hk => ?_
    have hk' : (k : ℕ) < j := hk
    have := x_in_support ⟨k, by have := j.2; omega⟩
    simp only [hk', ↓reduceIte] at this
    exact sub_le_implies_sub_le (z.anti (by have : (k : ℝ) < j := Nat.cast_lt.2 hk'; linarith)) this
  have hy : multiplicative_action_instance M.W (trunc K _ _) (multiplicative_action_instance M.W T a) ∈ (𝔟.cons_vector g (2 * R + 1)).1 := by
    rw [integral_element_structure.cons_vector]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (le_iSup (fun e' => ((𝔟.b e').preimage_2 (left_J_negation g e')).map (trunc K _ e'))
      (e + (2 * R + 1))) (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨_, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.2 ha, rfl⟩)
  unfold integral_element_structure.div_nat_map
  rw [matrix_transform_commutes_with_pointwise_evaluation, hx]
  refine mem_sup_iff_exists_sub_submodule_lattice_operations_3.2 ⟨multiplicative_action_instance M.W (submodule_finite_support_basis K _ j) (c⁻¹ • multiplicative_action_instance M.W (trunc K _ _) (multiplicative_action_instance M.W T a)) (),
    map_sub_carrier_iff_exists_preimage.2 ⟨_,
        ⟨Submodule.smul_mem _ _ hy, (pi_mem_iff_forall _ _).2 fun i => Submodule.smul_mem _ c⁻¹ (hA i)⟩,
            rfl⟩, ?_⟩
  rw [matrix_transform_commutes_with_pointwise_evaluation, Pi.smul_apply, trunc_cast_identity hE]
  convert Submodule.smul_mem _ (-c⁻¹) hB using 1
  simp [smul_sub, smul_smul, hc]
  abel

theorem scalar_row_invariance (hg : g.det ≠ 0) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (𝔟 : integral_element_structure M) (c : pair_with_step_bound M) : 𝔟.proj_map_x g' c = 𝔟.proj_map_x g c := by
  have three_way_shifted_sum {u v : Matrix (Fin 2) (Fin 2) K} {b : K} (hu : u.det ≠ 0) (boolean_component_weight : v.det ≠ 0)
      (hvu : v 0 = b • u 0)
      (j : Fin (2 * c.R + 1)) : 𝔟.div_nat_map v c.z c.R j ≤ 𝔟.div_nat_map u c.z c.R j := by
    have hu' := hu.isUnit
    have e : v * u⁻¹ * u = v := Matrix.nonsing_inv_mul_cancel_right _ _ hu'
    have height_zero_one_bound_2 : (v * u⁻¹) 0 1 = 0 := by
      have cons_le_sum_pairs : ∀ k, v 0 k = b * u 0 k := fun k => by rw [hvu]; rfl
      rw [Matrix.mul_apply]
      simp_rw [cons_le_sum_pairs, mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hu']
      simp
    have differentiability_of_matrix_determinant : (v * u⁻¹).det ≠ 0 := left_ne_zero_of_mul (b := u.det) (by rwa [← Matrix.det_mul, e])
    simpa [e] using upper_triangular_matrix_entry_bound height_zero_one_bound_2 differentiability_of_matrix_determinant hu 𝔟 c.z j
  have ha : a ≠ 0 := by
    rintro rfl; apply hg'
    simp [Matrix.det_fin_two, congrFun h 0, congrFun h 1]
  have h' : g 0 = a⁻¹ • g' 0 := by simp [h, smul_smul, ha]
  unfold integral_element_structure.proj_map_x
  exact iSup_congr fun j => congrArg (· ⊓ _) (le_antisymm (three_way_shifted_sum hg hg' h j) (three_way_shifted_sum hg' hg h' j))

end matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
end entropy_decomposition_determinant
