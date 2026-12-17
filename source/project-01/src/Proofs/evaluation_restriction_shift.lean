import Proofs.lattice_approximation_construction_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace evaluation_restriction_shift_and_lift_properties

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n : ℕ}

def coord_change_map {N : ℕ} (E : product_finite_type → Fin (n + 1) → ZMod N) (T : Finset (Fin (n + 1))) : product_finite_type → T → ZMod N :=
  fun ω b => E ω b

theorem independence_from_predicate_split {N : ℕ} [NeZero N] {Δ : Type} {E : product_finite_type → Fin (n + 1) → ZMod N} {Z : product_finite_type → Δ} (hE : proper_analytic_action_data E)
    (h_indep_9 : Indep E Z) {T : Finset (Fin (n + 1))} {b : Fin (n + 1)} (hb : b ∉ T) :
    Indep (fun ω => E ω b) (computable_pair_computable_function_closure_5_2 (coord_change_map E T) Z) :=
  indep_swap_pair (proper_analytic_action_data.family_property_independence (E := fun α ω => E ω α) hE (i := fun t : T => t.1) fun t h => hb (h ▸ t.2))
    (h_indep_9.mono (fun _ _ e => congrArg (fun f : Fin (n + 1) → ZMod N => (f b, fun t : T => f t)) e) fun _ _ e => e)

theorem column_combination_preserves_property {N : ℕ} [NeZero N] {E : product_finite_type → Fin (n + 1) → ZMod N} (hE : proper_analytic_action_data E) (i : Fin n) (v : ℤ) :
    proper_analytic_action_data (polynomial_coefficient_update E i v) := by
  let f : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e e' => by
      funext a
      by_cases ha : a = i <;> simp [ha]
      ring
  have hs : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ : i.castSucc < i.succ).ne'
  have hf : Function.Surjective f := fun u => by
    refine ⟨fun b => (Fin.snoc u 0 : Fin (n + 1) → ZMod N) b -
      if b = i.castSucc then v * (Fin.snoc u 0 : Fin (n + 1) → ZMod N) i.succ else 0, ?_⟩
    funext a
    by_cases ha : a = i <;> simp [f, ha, hs, Fin.castSucc_inj]
  exact hE.comp (surj_hom_preserves_independence f hf)

variable {l : ℝ≥0} {η : ℝ} {D : dense_data_structure W}

theorem g_j_in_cone (L : step_finite_decomposition D η l) (embed_extended_into_augmented : probabilistic_independence_bounds.sieve_parameter_conditions p η l) {j : ℕ} (hj : j ≤ n) {E : product_finite_type → ZMod (p ^ n)}
    (hE : proper_analytic_action_data E) : is_nonpositive_on_special_set (epsilon_bound_lo η l • (L.G j).up n E) ∧ stabilizer_of_fixed_point E (epsilon_bound_lo η l • (L.G j).up n E) :=
  have h := ((L.good j).G_up_n_properties embed_extended_into_augmented hj).1
  ⟨(h.phi_satisfies_property E hE).smul _, cond_set_closed_smul (h.eqv.holds_operator_norm_indicator_properties hE) _⟩

theorem convolution_scaling_identity_evaluation_restriction_shift_and_lift_properties (sum_decomposition : sum_decomposition_by_erase) (h_linear_comb_dist : linear_combination_distributes_over_sum_lattice_approximation_construction_3) (L : step_finite_decomposition D η l) {k : ℕ} {c : Fin k → ℤ}
    {E : product_finite_type → Fin (n + 1) → ZMod (p ^ n)} {Δ : Type} {Z : product_finite_type → Δ} {y : Fin k → W.M.F} (J : Fin n → W.M.F)
    (left_kernel_of_one_minus_eps : ∀ a, J a = epsilon_bound_lo η l • (L.G (n - a)).up n fun ω => E ω a.castSucc) (embed_extended_into_augmented : probabilistic_independence_bounds.sieve_parameter_conditions p η l)
    (hc : Function.Injective fun a => (c a : ZMod p)) (hE : proper_analytic_action_data E) (h_indep_9 : Indep E Z) (hy : ∀ v, stabilizer_of_fixed_point Z (y v))
    (T : Finset (Fin n)) : morphism_evaluation_at_points p c (fun v => box_finset_sum T J ⊞₂ y v) 0 = (k : ℝ≥0) • box_finset_sum T J ⊞₂ morphism_evaluation_at_points p c y 0 := by
  have hunif : ∀ b : Fin (n + 1), proper_analytic_action_data fun ω => E ω b := fun b => proper_analytic_action_data.one_2 (E := fun α ω => E ω α) hE b
  have h_in_restrict_support : ∀ a, is_nonpositive_on_special_set (J a) ∧ stabilizer_of_fixed_point (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [left_kernel_of_one_minus_eps]; exact g_j_in_cone L embed_extended_into_augmented (Nat.sub_le n a) (hunif _)
  have hind : mutually_independent fun a (ω : product_finite_type) => E ω (Fin.castSucc a) :=
    (indep_pi_family_iff.1 (proper_analytic_action_data.sum_option_equiv (E := fun α ω => E ω α) hE (Fin.castSucc_injective n))).2
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by rw [map_intCast, map_intCast]; exact h))
  induction T using Finset.induction_on with
  | empty => simp [box_finset_sum]
  | insert a T ha ih =>
    have hi : Indep (fun ω => E ω a.castSucc) (computable_pair_computable_function_closure_5_2 (coord_change_map E (T.image Fin.castSucc)) Z) :=
      independence_from_predicate_split hE h_indep_9 (by simpa [Fin.castSucc_inj] using ha)
    have hT : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 (coord_change_map E (T.image Fin.castSucc)) Z) (box_finset_sum T J) := (config_range_nonempty_closed _).1.box_finset_sum fun b hb =>
      (h_in_restrict_support b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1 ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
    have hy' : ∀ v, stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 (coord_change_map E (T.image Fin.castSucc)) Z) (y v) := fun v =>
      (hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2
    have hH : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 (coord_change_map E (T.image Fin.castSucc)) Z) (morphism_evaluation_at_points p c y 0) := eval_preserves_valuation_condition hc' hy' 0
    rw [sum_decomposition hind (fun b => h_in_restrict_support b) (Finset.mem_insert_self a T), Finset.erase_insert ha]
    simp only [fun v => (isometry_and_assoc_independent hi (h_in_restrict_support a).1 (h_in_restrict_support a).2 hT (hy' v)).2.symm]
    rw [left_kernel_of_one_minus_eps a, h_linear_comb_dist L embed_extended_into_augmented (Nat.sub_le n a) hc (hunif _) hi (fun v => cond_set_closed_add hT (hy' v)) _ 0, ih, smul_sup_2,
      mul_smul, ← left_kernel_of_one_minus_eps a]
    exact (isometry_and_assoc_independent hi ((h_in_restrict_support a).1.smul k) (cond_set_closed_smul (h_in_restrict_support a).2 k) (cond_set_closed_smul hT k) hH).2

end evaluation_restriction_shift_and_lift_properties

open evaluation_restriction_shift_and_lift_properties in
theorem main_result_lattice_approximation_construction_2 (sum_decomposition : sum_decomposition_by_erase) (h_linear_comb_dist : linear_combination_distributes_over_sum_lattice_approximation_construction_3) (h_two_level_decomp : two_level_sum_decomposition_and_distance) : evaluation_restriction_shift_and_lift_properties := by
  intro p _ _ W _ n k l t η Δ D L c E Z y i embed_extended_into_augmented ht hη hk hlk hc hE h_indep_9 hy
  have hunif : ∀ b : Fin (n + 1), proper_analytic_action_data fun ω => E ω b := fun b => proper_analytic_action_data.one_2 (E := fun α ω => E ω α) hE b
  have opaque_X_property_from_group_data := i.isLt
  obtain ⟨O, hO⟩ : ∃ O : Finset (Fin n), ∀ a, a ∈ O ↔ a ≠ i ∧ (a : ℕ) ≠ i + 1 :=
    ⟨Finset.univ.filter fun a => a ≠ i ∧ (a : ℕ) ≠ i + 1, fun a => by simp⟩
  have hsucc : i.succ ∉ O.image Fin.castSucc := by
    simp only [Finset.mem_image, hO, not_exists, not_and]
    intro a ha e
    exact ha.2 (by simpa [Fin.ext_iff] using e)
  have hcast : i.castSucc ∉ insert i.succ (O.image Fin.castSucc) := by
    simp only [Finset.mem_insert, Finset.mem_image, hO, not_or, not_exists, not_and]
    exact ⟨(Fin.castSucc_lt_succ : i.castSucc < i.succ).ne, fun a ha e => ha.1 (Fin.castSucc_injective n e)⟩
  have h₁₂ : Indep (fun ω => E ω i.castSucc)
      (computable_pair_computable_function_closure_5_2 (fun ω => E ω i.succ) (computable_pair_computable_function_closure_5_2 (coord_change_map E (O.image Fin.castSucc)) Z)) :=
    (independence_from_predicate_split hE h_indep_9 hcast).mono (fun _ _ e => e) fun _ _ e =>
      Prod.ext (congrFun (Prod.ext_iff.1 e).1 ⟨i.succ, Finset.mem_insert_self _ _⟩)
        (Prod.ext (funext fun b => congrFun (Prod.ext_iff.1 e).1 ⟨b, Finset.mem_insert_of_mem b.2⟩)
          (Prod.ext_iff.1 e).2)
  have hind : Indep (computable_pair_computable_function_closure_5_2 (fun ω => E ω i.castSucc) fun ω => E ω i.succ)
      (computable_pair_computable_function_closure_5_2 (coord_change_map E (O.image Fin.castSucc)) Z) := (h₁₂.shift_assoc (independence_from_predicate_split hE h_indep_9 hsucc)).1
  have homogeneous_poly_norm_bound_variety_ideal_tools : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (fun ω => E ω i.castSucc) fun ω => E ω i.succ) :=
    indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hunif _, hunif _, h₁₂.mono (fun _ _ e => e) fun _ _ e => (Prod.ext_iff.1 e).1⟩
  obtain ⟨x, hx⟩ : ∃ x : ℤ → W.M.F, ∀ s, x s = epsilon_bound_lo η l • (L.G (n - (i + 1) + 1)).up n
      (linear_form_shift (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) s) ⊞₂
        epsilon_bound_lo η l • (L.G (n - (i + 1))).up n fun ω => E ω i.succ := ⟨_, fun _ => rfl⟩
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : Fin n → W.M.F, ∀ a, J a = epsilon_bound_lo η l • (L.G (n - a)).up n fun ω => E ω a.castSucc :=
    ⟨_, fun _ => rfl⟩
  have h_in_restrict_support : ∀ a, is_nonpositive_on_special_set (J a) ∧ stabilizer_of_fixed_point (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [left_kernel_of_one_minus_eps]; exact g_j_in_cone L embed_extended_into_augmented (Nat.sub_le n a) (hunif _)
  have hih_result : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 (coord_change_map E (O.image Fin.castSucc)) Z) (box_finset_sum O J) := (config_range_nonempty_closed _).1.box_finset_sum fun b hb =>
    (h_in_restrict_support b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1 ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
  have hln : ∀ v : ℤ, (fun ω => polynomial_coefficient_update E i v ω i) = linear_form_shift (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v :=
    fun v => by funext ω; simp [polynomial_coefficient_update, linear_form_shift]
  have h_stabilizer_2 : ∀ v, stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 (fun ω => E ω i.castSucc) fun ω => E ω i.succ) (x v) := fun v => by
    have hS := ((indep_pi_family_iff (E := fun a ω => polynomial_coefficient_update E i v ω a)).1 (column_combination_preserves_property hE i v)).1 i
    rw [hln] at hS
    rw [hx]
    refine cond_set_closed_add ((g_j_in_cone L embed_extended_into_augmented (by omega) hS).2.mono fun ω ω' e => ?_)
      ((g_j_in_cone L embed_extended_into_augmented (by omega) (hunif _)).2.mono fun _ _ e => (Prod.ext_iff.1 e).2)
    simp only [linear_form_shift, computable_pair_computable_function_closure_5_2, Prod.mk.injEq] at e ⊢
    rw [e.1, e.2]
  have hsplit : ∀ v : ℤ, is_nonpositive_on_special_set (x v) ∧ g_interpolation_def L n (polynomial_coefficient_update E i v) = x v ⊞₂ box_finset_sum O J := fun v => by
    obtain ⟨hS, term_tilxlf⟩ := (indep_pi_family_iff (E := fun a ω => polynomial_coefficient_update E i v ω a)).1 (column_combination_preserves_property hE i v)
    obtain ⟨upper_to_real_block, h_index_set_def⟩ : ∃ upper_to_real_block : Fin n → W.M.F, upper_to_real_block = fun a : Fin n => epsilon_bound_lo η l • (L.G (n - a)).up n fun ω => polynomial_coefficient_update E i v ω a :=
      ⟨_, rfl⟩
    have hm : ∀ a, is_nonpositive_on_special_set (upper_to_real_block a) ∧ stabilizer_of_fixed_point (fun ω => polynomial_coefficient_update E i v ω a) (upper_to_real_block a) := fun a => by
      rw [h_index_set_def]; exact g_j_in_cone L embed_extended_into_augmented (Nat.sub_le n a) (hS a)
    obtain ⟨𝒦, cone_indep_bounds, hmem, hN⟩ := exists_convex_set_containing_family term_tilxlf hm
    have interpolation_eq_sum : g_interpolation_def L n (polynomial_coefficient_update E i v) = box_finset_sum Finset.univ upper_to_real_block := by rw [h_index_set_def]; rfl
    have hon : upper_to_real_block i = epsilon_bound_lo η l • (L.G (n - (i + 1) + 1)).up n
        (linear_form_shift (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v) := by
      rw [h_index_set_def]; dsimp only
      rw [hln, show n - (↑i + 1) + 1 = n - ↑i by omega]
    have h_comap_bound : box_finset_sum O upper_to_real_block = box_finset_sum O J := by
      simp only [box_finset_sum]
      congr 1
      refine List.map_congr_left fun a ha => ?_
      rw [h_index_set_def, left_kernel_of_one_minus_eps]
      simp [polynomial_coefficient_update, ((hO a).1 (Finset.mem_toList.1 ha)).1]
    rw [interpolation_eq_sum, sum_decomposition term_tilxlf hm (Finset.mem_univ i)]
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · have hi' : (⟨i + 1, h⟩ : Fin n) ∈ Finset.univ.erase i :=
        Finset.mem_erase.2 ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      have h_prod_bound : (Finset.univ.erase i).erase ⟨i + 1, h⟩ = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO, ne_eq, Fin.ext_iff]
        tauto
      have h_sum_eq_6 : upper_to_real_block ⟨i + 1, h⟩ = epsilon_bound_lo η l • (L.G (n - (i + 1))).up n fun ω => E ω i.succ := by
        rw [h_index_set_def]
        simp only [polynomial_coefficient_update, show (⟨i + 1, h⟩ : Fin n) ≠ i by simp [Fin.ext_iff], ↓reduceIte]
        rfl
      have hxv : x v = upper_to_real_block i ⊞₂ upper_to_real_block ⟨i + 1, h⟩ := by rw [hx, hon, h_sum_eq_6]
      refine ⟨hxv ▸ hN _ (cone_indep_bounds.box _ (hmem i) _ (hmem _)), ?_⟩
      rw [sum_decomposition term_tilxlf hm hi', ← convex_hull_like_set.shift_assoc cone_indep_bounds (hmem i) (hmem _)
        (cone_structure_probabilistic_independence_bounds.box_finset_sum ⟨cone_indep_bounds.zero, cone_indep_bounds.smul, cone_indep_bounds.box⟩ fun a _ => hmem a), h_prod_bound, h_comap_bound, hxv]
    · have h_prod_bound : Finset.univ.erase i = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO]
        exact ⟨fun ha => ⟨ha, by have := a.isLt; omega⟩, And.left⟩
      have hxv : x v = upper_to_real_block i := by
        rw [hx, ← hon, show n - (↑i + 1) = 0 by omega, L.zero]
        simp only [reduction_structure_residue_map_module_structure.up, normed_smul_metric_space.norm_smul_zero, infop_zero_right]
      exact ⟨hxv ▸ hN _ (hmem i), by rw [h_prod_bound, h_comap_bound, hxv]⟩
  have v_le_bound_expr : ∀ (v : ℤ) (w : W.M.F), stabilizer_of_fixed_point Z w → g_interpolation_def L n (polynomial_coefficient_update E i v) ⊞₂ w = x v ⊞₂ (box_finset_sum O J ⊞₂ w) :=
    fun v w hw => by
      rw [(hsplit v).2]
      exact (isometry_and_assoc_independent hind (hsplit v).1 (h_stabilizer_2 v) hih_result (hw.mono fun _ _ e => (Prod.ext_iff.1 e).2)).2.symm
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by rw [map_intCast, map_intCast]; exact h))
  have hH : stabilizer_of_fixed_point Z (morphism_evaluation_at_points p c y 0) := eval_preserves_valuation_condition hc' hy 0
  have poly_arg_vanishes : ∀ v, stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 (coord_change_map E (O.image Fin.castSucc)) Z) (box_finset_sum O J ⊞₂ y v) := fun v =>
    cond_set_closed_add hih_result ((hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2)
  have h_lift_preserves_pair := h_two_level_decomp L embed_extended_into_augmented (by omega) hk hc homogeneous_poly_norm_bound_variety_ideal_tools hind poly_arg_vanishes hx 0
  have transition_matrix_existence : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [show (fun v => g_interpolation_def L n (polynomial_coefficient_update E i (c v)) ⊞₂ y v) = fun v => x (c v) ⊞₂ (box_finset_sum O J ⊞₂ y v) from
      funext fun v => v_le_bound_expr _ _ (hy v), h_lift_preserves_pair.1, convolution_scaling_identity_evaluation_restriction_shift_and_lift_properties sum_decomposition h_linear_comb_dist L J left_kernel_of_one_minus_eps embed_extended_into_augmented hc hE h_indep_9 hy O,
    v_le_bound_expr 0 _ (cond_set_closed_smul hH _), smul_sup_2, smul_sup_2, smul_smul, inv_mul_cancel₀ transition_matrix_existence, one_smul]
  refine (shift_isometry _ _ _ _).trans ?_
  rw [dist_self, add_zero,
    show x 0 = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • x 0 by rw [smul_smul, inv_mul_cancel₀ transition_matrix_existence, one_smul], ultrametric_quotient_smul_dist,
    NNReal.coe_inv, NNReal.coe_natCast]
  have h_k_le_d : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_eta_bound_6 : η * t ^ 2 ≤ 1 := by
    calc η * t ^ 2 ≤ t⁻¹ ^ 2 * t ^ 2 := by gcongr
      _ = 1 := by field_simp
  have hsq : dist (morphism_evaluation_at_points p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ^ 2 * t ^ 2 ≤ (2 * k) ^ 2 := by
    rw [h_lift_preserves_pair.2, hi_embedding, lo]
    have h_sq_le_sq : (l : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ l.2 hlk 2
    calc (((l : ℝ) * (1 + η / 2)) ^ 2 - ((l : ℝ) * (1 - η / 4)) ^ 2) * t ^ 2 =
          ((l : ℝ) ^ 2 * (η * t ^ 2)) * (3 / 2 + 3 * η / 16) := by ring
      _ ≤ ((l : ℝ) ^ 2 * 1) * 2 := mul_le_mul (mul_le_mul_of_nonneg_left h_eta_bound_6 (sq_nonneg _))
          (by linarith [embed_extended_into_augmented.eta_lt_quarter]) (by linarith [embed_extended_into_augmented.eta_pos]) (by positivity)
      _ ≤ (2 * k) ^ 2 := by nlinarith
  have iterated_deriv_eq : dist (morphism_evaluation_at_points p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ≤ 2 * k / t := by
    rw [le_div_iff₀ ht]
    nlinarith [dist_nonneg (x := morphism_evaluation_at_points p c (fun v => x (c v)) 0) (y := (k : ℝ≥0) • x 0)]
  calc (k : ℝ)⁻¹ * dist (morphism_evaluation_at_points p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ≤ (k : ℝ)⁻¹ * (2 * k / t) :=
        mul_le_mul_of_nonneg_left iterated_deriv_eq (by positivity)
    _ = 2 / t := by field_simp

end bounded_height_framework_2.E.lattice_approximation_construction
