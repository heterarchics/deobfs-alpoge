module

public import Proofs.fourier_modular_norm
public import Proofs.projective_label_discriminant
public import Proofs.modular_discriminant_transform
public import Proofs.gauss_sum_series

@[expose] public section

namespace modular_forms_core.E
open valuation_height_bounds_3 hiding cocycle_type good_coefficient_system cocycle_eval triple_product_valuation_height_bounds_5 log_series_term single_log_series weighted_cocycle_sum main_expression_two_var eisenstein_series_factor
  quadratic_exponent_sum main_formula exponent_a exponent_b eisenstein_product_def p_trace_formula modified_coefficient determinant_sum structure_pseudo_modular_data
open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : subgroup_type p → mat2_zmod_p p → ℍ → ℂ} {ψ : subgroup_type p}

theorem eisenstein_series_equals_normalized_div_discriminant (l : projective_label p) (τ : ℍ) : normalized_eisenstein l τ = discriminant_transform l τ / ModularForm.discriminant τ := by
  cases l <;> simp [normalized_eisenstein, discriminant_modular_form_valuation_height_bounds_5, level_matrix, discriminant_transform]

theorem lattice_invariant_identity (l : projective_label p) : level_factor (level_matrix l) = label_weight l := by
  cases l <;> simp [level_factor, level_matrix, label_weight]

theorem eisenstein_series_nonvanishing (l : projective_label p) (τ : ℍ) : normalized_eisenstein l τ ≠ 0 :=
  eisenstein_series_equals_normalized_div_discriminant l τ ▸ div_ne_zero (theta_series_nonzero_eisenstein_series_modular_forms l τ) (ModularForm.discriminant_ne_zero τ)

theorem eisenstein_series_smooth (l : projective_label p) : MDiff (normalized_eisenstein l) := by
  rw [funext (eisenstein_series_equals_normalized_div_discriminant l), UpperHalfPlane.mdifferentiable_iff]
  exact (UpperHalfPlane.mdifferentiable_iff.1 (theta_series_mdiff l)).div
    (UpperHalfPlane.mdifferentiable_iff.1 CuspForm.discriminant.holo') fun _ _ => ModularForm.discriminant_ne_zero _

theorem theta_series_nonvanishing_eisenstein_series_modular_forms (n : Option (ZMod p) → ℕ) (τ : ℍ) : product_over_levels n τ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (eisenstein_series_nonvanishing l τ)

theorem theta_series_smooth (n : Option (ZMod p) → ℕ) : MDiff (product_over_levels n) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact DifferentiableOn.fun_finset_prod fun l _ => (UpperHalfPlane.mdifferentiable_iff.1 (eisenstein_series_smooth l)).pow _

theorem theta_series_multiplicative (n n' : Option (ZMod p) → ℕ) (τ : ℍ) : product_over_levels (n + n') τ = product_over_levels n τ * product_over_levels n' τ := by
  simp [product_over_levels, pow_add, Finset.prod_mul_distrib]

theorem weight_additive_eisenstein_series_modular_forms (n n' : Option (ZMod p) → ℕ) : weighted_level_sum (n + n') = weighted_level_sum n + weighted_level_sum n' := by
  simp [weighted_level_sum, add_mul, Finset.sum_add_distrib]

theorem theta_series_product_formula (n : projective_label p → ℕ) (τ : ℍ) : (p : ℂ) ^ (12 * n none) * product_over_levels n τ = ∏ l, normalized_discriminant_ratio l τ ^ n l := by
  simp only [product_over_levels, Fintype.prod_option, normalized_discriminant_ratio, eisenstein_series_equals_normalized_div_discriminant, ↓reduceIte, reduceCtorEq, pow_zero, one_mul,
    mul_div_assoc, mul_pow, pow_mul, mul_assoc, one_pow]

theorem sl2z_reduction_nonsingular (g : SL(2, ℤ)) : (subgroup_map p g.1).det ≠ 0 := by simp [H.reduction_mod_N_preserves_det]

theorem theta_series_sl2z_invariance (g : SL(2, ℤ)) {n n' : projective_label p → ℕ} (h : ∀ l, n' (matrix_act_on_label (subgroup_map p g.1) l) = n l) (τ : ℍ) :
    (p : ℂ) ^ (12 * n' none) * product_over_levels n' (g • τ) = (p : ℂ) ^ (12 * n none) * product_over_levels n τ := by
  rw [theta_series_product_formula, theta_series_product_formula, ← (reduction_mod_p_bijective (sl2z_reduction_nonsingular g)).prod_comp]
  simp only [h, sl2z_action_invariance_eisenstein_series_modular_forms]

theorem matrix_construction_none_case (k : Fin 2) (u : Fin 2 → ZMod p) :
    transformed_vector_eisenstein_series_modular_forms k none u = if k = 0 then !![0, u 0; 0, u 1] else !![u 1, -u 0; 0, 0] := by
  unfold transformed_vector_eisenstein_series_modular_forms
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [level_matrix, adjugate_fin_two, vecMulVec_apply, one_apply]

theorem matrix_construction_some_case (k : Fin 2) (κ : ZMod p) (u : Fin 2 → ZMod p) :
    transformed_vector_eisenstein_series_modular_forms k (some κ) u = if k = 0 then !![u 0, u 0 * κ; u 1, u 1 * κ] else !![u 1 * κ, -(u 0 * κ); -u 1, u 0] := by
  unfold transformed_vector_eisenstein_series_modular_forms
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [level_matrix, adjugate_fin_two, vecMulVec_apply]

theorem matrix_construction_singular (k : Fin 2) (l : projective_label p) (u : Fin 2 → ZMod p) : (transformed_vector_eisenstein_series_modular_forms k l u).det = 0 := by
  cases l <;> simp only [matrix_construction_none_case, matrix_construction_some_case] <;> split_ifs <;> rw [det_fin_two_of] <;> ring

theorem matrix_construction_nonzero_for_nonzero_vector (k : Fin 2) (l : projective_label p) {u : Fin 2 → ZMod p} (hu : u ≠ 0) : transformed_vector_eisenstein_series_modular_forms k l u ≠ 0 := by
  intro h
  refine hu ?_
  have a := congrFun (congrFun h 0) 0
  have b := congrFun (congrFun h 0) 1
  have c := congrFun (congrFun h 1) 0
  have d := congrFun (congrFun h 1) 1
  ext i
  cases l <;> simp only [matrix_construction_none_case, matrix_construction_some_case] at a b c d <;> split_ifs at a b c d <;> fin_cases i <;> simp_all

theorem matrix_construction_linear_in_scalar (k : Fin 2) (l : projective_label p) (a : ZMod p) (u : Fin 2 → ZMod p) : transformed_vector_eisenstein_series_modular_forms k l (a • u) = a • transformed_vector_eisenstein_series_modular_forms k l u := by
  cases l <;> simp only [matrix_construction_none_case, matrix_construction_some_case] <;> split_ifs <;> simp [mul_assoc]

theorem adjugate_matrix_0_is_matrix_1 (l : projective_label p) (u : Fin 2 → ZMod p) : (transformed_vector_eisenstein_series_modular_forms 0 l u).adjugate = transformed_vector_eisenstein_series_modular_forms 1 l u := rfl
theorem adjugate_matrix_1_is_matrix_0 (l : projective_label p) (u : Fin 2 → ZMod p) : (transformed_vector_eisenstein_series_modular_forms 1 l u).adjugate = transformed_vector_eisenstein_series_modular_forms 0 l u := subgroup_type.adjugate_adjugate_eq_self_double_coset_submodule_action _

theorem wt_smul_transference_main (i y : ℕ) (U : Sub p) {a : ZMod p} (ha : a ≠ 0) (X : mat2_zmod_p p) (m : ℝ) :
    wt i y U (a • X) m = wt i y U X m := by
  have h : is_orthogonal_family U (a • X) ↔ is_orthogonal_family U X :=
    ⟨H.membership_invariant_under_scaling ha, fun h => H.membership_invariant_under_scaling (inv_ne_zero ha) (by rwa [smul_smul, inv_mul_cancel₀ ha, one_smul])⟩
  classical
  exact congrArg₂ (· + ·) (if_congr (U.smul_mem_iff ha) rfl rfl) (if_congr h rfl rfl)

theorem weight_invariant_under_gauge_transform (i y : ℕ) (U : Sub p) {g h : mat2_zmod_p p} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (X : mat2_zmod_p p) (m : ℝ) :
    wt i y (map_scalar_mult g h U) (g * X * h) m = wt i y U X m := by
  classical
  exact congrArg₂ (· + ·) (if_congr (H.mem_image_iff_preimage_mem hg hh) rfl rfl) (if_congr (H.double_coset_invariant hg hh) rfl rfl)

theorem good_coefficient_system.c_invariant_under_scalar_on_singular (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) {X : mat2_zmod_p p} (hX : X.det = 0)
    {a : ZMod p} (ha : a ≠ 0) : c ψ 0 (a • X) = c ψ 0 X := by
  by_cases h0 : X = 0
  · rw [h0, smul_zero]
  have h := (H.2.2 ψ hψ).2.2.2.2.2.1
  exact Int.cast_injective (α := ℝ) 
    (by rw [h _ (by simp [hX]) (smul_ne_zero ha h0), h _ hX h0]; exact congrArg _ (wt_smul_transference_main _ _ ψ ha X 0))

theorem good_coefficient_system.equals_c_on_basis_vector (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) (k : Fin 2) (l : projective_label p) :
    (card_le_pow_self k c ψ l : ℤ) = c ψ 0 (transformed_vector_eisenstein_series_modular_forms k l ![1, 0]) := by
  refine Int.toNat_of_nonneg (Int.cast_nonneg_iff (R := ℝ).1 ?_)
  rw [(H.2.2 ψ hψ).2.2.2.2.2.1 _ (matrix_construction_singular _ _ _) (matrix_construction_nonzero_for_nonzero_vector _ _ (by simp))]
  exact mul_nonneg (Nat.cast_nonneg _) (wt_nonneg_algebraic_number_theory_minkowski _ _ _ _ _)

theorem good_coefficient_system.real_equals_N0_times_weight (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) (k : Fin 2) (l : projective_label p) :
    (card_le_pow_self k c ψ l : ℝ) = N₀ * wt t.1 t.2 ψ (transformed_vector_eisenstein_series_modular_forms k l ![1, 0]) 0 := by
  rw [← (H.2.2 ψ hψ).2.2.2.2.2.1 _ (matrix_construction_singular _ _ _) (matrix_construction_nonzero_for_nonzero_vector _ _ (by simp)), ← H.equals_c_on_basis_vector hψ, Int.cast_natCast]

theorem relation_preserved_under_gauge_transform (U : Sub p) {g h : mat2_zmod_p p} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (X : mat2_zmod_p p) :
    subgroup_type.submodule_bound_def (map_scalar_mult g h U) (g * X * h) ↔ subgroup_type.submodule_bound_def U X := by
  have e : Module.finrank (ZMod p) (map_scalar_mult g h U) = Module.finrank (ZMod p) U :=
    (Submodule.equivMapOfInjective _ (LinearMap.injective_iff_surjective.2 fun A => ⟨_, H.conjugation_identity_sl2z_counting_bounds hg hh A⟩)
      U).finrank_eq.symm
  simp only [subgroup_type.submodule_bound_def, H.mem_image_iff_preimage_mem hg hh, H.double_coset_invariant hg hh, e]

theorem ext_invariance_under_matrix_conjugation {k : Fin 2} {l l' : projective_label p} {g h A : mat2_zmod_p p} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (hA : A.det ≠ 0)
    (e : ∀ u, g * transformed_vector_eisenstein_series_modular_forms k l u * h = transformed_vector_eisenstein_series_modular_forms k l' (A *ᵥ u)) (ψ : subgroup_type p) : ext k (map_scalar_mult g h ψ) N₀ l' = ext k ψ N₀ l := by
  classical
  unfold ext
  refine if_congr ⟨fun ⟨u, a, b⟩ => ?_, fun ⟨u, a, b⟩ =>
    ⟨A *ᵥ u, fun z => a (eq_zero_of_mulVec_eq_zero hA z), e u ▸ (relation_preserved_under_gauge_transform ψ hg hh _).2 b⟩⟩ rfl rfl
  have r : A *ᵥ (A⁻¹ *ᵥ u) = u := by rw [mulVec_mulVec, mul_nonsing_inv _ hA.isUnit, one_mulVec]
  exact ⟨A⁻¹ *ᵥ u, fun z => a (by rw [← r, z, mulVec_zero]), (relation_preserved_under_gauge_transform ψ hg hh _).1 (by rwa [e, r])⟩

theorem good_coefficient_system.invariance_under_conjugation (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) {k : Fin 2} {l l' : projective_label p} {g h A : mat2_zmod_p p}
    (hg : g.det ≠ 0) (hh : h.det ≠ 0) (hA : A.det ≠ 0) (h0 : A 1 0 = 0)
    (e : ∀ u, g * transformed_vector_eisenstein_series_modular_forms k l u * h = transformed_vector_eisenstein_series_modular_forms k l' (A *ᵥ u)) : card_le_pow_self k c (map_scalar_mult g h ψ) l' = card_le_pow_self k c ψ l := by
  have a : A 0 0 ≠ 0 := fun z => hA (by simp [det_fin_two, z, h0])
  have r : A *ᵥ ![1, 0] = A 0 0 • ![1, 0] := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h0]
  refine Nat.cast_injective (R := ℝ) ?_
  rw [H.real_equals_N0_times_weight (ψ := map_scalar_mult g h ψ) (modular_forms_core.H.change_of_basis_preserves_property hg hh hψ), H.real_equals_N0_times_weight hψ]
  exact congrArg _ ((wt_smul_transference_main _ _ _ a _ 0).symm.trans (by rw [← matrix_construction_linear_in_scalar, ← r, ← e]; exact weight_invariant_under_gauge_transform _ _ ψ hg hh _ 0))

theorem left_mult_decomposition_exists {g : mat2_zmod_p p} (hg : g.det ≠ 0) (l : projective_label p) : ∃ a : ZMod p, a ≠ 0 ∧
    ∀ u, g * transformed_vector_eisenstein_series_modular_forms 1 l u * 1 = transformed_vector_eisenstein_series_modular_forms 1 (matrix_act_on_label g l) ((a • (1 : mat2_zmod_p p)) *ᵥ u) := by
  have k : ∀ l : projective_label p, ∃ ε : ZMod p, ε * ε = 1 ∧ ∀ u, transformed_vector_eisenstein_series_modular_forms 1 l u = ε • vecMulVec (projective_to_vector l) ![-u 1, u 0] := fun l => by
    cases l
    · exact ⟨-1, by simp, fun u => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [matrix_construction_none_case, projective_to_vector, vecMulVec_apply]⟩
    · exact ⟨1, by simp, fun u => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [matrix_construction_some_case, projective_to_vector, vecMulVec_apply, mul_comm]⟩
  obtain ⟨a, ha, e⟩ := matrix_projective_decomposition hg l
  obtain ⟨ε, h1, e1⟩ := k l
  obtain ⟨ε', h2, e2⟩ := k (matrix_act_on_label g l)
  refine ⟨ε * a * ε', mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul_eq_one h1) ha) (left_ne_zero_of_mul_eq_one h2),
    fun u => ?_⟩
  rw [smul_mulVec, one_mulVec, matrix_construction_linear_in_scalar, e1, e2, mul_one, Matrix.mul_smul, mul_vecMulVec, e, smul_vecMulVec, smul_smul,
    smul_smul, mul_assoc _ ε', h2, mul_one]

theorem diagonal_conjugation_factorization_eisenstein_series_modular_forms {s : ZMod p} (hs : s ≠ 0) (k : Fin 2) (l : projective_label p) : ∃ A : mat2_zmod_p p, A.det ≠ 0 ∧ A 1 0 = 0 ∧
    ∀ u, !![1, 0; 0, s⁻¹] * transformed_vector_eisenstein_series_modular_forms k l u * !![1, 0; 0, s] = transformed_vector_eisenstein_series_modular_forms k (l.map (· * s)) (A *ᵥ u) := by
  cases l
  · refine ⟨!![s, 0; 0, 1], by simpa using hs, rfl, fun u => ?_⟩
    simp only [Option.map, matrix_construction_none_case]
    split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [vecHead, vecTail] <;> field_simp
  · refine ⟨!![1, 0; 0, s⁻¹], by simpa using hs, rfl, fun u => ?_⟩
    simp only [Option.map, matrix_construction_some_case]
    split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [vecHead, vecTail] <;> field_simp

theorem ext0_invariant_under_left_mult {g : mat2_zmod_p p} (hg : g.det ≠ 0) : ext 0 (g * ψ) N₀ = ext 0 ψ N₀ :=
  funext fun l => ext_invariance_under_matrix_conjugation hg (by simp) hg (fun u => (mul_one _).trans (mul_vecMulVec _ _ _)) ψ

theorem ext1_invariant_under_left_mult {g : mat2_zmod_p p} (hg : g.det ≠ 0) (ψ : subgroup_type p) (l : projective_label p) :
    ext 1 (g * ψ) N₀ (matrix_act_on_label g l) = ext 1 ψ N₀ l := by
  obtain ⟨a, ha, e⟩ := left_mult_decomposition_exists hg l
  exact ext_invariance_under_matrix_conjugation hg (by simp) (by simpa using ha) e ψ

theorem good_coefficient_system.invariance_under_left_mult (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) {g : mat2_zmod_p p} (hg : g.det ≠ 0) (l : projective_label p) :
    card_le_pow_self 1 c (g * ψ) (matrix_act_on_label g l) = card_le_pow_self 1 c ψ l := by
  obtain ⟨a, ha, e⟩ := left_mult_decomposition_exists hg l
  exact H.invariance_under_conjugation hψ hg (by simp) (by simpa using ha) (by simp) e

theorem ext_invariance_under_diagonal_conjugation {s : ZMod p} (hs : s ≠ 0) (k l) :
    ext k (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) N₀ (Option.map (· * s) l) = ext k ψ N₀ l := by
  obtain ⟨A, a, -, e⟩ := diagonal_conjugation_factorization_eisenstein_series_modular_forms hs k l
  rw [subgroup_type.select_as_sum]
  exact ext_invariance_under_matrix_conjugation (by simpa using hs) (by simpa using hs) a e ψ

theorem good_coefficient_system.conjugation_invariance_of_weight (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) {s : ZMod p} (hs : s ≠ 0) (k l) :
    card_le_pow_self k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) (Option.map (· * s) l) = card_le_pow_self k c ψ l := by
  obtain ⟨A, a, b, e⟩ := diagonal_conjugation_factorization_eisenstein_series_modular_forms hs k l
  rw [subgroup_type.select_as_sum]
  exact H.invariance_under_conjugation hψ (by simpa using hs) (by simpa using hs) a b e

theorem bijective_index_scaling {s : ZMod p} (hs : s ≠ 0) : Function.Bijective (Option.map (· * s) : projective_label p → projective_label p) :=
  (Equiv.mulRight₀ s hs).optionCongr.bijective

theorem weight_invariant_under_index_scaling {s : ZMod p} (hs : s ≠ 0) {n n' : Option (ZMod p) → ℕ} (h : ∀ l, n' (l.map (· * s)) = n l) :
    weighted_level_sum n' = weighted_level_sum n := by
  rw [weighted_level_sum, ← (bijective_index_scaling hs).sum_comp]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h]
  cases l <;> simp [lattice_invariant_identity, label_weight]

theorem adjugate_preserves_relation_eisenstein_series_modular_forms (ψ : subgroup_type p) (X : mat2_zmod_p p) : subgroup_type.submodule_bound_def ψ.adjugate_image_submodule X.adjugate ↔ subgroup_type.submodule_bound_def ψ X :=
  or_congr (subgroup_type.map_adjugate_iff ψ X) (and_congr (Eq.congr_left (subgroup_type.map_preserves_finrank ψ)) (subgroup_type.adjugate_mem_image_iff ψ X))

theorem ext_symmetry_under_negation : ext 0 ψ.adjugate_image_submodule N₀ = ext 1 ψ N₀ ∧ ext 1 ψ.adjugate_image_submodule N₀ = ext 0 ψ N₀ := by
  classical
  exact ⟨funext fun l => if_congr (exists_congr fun u => and_congr_right' (adjugate_matrix_1_is_matrix_0 l u ▸ adjugate_preserves_relation_eisenstein_series_modular_forms ψ _)) rfl rfl,
    funext fun l => if_congr (exists_congr fun u => and_congr_right' (adjugate_preserves_relation_eisenstein_series_modular_forms ψ _)) rfl rfl⟩

theorem good_coefficient_system.weight_symmetry_under_involution (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) :
    card_le_pow_self 0 c ψ.adjugate_image_submodule = card_le_pow_self 1 c ψ ∧ card_le_pow_self 1 c ψ.adjugate_image_submodule = card_le_pow_self 0 c ψ ∧ card_le_pow_self 1 c ψ none = card_le_pow_self 0 c ψ none := by
  refine ⟨funext fun l => ?_, funext fun l => ?_, ?_⟩
  · rw [card_le_pow_self, ← adjugate_matrix_1_is_matrix_0, (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1, card_le_pow_self]
  · rw [card_le_pow_self, ← adjugate_matrix_0_is_matrix_1, (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1, card_le_pow_self]
  · rw [card_le_pow_self, card_le_pow_self, ← H.c_invariant_under_scalar_on_singular hψ (matrix_construction_singular _ _ _) (neg_ne_zero.2 one_ne_zero)]
    simp [matrix_construction_none_case]

theorem good_coefficient_system.sl2z_transform_weight_factor (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) (g : SL(2, ℤ)) (τ : ℍ) :
    (p : ℂ) ^ (12 * card_le_pow_self 0 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) none) *
      scaled_product_term 1 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) N₀ (g • τ) =
    (p : ℂ) ^ (12 * card_le_pow_self 0 c ψ none) * scaled_product_term 1 c ψ N₀ τ := by
  rw [← (H.weight_symmetry_under_involution hψ).2.2, ← (H.weight_symmetry_under_involution (hψ.left (sl2z_reduction_nonsingular g))).2.2, scaled_product_term, scaled_product_term, ← mul_assoc, ← mul_assoc,
    ← pow_add, ← pow_add, ← mul_add, ← mul_add]
  exact theta_series_sl2z_invariance g (n := card_le_pow_self 1 c ψ + ext 1 ψ N₀) (n' := card_le_pow_self 1 c (subgroup_map p g.1 * ψ) + ext 1 (subgroup_map p g.1 * ψ) N₀) (fun l => by
    rw [Pi.add_apply, Pi.add_apply, H.invariance_under_left_mult hψ (sl2z_reduction_nonsingular g), ext1_invariant_under_left_mult (sl2z_reduction_nonsingular g)]) τ

theorem power_series_weight_identity {T : ℂ} (hT : T ≠ 0) (n : projective_label p → ℕ) :
    T ^ (-weighted_level_sum n) = ∏ l, (T ^ ((p : ℤ) - label_weight l)) ^ n l := by
  have k : ∀ s : Finset (projective_label p), T ^ (-∑ l ∈ s, n l * ((level_factor (level_matrix l) : ℤ) - p)) =
      ∏ l ∈ s, (T ^ ((p : ℤ) - label_weight l)) ^ n l := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, neg_add, zpow_add₀ hT, ih, ← zpow_natCast, ← _root_.zpow_mul,
        lattice_invariant_identity]
      congr 2
      ring
  exact k _

theorem qparam_weight_product_formula (n : projective_label p → ℕ) (τ : ℍ) : qParam p τ ^ (-weighted_level_sum n) * product_over_levels n τ =
    ∏ l, (qParam p τ ^ ((p : ℤ) - label_weight l) * discriminant_transform l τ / ModularForm.discriminant τ) ^ n l := by
  rw [power_series_weight_identity (qParam_ne_zero _), product_over_levels, ← Finset.prod_mul_distrib]
  simp only [eisenstein_series_equals_normalized_div_discriminant, mul_div_assoc, mul_pow]

theorem has_sum_product_of_power_series {ι : Type} (s : Finset ι) {V : ι → PowerSeries (teichmuller_ring p)} {T : ℂ} {v : ι → ℂ}
    (h : ∀ i, HasSum (fun j => ((PowerSeries.coeff j (V i) : teichmuller_ring p) : ℂ) * T ^ j) (v i)) :
    HasSum (fun j => ((PowerSeries.coeff j (∏ i ∈ s, V i) : teichmuller_ring p) : ℂ) * T ^ j) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasSum_single (f := fun j => ((PowerSeries.coeff j (1 : PowerSeries (teichmuller_ring p)) :
      teichmuller_ring p) : ℂ) * T ^ j) 0 fun j hj => by simp [PowerSeries.coeff_one, hj]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have a := (h i).summable.norm
    have b := ih.summable.norm
    have k := (summable_norm_sum_mul_antidiagonal_of_summable_norm a b).of_norm.hasSum
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm a b, (h i).tsum_eq, ih.tsum_eq] at k
    convert k using 2 with j
    rw [PowerSeries.coeff_mul, AddSubmonoidClass.coe_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, MulMemClass.coe_mul]
    ring

theorem existence_of_weighted_power_series : ∃ V : (Option (ZMod p) → ℕ) → PowerSeries (teichmuller_ring p),
    (∀ n, IsUnit (PowerSeries.constantCoeff (V n)) ∧ ∀ τ : ℍ, HasSum (fun j =>
      ((PowerSeries.coeff j (V n) : teichmuller_ring p) : ℂ) * qParam p τ ^ j) (qParam p τ ^ (-weighted_level_sum n) * product_over_levels n τ)) ∧
    ∀ (σ : teichmuller_ring p ≃+* teichmuller_ring p) (s : ZMod p), s ≠ 0 → σ (std_add_char_instance p) = std_add_char_instance p ^ s.val →
      ∀ n n', (∀ l, n' (l.map (· * s)) = n l) → PowerSeries.map σ.toRingHom (V n) = V n' := by
  obtain ⟨V, h1, h2⟩ := qexp_existence_and_galois_equivariance (p := p)
  refine ⟨fun n => ∏ l, V l ^ n l, fun n => ⟨?_, fun τ => ?_⟩, fun σ s hs hσ n n' h => ?_⟩
  · rw [map_prod]
    exact IsUnit.prod_univ_iff.2 fun l => by rw [map_pow]; exact (h1 l).1.pow _
  · rw [qparam_weight_product_formula]
    exact has_sum_product_of_power_series _ fun l => by
      simpa only [Finset.prod_const, Finset.card_range] using has_sum_product_of_power_series (Finset.range (n l)) fun _ => (h1 l).2 τ
  · simp only
    rw [map_prod, ← (bijective_index_scaling hs).prod_comp fun l => V l ^ n' l]
    simp only [map_pow, h2 σ s hs hσ, h, mul_comm s]

theorem good_coefficient_system.modular_form_expansion_identity (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) (τ : ℍ) :
    Complex.exp (24 * single_log_series 0 c ψ τ) * qParam p τ ^ weighted_level_sum (card_le_pow_self 0 c ψ) =
      product_over_levels (card_le_pow_self 0 c ψ) τ * (ModularForm.discriminant τ / qParam p τ ^ p) ^ c ψ 0 0 := by
  have hT : qParam p (τ : ℂ) ≠ 0 := qParam_ne_zero _
  have hΔ := ModularForm.discriminant_ne_zero τ
  have hE := div_ne_zero hΔ (pow_ne_zero p hT)
  rw [← eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero _ hT), ← _root_.zpow_neg, mul_comm _ (_ ^ (-_)), ← mul_assoc,
    single_log_series, log_product_expansion_eisenstein_series_modular_forms _ (fun l => card_le_pow_self 0 c ψ l) (c ψ 0 0)
    (fun l => H.equals_c_on_basis_vector hψ 0 l ▸ (dvd_mul_left _ _).trans ((H.2.2 ψ hψ).2.2.1 _ _)) fun x => ?_,
    qparam_weight_product_formula, zpow_sub₀ hE, ← Nat.cast_sum, zpow_natCast, ← Finset.prod_pow_eq_pow_sum, mul_div_assoc',
    mul_div_right_comm, ← Finset.prod_div_distrib]
  · congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [zpow_natCast, ← div_pow, zpow_sub₀ hT, zpow_natCast, zpow_natCast]
    congr 1
    field_simp
  · simp only [H.equals_c_on_basis_vector hψ, ↓reduceIte, matrix_entry_valuation_height_bounds_5]
    push_cast
    generalize (x.1 : ZMod p) + 1 = a
    generalize x.2 = b
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · rw [if_pos ⟨ha, hb⟩, ha, hb]
        congr 1
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      · rw [if_neg (fun h => hb h.2), ← H.c_invariant_under_scalar_on_singular hψ (matrix_construction_singular _ _ _) hb]
        simp [ha, vector_to_projective, matrix_construction_none_case]
    · rw [if_neg (fun h => ha h.1), ← H.c_invariant_under_scalar_on_singular hψ (matrix_construction_singular _ _ _) ha]
      simp [ha, vector_to_projective, matrix_construction_some_case, mul_div_cancel₀]

end modular_forms_core.E
