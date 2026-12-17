import Proofs.witt_vector_fundamentals

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def witte_vector_constant_coeff (v : witt_vector_finsupp p) : ℕ →₀ algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := v.mapRange WittVector.constantCoeff (map_zero _)

private def zmod_to_witt_cast_hom (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)

private def witt_frobenius_linear_map (g : transfer_structure_congruence p m) : (ℕ →₀ algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →ₗ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] (ℕ →₀ algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
  Finsupp.linearCombination (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun l => (g.1 (single_finsupp_probabilistic_independence_bounds l)).mapRange (zmod_to_witt_cast_hom p m) (map_zero _)

private theorem zmod_cast_eq_val (x : ZMod (p ^ (m + 1))) : zmod_to_witt_cast_hom p m x = (x.val : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := by
  rw [zmod_to_witt_cast_hom, ZMod.castHom_apply, ZMod.cast_eq_val]

private theorem map_range_commutes_with_g (g : transfer_structure_congruence p m) (a : finsupp_zmod_p_pow p m) :
    witt_frobenius_linear_map g (a.mapRange (zmod_to_witt_cast_hom p m) (map_zero _)) =
        (g.1 a).mapRange (zmod_to_witt_cast_hom p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Finsupp.mapRange_add (map_add _), map_add, hx, hy, map_add,
        Finsupp.mapRange_add (map_add _)]
  | single l c =>
    rw [Finsupp.mapRange_single, witt_frobenius_linear_map, Finsupp.linearCombination_single]
    have : (Finsupp.single l c : finsupp_zmod_p_pow p m) = c • single_finsupp_probabilistic_independence_bounds l := by simp
    rw [this, map_smul]
    ext k
    simp [map_mul]

private theorem g_inv_g_eq_id (g : transfer_structure_congruence p m) (x : ℕ →₀ algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    witt_frobenius_linear_map g⁻¹ (witt_frobenius_linear_map g x) = x := by
  have : (witt_frobenius_linear_map g⁻¹).comp (witt_frobenius_linear_map g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l c => ?_
    have e : witt_frobenius_linear_map g (Finsupp.single l c) =
        c • (g.1 (single_finsupp_probabilistic_independence_bounds l)).mapRange (zmod_to_witt_cast_hom p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, LinearMap.id_apply, e, map_smul, map_range_commutes_with_g]
    have : (g⁻¹).1 (g.1 (single_finsupp_probabilistic_independence_bounds l)) = single_finsupp_probabilistic_independence_bounds l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    rw [this]
    ext k
    simp [Finsupp.single_apply]
  exact congrArg (fun f : (ℕ →₀ algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →ₗ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] (ℕ →₀ algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) => f x) this

private theorem reduce_commutes_with_constant_coeff (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p) : witte_vector_constant_coeff (apply_g_to_sum g v) =
    witt_frobenius_linear_map g (witte_vector_constant_coeff v) := by
  unfold witte_vector_constant_coeff
  rw [witt_frobenius_linear_map, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intros; simp),
    apply_g_to_sum]
  ext k
  simp only [Finsupp.mapRange_apply, Finsupp.sum_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun l _ => ?_
  rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, witt_vector_of_poly,
      Finsupp.mapRange_apply,
    Finsupp.mapRange_apply, map_mul, map_natCast, zmod_cast_eq_val]

private theorem witt_vector_nonzero_iff_coeff_nonzero (v : witt_vector_finsupp p) : v.witt_vector_is_unit_coeff ↔ witte_vector_constant_coeff v ≠ 0 := by
  constructor
  · rintro ⟨l, hl⟩ h
    have := (hl.map (WittVector.constantCoeff : witt_vector_over_Zp p →+* algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).ne_zero
    exact this (by simpa [witte_vector_constant_coeff] using DFunLike.congr_fun h l)
  · intro h
    obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 h
    exact ⟨l, WittVector.isUnit_of_coeff_zero_ne_zero _ (by simpa [witte_vector_constant_coeff] using hl)⟩

private theorem g_preserves_support_condition (g : transfer_structure_congruence p m) {v : witt_vector_finsupp p} (boolean_component_weight : v.witt_vector_is_unit_coeff) :
    (apply_g_to_sum g v).witt_vector_is_unit_coeff := by
  rw [witt_vector_nonzero_iff_coeff_nonzero] at boolean_component_weight ⊢
  intro h
  rw [reduce_commutes_with_constant_coeff] at h
  exact boolean_component_weight (by rw [← g_inv_g_eq_id g (witte_vector_constant_coeff v), h, map_zero])

private theorem index_ne_zero_x {A : Type} [Fintype A] (k : A) : decode_node A k ≠ 0 := Nat.succ_ne_zero _

private theorem reindex_at_position {A : Type} [Fintype A] (r : A → witt_vector_over_Zp p) (k : A) :
    finsupp_sum_from_function r (decode_node A k) = r k := by
  classical
  simp [finsupp_sum_from_function, Finsupp.finsetSum_apply, Finsupp.single_apply, (decode_node A).injective.eq_iff]

private theorem single_apply_outside_support {A : Type} [Fintype A] (r : A → witt_vector_over_Zp p) {l : ℕ}
    (hl : ∀ k, decode_node A k ≠ l) :
    finsupp_sum_from_function r l = 0 := by
  classical
  simp [finsupp_sum_from_function, Finsupp.finsetSum_apply, hl]

private theorem matrix_row_property {A σ : Type} [Fintype A] {w : Matrix σ A (witt_vector_over_Zp p)}
    (hw : matrix_submodule_retraction w) (α : σ) :
    (finsupp_sum_from_function (w α)).witt_vector_is_unit_coeff := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (hw.ne_zero α)
  exact ⟨decode_node A k, by rw [reindex_at_position]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hk⟩

private theorem zmod_val_lift_congruence (n : ℤ) :
    (p : witt_vector_over_Zp p) ^ (m + 1) ∣ (((n : ZMod (p ^ (m + 1))).val : ℕ) : witt_vector_over_Zp p) - (n : witt_vector_over_Zp p) := by
  have e : (((n : ZMod (p ^ (m + 1))).val : ℕ) : witt_vector_over_Zp p) =
      (((n : ZMod (p ^ (m + 1))).val : ℤ) : witt_vector_over_Zp p) := by
    norm_cast
  refine ⟨-((n / ((p ^ (m + 1) : ℕ) : ℤ) : ℤ) : witt_vector_over_Zp p), ?_⟩
  rw [e, ZMod.val_intCast, Int.emod_def]
  push_cast
  ring

omit [Fact p.Prime] in
private theorem linear_combination_eval_at_index {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) (β : A) :
    (∑ γ, c γ • (single_finsupp_probabilistic_independence_bounds (decode_node A γ) : finsupp_zmod_p_pow p m)) (decode_node A β) = c β := by
  classical
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, (decode_node A).injective.eq_iff]

omit [Fact p.Prime] in
private theorem sum_of_singles_vanishes {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) {l : ℕ}
    (hl : ∀ β, decode_node A β ≠ l) :
    (∑ γ, c γ • (single_finsupp_probabilistic_independence_bounds (decode_node A γ) : finsupp_zmod_p_pow p m)) l = 0 := by
  classical
  simp [Finsupp.finsetSum_apply, hl]

private theorem g_single_decomposition (g : transfer_structure_congruence p m) {A : Type} [Fintype A] (r : A → witt_vector_over_Zp p) :
    apply_g_to_sum g (finsupp_sum_from_function r) = ∑ k, r k • witt_vector_of_poly (g.1 (single_finsupp_probabilistic_independence_bounds (decode_node A k))) := by
  rw [apply_g_to_sum, finsupp_sum_from_function, ← Finsupp.sum_finsetSum_index (h := fun l x => x • witt_vector_of_poly (g.1 (single_finsupp_probabilistic_independence_bounds l)))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  exact Finset.sum_congr rfl fun k _ => Finsupp.sum_single_index (zero_smul _ _)

section sum_elimination_family_construction
variable {A A' σ : Type} [Fintype A] [Fintype A'] (g : transfer_structure_congruence p m) (L : Matrix A A' ℤ)
  (hg : ∀ k, g.1 (single_finsupp_probabilistic_independence_bounds (decode_node A k)) = ∑ β,
      (L k β : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds (decode_node A' β) : finsupp_zmod_p_pow p m))
include hg

private theorem g_single_vanishes_outside (r : A → witt_vector_over_Zp p) {l : ℕ} (hl : ∀ β, decode_node A' β ≠ l) :
    apply_g_to_sum g (finsupp_sum_from_function r) l = 0 := by
  rw [g_single_decomposition, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finsupp.smul_apply, witt_vector_of_poly, Finsupp.mapRange_apply, hg, sum_of_singles_vanishes _ hl]
  simp

private theorem g_single_matrix_entry_bound (w : Matrix σ A (witt_vector_over_Zp p)) (α : σ) :
    (apply_g_to_sum g (finsupp_sum_from_function (w α))).sub_module_monotone_structure (m + 1) (finsupp_sum_from_function ((w * L.map (Int.cast : ℤ → witt_vector_over_Zp p)) α)) := by
  intro l
  by_cases hl : ∃ β, decode_node A' β = l
  · obtain ⟨β, rfl⟩ := hl
    rw [reindex_at_position, Matrix.mul_apply, g_single_decomposition, Finsupp.finsetSum_apply,
        ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, witt_vector_of_poly, Finsupp.mapRange_apply, hg, linear_combination_eval_at_index,
        Matrix.map_apply, ← mul_sub]
    exact Dvd.dvd.mul_left (zmod_val_lift_congruence _) _
  · simp only [not_exists] at hl
    rw [g_single_vanishes_outside g L hg _ hl, single_apply_outside_support _ hl, sub_zero]
    exact dvd_zero _
end sum_elimination_family_construction

theorem det_matrix_product_rule_holds : matrix_transform_compatibility_prop := by
  intro spec move names p _ _ W _ D S U lam m hU hI ok R A A' σ _ _ _ _ _ Z L w a morphism_evaluation_at_points h_intro_7 hw
  obtain ⟨g, g_at_base, transformed_cubic, hg⟩ := names p m Z L morphism_evaluation_at_points h_intro_7
  have image : ∀ k, loc_rename (module_action_property m Z) (teichmuller_rep_eval (Function.Embedding.refl ℕ) (g.1 (single_finsupp_probabilistic_independence_bounds (decode_node A k)))) =
      fun ω => ∑ β, (L k β : ZMod (p ^ (m + 1))) * Z β ω := by
    intro k
    rw [hg k, teichmuller_rep_eval, probabilistic_independence_bounds.conditional_lift_independence.eval_poly_finset_sum]
    funext ω
    simp only [loc_rename, Function.comp_apply, probabilistic_independence_bounds.linear_2]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← spec p m Z morphism_evaluation_at_points β]
    rfl
  unfold evaluate_operator_expansion
  rw [probabilistic_independence_bounds.smul_finsum_x, probabilistic_independence_bounds.smul_finsum_x]
  refine congrArg _ (funext fun α => ?_)
  rw [probabilistic_independence_bounds.smul_finsum_x, probabilistic_independence_bounds.smul_finsum_x]
  refine congrArg _ (funext fun j => ?_)
  rw [smul_comm _ (a (α, j)), smul_comm _ (a (α, j))]
  congr 1
  have cons_le_sum_pairs : finsupp_sum_from_function (w α) 0 = 0 := single_apply_outside_support _ index_ne_zero_x
  have hvU := matrix_row_property hw α
  have hj : (j : ℕ) + 1 ≤ m + 1 := by omega
  have compat : ∀ l, finsupp_sum_from_function (w α) l ≠ 0 →
      loc_rename (module_action_property m fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω)
                 (teichmuller_rep_eval (Function.Embedding.refl ℕ) (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)) =
        loc_rename (module_action_property m Z) (teichmuller_rep_eval (Function.Embedding.refl ℕ) (g.1 (single_finsupp_probabilistic_independence_bounds l))) := by
    intro l hl
    obtain ⟨k, rfl⟩ : ∃ k, decode_node A k = l := by
      by_contra hn
      exact hl (single_apply_outside_support _ fun k hk => hn ⟨k, hk⟩)
    rw [spec p m _ h_intro_7 k, image k]
  rw [move p W D S U lam m hU hI ok R (module_action_property m Z) _ g (finsupp_sum_from_function (w α)) _ cons_le_sum_pairs hvU hj g_at_base transformed_cubic compat,
    R.Λ.congr _ _ _ (g_single_vanishes_outside g L hg _ index_ne_zero_x) (single_apply_outside_support _ index_ne_zero_x)
      (g_preserves_support_condition g hvU) hj (g_single_matrix_entry_bound g L hg w α)]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
