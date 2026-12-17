module
public import Proofs.height_limit_bound
public import Proofs.shifted_submodule_sequence_2
public import Proofs.pow_submodule_relation

@[expose] public section

open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.padic_matrix_height_bounds
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ] {I I' Y Y' : T.Sub ι} {q : ℝ}

theorem submodule_map_add_subadditive {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} (t t' : Matrix κ ι R) (S : M.Sub ι) :
    S.map (t + t') ≤ S.map t ⊔ S.map t' := by
  change S.1.map (multiplicative_action_instance M.W (t + t')) ≤ (S.map t).1 ⊔ (S.map t').1
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_vec_mul_add]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

theorem sub_module_map_congruence_bound_padic_matrix_height_bounds_3 {ℓ : ℕ} (hT : T.scalar_map_padic_val_property ℓ) {c : ℤ} (hc : c ≠ 0) {t t' : Matrix κ ι ℤ}
    (h : ∀ k i, c ∣ t k i - t' k i) (hY : Y ≤ T.o.pow ι) :
    Y.map t ≤ Y.map t' ⊔ T.nat_poly_bound_growth_bound_predicates (padicValInt ℓ c) (T.o.pow κ) := by
  classical
  choose s hs using h
  have ht : t = t' + (c • (1 : Matrix κ κ ℤ)) * Matrix.of s := by
    ext k i
    rw [Matrix.smul_mul, Matrix.one_mul]
    simp [← hs]
  have hO : (T.o.pow ι).map (Matrix.of s) ∈ T.C κ := T.map_preserves _ _ pow_in_class
  rw [ht]
  refine (submodule_map_add_subadditive _ _ Y).trans (sup_le_sup_left ?_ _)
  calc Y.map ((c • (1 : Matrix κ κ ℤ)) * Matrix.of s)
      ≤ ((T.o.pow ι).map (Matrix.of s)).map (c • (1 : Matrix κ κ ℤ)) := by
        rw [sub_map_map_comp]; exact sub_map_mono _ hY
    _ = T.nat_poly_bound_growth_bound_predicates (padicValInt ℓ c) ((T.o.pow ι).map (Matrix.of s)) := hT _ hO c hc
    _ ≤ T.nat_poly_bound_growth_bound_predicates (padicValInt ℓ c) (T.o.pow κ) := (strict_mono_iff _ hO pow_in_class).2 (pow_map_le_pow_interval_module_maps _ T.o)

theorem rel_join_additivity (hI : T.is_admissible_sub I) (hY : Y ≤ I) (hq : 0 ≤ q) :
    T.rel I (Y ⊔ T.nat_poly_bound_growth_bound_predicates q I) + T.rel Y (T.nat_poly_bound_growth_bound_predicates q (T.o.pow ι)) = ENNReal.ofReal (q * T.rank_in_subset I) := by
  have h_ball_bound_2 : T.rel Y (T.nat_poly_bound_growth_bound_predicates q (T.o.pow ι)) = T.rel (Y ⊔ T.nat_poly_bound_growth_bound_predicates q I) (T.nat_poly_bound_growth_bound_predicates q I) := by
    rw [distance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties]
    refine distance_structure_entropy_decomposition_determinant.rel_meet_congr _ ?_
    rw [← hI.2.2 q hq, ← inf_assoc, inf_eq_left.2 hY]
  rw [h_ball_bound_2, ← T.rel_add le_sup_right (sup_le hY (T.infl_bound_via q hq I hI.1)), eigenvalue_scaling_condition_p_adic_valuation_galois_2.rel_scaling_formula hI hq]

theorem rel_join_invariance_padic_matrix_height_bounds (hI : T.is_admissible_sub I) (hI' : T.is_admissible_sub I') (hr : T.rank_in_subset I = T.rank_in_subset I') (hY : Y ≤ I) (hY' : Y' ≤ I')
    (hq : 0 ≤ q) (h : Y ⊔ T.nat_poly_bound_growth_bound_predicates q (T.o.pow ι) = Y' ⊔ T.nat_poly_bound_growth_bound_predicates q (T.o.pow ι)) :
    T.rel I (Y ⊔ T.nat_poly_bound_growth_bound_predicates q I) = T.rel I' (Y' ⊔ T.nat_poly_bound_growth_bound_predicates q I') := by
  have e := rel_join_additivity hI hY hq
  have e' := rel_join_additivity hI' hY' hq
  rw [← distance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties _ Y, h, distance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties, hr, ← e'] at e
  exact (ENNReal.add_left_inj (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (e' ▸ le_add_self))).1 e

theorem rel_scaled_subadditivity (hI : I ∈ T.C ι) (hY : Y ∈ T.C ι) (hq : 0 ≤ q) (n : ℕ) :
    T.rel I (Y ⊔ T.nat_poly_bound_growth_bound_predicates (n * q) I) ≤ n * T.rel I (Y ⊔ T.nat_poly_bound_growth_bound_predicates q I) := by
  induction n with
  | zero => simp [shift_zero_eq_id_shift_lift_convexity hI, T.rel_zero_of_le le_sup_right]
  | succ n ih =>
    have h_power_bound_14 : T.nat_poly_bound_growth_bound_predicates q I ∈ T.C ι := T.power_in_span q I hI
    have subadditivity_result : T.rel (Y ⊔ T.nat_poly_bound_growth_bound_predicates (n * q) I) (Y ⊔ T.nat_poly_bound_growth_bound_predicates ((n + 1 : ℕ) * q) I) ≤
        T.rel I (Y ⊔ T.nat_poly_bound_growth_bound_predicates q I) := by
      rw [distance_structure_entropy_decomposition_determinant.rel_sup_of_le_right _ le_sup_left,
        ← rel_scaled_by_t ((n : ℝ) * q) hI ((T.C ι).supClosed hY h_power_bound_14),
        sup_shift_lift_convexity _ hY h_power_bound_14, show T.nat_poly_bound_growth_bound_predicates ((n + 1 : ℕ) * q) I = T.nat_poly_bound_growth_bound_predicates (n * q) (T.nat_poly_bound_growth_bound_predicates q I) by
          rw [← add_apply_2 _ _ hI]; push_cast; ring_nf]
      exact distance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties _ _ (sup_le_sup_right (T.infl_bound_via _ (by positivity) Y hY) _)
    refine (distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _ _).trans ((add_le_add ih subadditivity_result).trans_eq ?_)
    push_cast; ring

theorem rel_chain_lower_bound {H : ℕ → T.Sub ι} (pure : ∀ i, T.is_admissible_sub (H i)) (mono : ∀ i, H i ≤ H (i + 1))
    {Z : T.Sub ι} (h₀ : H 0 ≤ Z) (hq : 0 ≤ q) (step : ∀ i, T.nat_poly_bound_growth_bound_predicates q (H (i + 1)) ≤ H i ⊔ Z) (n : ℕ) :
    T.rel (H n) Z + ENNReal.ofReal (q * T.rank_in_subset (H 0)) ≤ ENNReal.ofReal (q * T.rank_in_subset (H n)) := by
  induction n with
  | zero => rw [T.rel_zero_of_le h₀, zero_add]
  | succ n ih =>
    have hB : T.rel (H n) (T.nat_poly_bound_growth_bound_predicates q (T.o.pow ι)) = ENNReal.ofReal (q * T.rank_in_subset (H n)) := by
      rw [← T.rel_inf_eq_rel, (pure n).2.2 q hq, eigenvalue_scaling_condition_p_adic_valuation_galois_2.rel_scaling_formula (pure n) hq]
    have e := rel_join_additivity (pure (n + 1)) (mono n) hq
    rw [hB] at e
    refine (add_le_add (distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ (H n ⊔ Z) _) le_rfl).trans (le_of_le_of_eq ?_ e)
    rw [distance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties, add_assoc]
    exact add_le_add (distance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties _ _ (sup_le le_sup_left (step n))) ih

end entropy_decomposition_determinant.padic_matrix_height_bounds
