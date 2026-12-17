import Proofs.det_congruence_pmod

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework_2.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

private theorem matrix_entry_identity_witt_vector_fundamentals {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (α : σ) :
    witt_vector_finsupp_sum ((1 : Matrix σ σ (witt_vector_over_Zp p)) α) = witt_vector_of_poly (single_finsupp_probabilistic_independence_bounds (decode_node σ α) : localization_at_prime_derivation_existence_localization p m) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  unfold witt_vector_finsupp_sum witt_vector_of_poly
  rw [Finset.sum_eq_single α (fun k _ hk => by simp [Matrix.one_apply_ne' hk]) (by simp)]
  simp only [Matrix.one_apply_eq, single_finsupp_probabilistic_independence_bounds, Finsupp.mapRange_single, ZMod.val_one, Nat.cast_one]

private theorem coerced_element_zeroth_component {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    (single_finsupp_probabilistic_independence_bounds (decode_node σ α) : localization_at_prime_derivation_existence_localization p m) 0 = 0 := by
  simp [decode_node]

private theorem coerced_element_property {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    is_initial_value (single_finsupp_probabilistic_independence_bounds (decode_node σ α) : localization_at_prime_derivation_existence_localization p m) :=
  unit_entry_implies_initial_value (l := decode_node σ α) (by simp)

private theorem g_smul_identity {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} [W.IsDense] (S : graded_system D)
    {U : Set ℝ} {lam : ℝ≥0} (ok : density_condition_good_points_density p (norm_tuple U) lam) {m : ℕ} (g : exists_renaming_subgroup) {a : localization_at_prime_derivation_existence_localization p m} (ha : is_initial_value a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.shifted_embedding_minus (norm_tuple U) lam (Function.Embedding.refl ℕ) (linear_form_shift a i) =
      S.G (norm_tuple U) (m + 1) i (loc_rename g (G_composition (Function.Embedding.refl ℕ) a)) := by
  rw [S.fg_s_implies_s_eq (component_is_fg a i), S.lift_of_component ok.pf ha hi, (S.S_G_is ok.pf hi).eqv g _ (single_eval_is_measurable ha)]

theorem main_result_5 : det_eq_specialization := by
  intro hC p _ _ W _ D S U lam m _ _ ok R σ _ _ E a hE
  unfold build_multilinear_map_from_structure graded_system.subst_scalar_commute
  rw [probabilistic_independence_bounds.smul_finsum_x]
  refine probabilistic_independence_bounds.finsum_congr_probabilistic_independence_bounds fun α _ => ?_
  rw [probabilistic_independence_bounds.smul_finsum_x]
  refine probabilistic_independence_bounds.finsum_congr_probabilistic_independence_bounds fun j _ => ?_
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  rw [smul_comm, matrix_entry_identity_witt_vector_fundamentals m, R.Λ.int _ _ (coerced_element_zeroth_component m α) (coerced_element_property m α) hj,
    R.val _ (.inl (component_is_fg _ _)), g_smul_identity S ok _ (coerced_element_property m α) hj, hC p m E hE α]

end bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle
