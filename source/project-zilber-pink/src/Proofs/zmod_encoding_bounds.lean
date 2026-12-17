module
public import Proofs.lifting_data_existence
public import Proofs.entropy_distance_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem lift_in_range {q : ℕ} [NeZero q] (X : saturation_set → ZMod q) (o : saturation_set) : 0 ≤ inv_apply_2 X o ∧ inv_apply_2 X o < q := by
  unfold inv_apply_2
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩

theorem bounded_range {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') {v : ℤ} (boolean_component_weight : |v| ≤ 3 * H) (o : saturation_set) :
    combined_modular_function_with_weight H N' v o ∈ Finset.Icc (-(3 * (H * N' : ℕ) : ℤ)) (4 * (H * N' : ℕ)) := by
  haveI : NeZero H := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  obtain ⟨height_zero_real, r1⟩ := lift_in_range (submodule_finite_support_basis H 0) o
  obtain ⟨a0, a1⟩ := lift_in_range (submodule_finite_support_basis N' 1) o
  obtain ⟨index_three, bound_iterated⟩ := lift_in_range (submodule_finite_support_basis N' 2) o
  have h_alg_indep_apply : (0 : ℤ) ≤ H := by positivity
  have hY : |inv_apply_2 (submodule_finite_support_basis N' 2) o - inv_apply_2 (submodule_finite_support_basis N' 1) o| ≤ (N' : ℤ) := by
    rw [abs_le]; constructor <;> linarith
  have h_aeval_eq_eta : |v * (inv_apply_2 (submodule_finite_support_basis N' 2) o - inv_apply_2 (submodule_finite_support_basis N' 1) o)| ≤ 3 * H * N' := by
    rw [abs_mul]
    exact mul_le_mul boolean_component_weight hY (abs_nonneg _) (by positivity)
  have h_analytic_on_nhd : (H : ℤ) * inv_apply_2 (submodule_finite_support_basis N' 1) o ≤ H * N' := mul_le_mul_of_nonneg_left a1.le h_alg_indep_apply
  have nonneg_lift : 0 ≤ (H : ℤ) * inv_apply_2 (submodule_finite_support_basis N' 1) o := mul_nonneg h_alg_indep_apply a0
  obtain ⟨l1, choice_q_H_pi_bound⟩ := abs_le.mp h_aeval_eq_eta
  rw [Finset.mem_Icc]
  unfold combined_modular_function_with_weight weighted_index_function_def difference_index_function_def
  push_cast
  constructor <;> nlinarith

theorem icc_card_le_3M_sq {M : ℕ} (hM : 4 ≤ M) :
    (Finset.Icc (-(3 * M : ℤ)) (4 * M)).card ≤ 3 * M * M := by
  rw [Int.card_Icc]
  have : (4 * (M : ℤ) + 1 - -(3 * M)) ≤ 3 * M * M := by
    have : (4 : ℤ) ≤ M := by exact_mod_cast hM
    nlinarith
  have h2 : ((3 * M * M : ℕ) : ℤ) = 3 * M * M := by push_cast; ring
  omega

def zmod_fin_to_int (p n c : ℕ) (q : ZMod (p ^ (n + 1)) × Fin c) : ℤ :=
  ((q.1.val : ℕ) : ℤ) + (p : ℤ) ^ (n + 1) * ((q.2 : ℕ) : ℤ)

theorem zmod_fin_to_int_injective {p n c : ℕ} [NeZero p] : Function.Injective (zmod_fin_to_int p n c) := by
  intro q q' h
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hQ : (0 : ℤ) < (p : ℤ) ^ (n + 1) := by positivity
  have boolean_component_weight : ∀ x : ZMod (p ^ (n + 1)), ((x.val : ℕ) : ℤ) < (p : ℤ) ^ (n + 1) := by
    intro x
    have := ZMod.val_lt x
    exact_mod_cast this
  have h1 : ((q.1.val : ℕ) : ℤ) = ((q'.1.val : ℕ) : ℤ) := by
    have := congrArg (· % (p : ℤ) ^ (n + 1)) h
    simp only [zmod_fin_to_int] at this
    rwa [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (boolean_component_weight _),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (boolean_component_weight _)] at this
  have e1 : q.1 = q'.1 := ZMod.val_injective _ (by exact_mod_cast h1)
  have h2 : (p : ℤ) ^ (n + 1) * ((q.2 : ℕ) : ℤ) = (p : ℤ) ^ (n + 1) * ((q'.2 : ℕ) : ℤ) := by
    simp only [zmod_fin_to_int] at h
    linarith
  have e2 : q.2 = q'.2 := Fin.ext (by exact_mod_cast mul_left_cancel₀ hQ.ne' h2)
  exact Prod.ext e1 e2

theorem dependent_fin_card_eq {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') :
    Fintype.card ((m : three_element_test_set H N') → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant))) = H * (N' * N') := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort (three_element_test_set H N') fun m => class_with_size_at_least_two.size m]
  unfold three_element_test_set
  rw [Finset.prod_insert (by
      rw [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> have := congrArg (Prod.snd : ℕ × ℕ → ℕ) h <;> simp [trace_JAJA] at this),
    Finset.prod_insert (by
      rw [Finset.mem_singleton]
      intro h
      have := congrArg (Prod.snd : ℕ × ℕ → ℕ) h
      simp [trace_JAJA] at this), Finset.prod_singleton]
  have e0 : class_with_size_at_least_two.size (trace_JAJA H 0) = H := by show H - 2 + 2 = H; omega
  have e1 : class_with_size_at_least_two.size (trace_JAJA N' 1) = N' := by show N' - 2 + 2 = N'; omega
  have e2 : class_with_size_at_least_two.size (trace_JAJA N' 2) = N' := by show N' - 2 + 2 = N'; omega
  rw [e0, e1, e2]

theorem is_loc_additive_combinatorics_sieve (H N' : ℕ) (v : ℤ) : Loc (combined_modular_function_with_weight H N' v) := by
  have h0 : Loc (submodule_finite_support_basis H 0) := ⟨_, depends_on_singleton_modular_update_probability_3 H 0⟩
  have h1 : Loc (submodule_finite_support_basis N' 1) := ⟨_, depends_on_singleton_modular_update_probability_3 N' 1⟩
  have h2 : Loc (submodule_finite_support_basis N' 2) := ⟨_, depends_on_singleton_modular_update_probability_3 N' 2⟩
  exact modular_update_probability.loc_pair_fst_snd h0 (modular_update_probability.loc_pair_fst_snd h1 h2 Prod.mk)
    (fun r twisted_section => (((r.val : ℕ) : ℤ) + (H : ℤ) * ((twisted_section.1.val : ℕ) : ℤ)) + v * (((twisted_section.2.val : ℕ) : ℤ) - ((twisted_section.1.val : ℕ) : ℤ)))

theorem dist_bound_via_encoding {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {p n c H N' : ℕ} [NeZero p] (hH : 2 ≤ H)
    (hN : 2 ≤ N') {Z : saturation_set → ℤ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    (h_coeff_bounded_3 : ∀ o, Z o ∈ Finset.Icc (-(3 * (H * N' : ℕ) : ℤ)) (4 * (H * N' : ℕ)))
    {E : saturation_set → ZMod (p ^ (n + 1))} {R : saturation_set → Fin c} (h_taylor_eq : Loc (pair_height_add E R)) (hc : p ^ (n + 1) * c ≤ H * N')
    {τ : ℝ} (h_tau0_nonneg : 0 ≤ τ) (h_frobenius_defect_eq : (probability_x fun o => Z o ≠ zmod_fin_to_int p n c (E o, R o)) ≤ τ) :
    dist (gamma_condition W Z) (gamma_condition W (pair_height_add E R)) ≤ 2 * sqrt_three_tau_power_plus_tau_h τ (2 * Real.log (H * N') + 2) := by
  have orthogonal_pair_l : saturation_set := fun _ => 0
  haveI : Nonempty (ZMod (p ^ (n + 1)) × Fin c) := ⟨(E orthogonal_pair_l, R orthogonal_pair_l)⟩
  have hM : 4 ≤ H * N' := by nlinarith
  have nonvanishing_log_representation : ∀ k : ℕ, k ≤ 3 * (H * N') * (H * N') → Real.log k ≤ 2 * Real.log (H * N') + 2 := by
    intro k hk
    have := log_k_bound_by_m (by omega : 1 ≤ H * N') hk
    push_cast at this
    exact this
  refine distance_bound_via_mutual_maps W one_point_weighted_sum_probabilistic_independence_bounds h_taylor_eq (zmod_fin_to_int p n c) (Function.invFun (zmod_fin_to_int p n c))
    (Finset.Icc (-(3 * (H * N' : ℕ) : ℤ)) (4 * (H * N' : ℕ))) Finset.univ h_coeff_bounded_3 (fun _ => Finset.mem_univ _) h_tau0_nonneg
    h_frobenius_defect_eq ?_ (nonvanishing_log_representation _ (icc_card_le_3M_sq hM)) (nonvanishing_log_representation _ ?_)
  · refine (modular_update_probability.density_monotone_equidistribution_zeta_properties_3 fun o h1 h2 => h1 ?_).trans h_frobenius_defect_eq
    rw [h2]
    exact (Function.leftInverse_invFun zmod_fin_to_int_injective (E o, R o)).symm
  · rw [Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    nlinarith

end additive_combinatorics_sieve
