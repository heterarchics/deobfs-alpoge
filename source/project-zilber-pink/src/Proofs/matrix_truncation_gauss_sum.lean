module

public import Proofs.restricted_basis_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

variable {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes)

section subalgebra_extension_existence
open Polynomial
variable {K : Type} [Field K]

theorem trunc_mul_trunc_composition {q n e : ℕ} (h : q ≤ n ∨ e ≤ n) : trunc K q n * trunc K n e = trunc K q e := by
  ext i j
  simp only [Matrix.mul_apply, trunc]
  by_cases hij : (i : ℕ) = j
  · have hn : (i : ℕ) < n := by omega
    rw [Finset.sum_eq_single ⟨i, hn⟩]
    · simp [hij]
    · intro k _ hk
      have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
      simp [this]
    · simp
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (i : ℕ) = k
    · have : (k : ℕ) ≠ j := fun h' => hij (hk.trans h')
      simp [this]
    · simp [hk]

theorem shear_matrix_eq (a : K) : one_point_matrix_matrix_step_filtration_foundations (a : OnePoint K) = !![1, -a; 0, 1] := rfl

theorem matrix_entry_is_polynomial_coeff (a : K) (e : ℕ) (i j : Fin e) :
    left_J_negation (one_point_matrix_matrix_step_filtration_foundations (a : OnePoint K)) e i j = ((X - C a) ^ (j : ℕ)).coeff i := by
  rw [shear_matrix_eq]
  simp [left_J_negation, matrix_row_to_poly, sub_eq_add_neg]

theorem commutation_with_truncation (a : K) (e : ℕ) :
    left_J_negation (one_point_matrix_matrix_step_filtration_foundations (a : OnePoint K)) (e + 1) * trunc K (e + 1) e =
      trunc K (e + 1) e * left_J_negation (one_point_matrix_matrix_step_filtration_foundations (a : OnePoint K)) e := by
  ext i j
  simp only [Matrix.mul_apply, trunc]
  rw [Finset.sum_eq_single (Fin.castSucc j)]
  · rw [matrix_entry_is_polynomial_coeff]
    by_cases hi : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp [matrix_entry_is_polynomial_coeff]
      · intro k _ hk
        have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp only [Fin.coe_castSucc, if_true, mul_one]
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        calc ((X - C a) ^ (j : ℕ)).natDegree ≤ (j : ℕ) := by
              simpa using Polynomial.natDegree_pow_le_of_le (j : ℕ) (Polynomial.natDegree_X_sub_C_le a)
          _ < i := by omega
      · intro k _
        have : (i : ℕ) ≠ k := by omega
        simp [this]
  · intro k _ hk
    have : (k : ℕ) ≠ j := fun h' => hk (Fin.ext h')
    simp [this]
  · simp

theorem matrix_det_is_unit_additive_combinatorics_sieve (s : OnePoint K) (e : ℕ) : IsUnit (left_J_negation (one_point_matrix_matrix_step_filtration_foundations s) e).det :=
  isUnit_iff_ne_zero.2 (matrix_map_det_nonzero (by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero) e)

theorem trunc_factor_commutes_with_matrix (a : K) (q e : ℕ) :
    trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (a : OnePoint K)) q (e + 1) * trunc K (e + 1) e = trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (a : OnePoint K)) q e := by
  have h1 := matrix_det_is_unit_additive_combinatorics_sieve (a : OnePoint K) (e + 1)
  have h0 := matrix_det_is_unit_additive_combinatorics_sieve (a : OnePoint K) e
  have key : (left_J_negation (one_point_matrix_matrix_step_filtration_foundations (a : OnePoint K)) (e + 1))⁻¹ * trunc K (e + 1) e =
      trunc K (e + 1) e * (left_J_negation (one_point_matrix_matrix_step_filtration_foundations (a : OnePoint K)) e)⁻¹ := by
    calc (left_J_negation (one_point_matrix_matrix_step_filtration_foundations (a : OnePoint K)) (e + 1))⁻¹ * trunc K (e + 1) e
        = (left_J_negation (one_point_matrix_matrix_step_filtration_foundations (a : OnePoint K)) (e + 1))⁻¹ * trunc K (e + 1) e *
            (left_J_negation (one_point_matrix_matrix_step_filtration_foundations (a : OnePoint K)) e * (left_J_negation (one_point_matrix_matrix_step_filtration_foundations (a : OnePoint K)) e)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ h0, Matrix.mul_one]
      _ = (left_J_negation (one_point_matrix_matrix_step_filtration_foundations (a : OnePoint K)) (e + 1))⁻¹ *
            (left_J_negation (one_point_matrix_matrix_step_filtration_foundations (a : OnePoint K)) (e + 1) * trunc K (e + 1) e) *
            (left_J_negation (one_point_matrix_matrix_step_filtration_foundations (a : OnePoint K)) e)⁻¹ := by
          rw [commutation_with_truncation]; simp only [Matrix.mul_assoc]
      _ = trunc K (e + 1) e * (left_J_negation (one_point_matrix_matrix_step_filtration_foundations (a : OnePoint K)) e)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1, Matrix.one_mul]
  unfold trunc_times_inverse
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, trunc_mul_trunc_composition (Or.inr (Nat.le_succ e))]

end subalgebra_extension_existence

def a1_2 (v : ZMod P) : algebraic_closure_zmod P := ((v.val : ℕ) : algebraic_closure_zmod P)

def zmod_to_one_point (v : ZMod P) : OnePoint (algebraic_closure_zmod P) := (a1_2 P v : OnePoint (algebraic_closure_zmod P))

def field_supremum_map (𝔟 : integral_element_structure A.M) (v : ZMod P) (q : ℕ) : (A.res P).M.Sub (Fin q) :=
  ⨆ e, (basis_to_module_map P 𝔟 e).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) q e)

def prime_exponent_existence (𝔟 : integral_element_structure A.M) (v : ZMod P) (q : ℕ) : ℝ := q * 𝔟.rank_in_subset - finite_strict_complete_distance.theta_log_map (field_supremum_map P 𝔟 v q)

theorem zero_matrix_truncation_identity {K : Type} [Field K] (e : ℕ) : bidiagonal_matrix (0 : K) 1 e = trunc K (e + 1) e := by
  ext i j
  simp [bidiagonal_matrix, trunc]

theorem monotone_z_map (𝔟 : integral_element_structure A.M) (v : ZMod P) (q : ℕ) :
    Monotone fun e => (basis_to_module_map P 𝔟 e).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) q e) := by
  refine monotone_nat_of_le_succ fun e => ?_
  have hmul := restrict_basis_is_basis P 𝔟 0 1 e
  rw [zero_matrix_truncation_identity] at hmul
  calc (basis_to_module_map P 𝔟 e).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) q e)
      = ((basis_to_module_map P 𝔟 e).map (trunc (algebraic_closure_zmod P) (e + 1) e)).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) q (e + 1)) := by
        rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, zmod_to_one_point, trunc_factor_commutes_with_matrix]
    _ ≤ (basis_to_module_map P 𝔟 (e + 1)).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) q (e + 1)) := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ hmul

theorem map_commutation_sub {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (s : OnePoint K) (q e : ℕ) (S : M.Sub (Fin e)) :
    S.map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations s) q e) = (S.preimage_2 (left_J_negation (one_point_matrix_matrix_step_filtration_foundations s) e)).map (trunc K q e) := by
  have hu := matrix_det_is_unit_additive_combinatorics_sieve s e
  unfold trunc_times_inverse
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)]

theorem z_bound_by_sup {𝔟 : integral_element_structure A.M} (h : 𝔟.bdd_above_condition) (v : ZMod P) (q : ℕ) :
    field_supremum_map P 𝔟 v q ≤ (restrict_basis P 𝔟).cons_vector (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) q := by
  refine iSup_le fun e => ?_
  rw [map_commutation_sub]
  unfold integral_element_structure.cons_vector
  exact le_iSup_of_le e (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ ((restrict_basis_properties P h).2.2.2 e)))

theorem rank_monotone_in_submodule_inclusion {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι : Type} [Fintype ι] {S T : M.Sub ι} (h : S ≤ T) :
    finite_strict_complete_distance.theta_log_map S ≤ finite_strict_complete_distance.theta_log_map T :=
  finite_strict_complete_distance.val_strictMono_x.monotone h

theorem tendsto_z_map (𝔟 : integral_element_structure A.M) (v : ZMod P) (q : ℕ) :
    Filter.Tendsto (fun e => finite_strict_complete_distance.theta_log_map (M := (A.res P).M) ((basis_to_module_map P 𝔟 e).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) q e)))
      Filter.atTop (nhds (finite_strict_complete_distance.theta_log_map (field_supremum_map P 𝔟 v q))) := by
  have hmono := monotone_z_map P 𝔟 v q
  have hle : ∀ e, (basis_to_module_map P 𝔟 e).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) q e) ≤ field_supremum_map P 𝔟 v q :=
    fun e => le_iSup (fun e => (basis_to_module_map P 𝔟 e).map (trunc_times_inverse (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) q e)) e
  obtain ⟨b, hb, ht⟩ := finite_strict_complete_distance.rank_monotone_limit_exists _ hmono ⟨finite_strict_complete_distance.theta_log_map (field_supremum_map P 𝔟 v q), by
    rintro _ ⟨e, rfl⟩; exact rank_monotone_in_submodule_inclusion (hle e)⟩
  have h1 : finite_strict_complete_distance.theta_log_map (field_supremum_map P 𝔟 v q) ≤ finite_strict_complete_distance.theta_log_map b := rank_monotone_in_submodule_inclusion (iSup_le hb)
  have h2 : finite_strict_complete_distance.theta_log_map b ≤ finite_strict_complete_distance.theta_log_map (field_supremum_map P 𝔟 v q) :=
    le_of_tendsto' ht fun e => rank_monotone_in_submodule_inclusion (hle e)
  rwa [le_antisymm h2 h1] at ht

theorem nonneg_additive_combinatorics_sieve_5 {𝔟 : integral_element_structure A.M} (h : 𝔟.bdd_above_condition) (v : ZMod P) (q : ℕ) : 0 ≤ prime_exponent_existence P 𝔟 v q := by
  have hg : (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)).det ≠ 0 := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  have h1 := rank_monotone_in_submodule_inclusion (z_bound_by_sup P h v q)
  rw [(restrict_basis P 𝔟).degree_of_group_action hg q, (restrict_basis_properties P h).2.1] at h1
  unfold prime_exponent_existence
  linarith

theorem trunc_compatibility (𝔟 : integral_element_structure A.M) (v : ZMod P) (q : ℕ) :
    (field_supremum_map P 𝔟 v (q + 1)).map (trunc (algebraic_closure_zmod P) q (q + 1)) = field_supremum_map P 𝔟 v q := by
  unfold field_supremum_map
  rw [finite_strict_complete_distance.map_sup_commutes]
  refine iSup_congr fun e => ?_
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  unfold trunc_times_inverse
  rw [← Matrix.mul_assoc, trunc_mul_trunc_composition (Or.inl (Nat.le_succ q))]

theorem monotone_scaled_section_coefficient_bounds {𝔟 : integral_element_structure A.M} (h : 𝔟.bdd_above_condition) (v : ZMod P) : Monotone fun q => prime_exponent_existence P 𝔟 v q := by
  have hg : (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)).det ≠ 0 := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  refine monotone_nat_of_le_succ fun q => ?_
  have hsplit := finite_strict_complete_distance.rank_map_decomposition (trunc (algebraic_closure_zmod P) q (q + 1)) (field_supremum_map P 𝔟 v (q + 1))
  rw [trunc_compatibility] at hsplit
  have left_kernel_of_one_minus_eps := finite_strict_complete_distance.rank_map_decomposition (trunc (algebraic_closure_zmod P) q (q + 1)) ((restrict_basis P 𝔟).cons_vector (one_point_matrix_matrix_step_filtration_foundations (zmod_to_one_point P v)) (q + 1))
  rw [(restrict_basis P 𝔟).map_trunc_compatibility_filtration_winding_number_lattice_3 hg (Nat.le_succ q), (restrict_basis P 𝔟).degree_of_group_action hg, (restrict_basis P 𝔟).degree_of_group_action hg,
    (restrict_basis_properties P h).2.1] at left_kernel_of_one_minus_eps
  have hk := rank_monotone_in_submodule_inclusion (inf_le_inf_right (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (trunc (algebraic_closure_zmod P) q (q + 1)) ⊥) (z_bound_by_sup P h v (q + 1)))
  push_cast at left_kernel_of_one_minus_eps
  show prime_exponent_existence P 𝔟 v q ≤ prime_exponent_existence P 𝔟 v (q + 1)
  unfold prime_exponent_existence
  push_cast
  linarith

theorem field_res_sub_unit_eq_one : (A.res P).M.lift_sum_formula = 1 := by
  have h1 : A.M.lift_sum_formula = 1 := by rw [← finite_strict_complete_distance.val_eq_M_val]; exact probabilistic_independence_bounds.submodule_index_one A
  show finite_strict_complete_distance.theta_log_map (⊤ : (A.res P).M.Sub Unit) = 1
  rw [← A.top_is_top_lattice_configuration_box_element P, A.preserves_lattice_configuration_box_element P]
  exact h1

theorem red_top_is_top_ring_hom_reduction_properties (e : ℕ) : A.red P (⊤ : A.M.Sub (Fin e)) = ⊤ := by
  have h1 : A.M.lift_sum_formula = 1 := by rw [← finite_strict_complete_distance.val_eq_M_val]; exact probabilistic_independence_bounds.submodule_index_one A
  refine eq_of_le_of_not_lt le_top fun hlt => ?_
  have h := finite_strict_complete_distance.val_strictMono_x hlt
  rw [A.preserves_lattice_configuration_box_element P, finite_strict_complete_distance.rank_top_formula, finite_strict_complete_distance.rank_top_formula, field_res_sub_unit_eq_one P, h1] at h
  exact lt_irrefl _ h

theorem red_of_bot_is_bot (e : ℕ) : A.red P (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt => ?_).symm
  have h := finite_strict_complete_distance.val_strictMono_x hlt
  rw [A.preserves_lattice_configuration_box_element P, finite_strict_complete_distance.rank_bot_zero, finite_strict_complete_distance.rank_bot_zero] at h
  exact lt_irrefl _ h

theorem trunc_diag_eq_one {K : Type} [Field K] (q : ℕ) : trunc K q q = 1 := by
  ext i j
  simp [trunc, Matrix.one_apply, Fin.ext_iff]

theorem const_top_zero_additive_combinatorics_sieve (v : ZMod P) (q : ℕ) : prime_exponent_existence P (integral_element_structure.const (⊤ : A.M.Sub Unit)) v q = 0 := by
  have h1 : A.M.lift_sum_formula = 1 := by rw [← finite_strict_complete_distance.val_eq_M_val]; exact probabilistic_independence_bounds.submodule_index_one A
  have hF : basis_to_module_map P (integral_element_structure.const (⊤ : A.M.Sub Unit)) q = ⊤ := by
    simp only [basis_to_module_map, integral_element_structure.const_top_eval, red_top_is_top_ring_hom_reduction_properties]
  have left_kernel_of_one_minus_eps : field_supremum_map P (integral_element_structure.const (⊤ : A.M.Sub Unit)) v q = ⊤ := by
    refine top_unique (le_iSup_of_le q ?_)
    rw [hF, map_commutation_sub, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_top, trunc_diag_eq_one, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
  unfold prime_exponent_existence
  rw [left_kernel_of_one_minus_eps, finite_strict_complete_distance.rank_top_formula, field_res_sub_unit_eq_one P, integral_element_structure.const_step_size_eq_norm_S, finite_strict_complete_distance.rank_top_formula, h1]
  simp

theorem const_bot_zero_additive_combinatorics_sieve (v : ZMod P) (q : ℕ) : prime_exponent_existence P (integral_element_structure.const (⊥ : A.M.Sub Unit)) v q = 0 := by
  have left_kernel_of_one_minus_eps : field_supremum_map P (integral_element_structure.const (⊥ : A.M.Sub Unit)) v q = ⊥ :=
    iSup_eq_bot.2 fun e => by simp only [basis_to_module_map, integral_element_structure.const_bot_eval_is_bot, red_of_bot_is_bot, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3]
  unfold prime_exponent_existence
  rw [left_kernel_of_one_minus_eps, integral_element_structure.const_step_size_eq_norm_S]
  simp [finite_strict_complete_distance.rank_bot_zero]

theorem step_f_integrable (c : step_function_structure_matrix_step_filtration_foundations A.M) (f : integral_element_structure A.M → ℝ) (htop : f (integral_element_structure.const ⊤) = 0)
    (hbot : f (integral_element_structure.const ⊥) = 0) : MeasureTheory.Integrable fun a => f (c.step a) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have entry_valuation_bound : ∀ 𝔟 : integral_element_structure A.M, 𝔟 ≤ integral_element_structure.const ⊤ := fun 𝔟 =>
    integral_element_structure.le_iff_forall_b_le.2 fun e => by rw [integral_element_structure.const_top_eval]; exact le_top
  have h_bot_le_all : ∀ 𝔟 : integral_element_structure A.M, integral_element_structure.const ⊥ ≤ 𝔟 := fun 𝔟 =>
    integral_element_structure.le_iff_forall_b_le.2 fun e => by rw [integral_element_structure.const_bot_eval_is_bot]; exact bot_le
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ a, a ∉ Set.Icc lo hi → f (c.step a) = 0 := by
    intro a ha
    rcases not_and_or.1 ha with h | h
    · have : c.step a = integral_element_structure.const ⊤ :=
        le_antisymm (entry_valuation_bound _) (hlo ▸ c.anti (le_of_lt (not_le.1 h)))
      rw [this, htop]
    · have : c.step a = integral_element_structure.const ⊥ :=
        le_antisymm (hhi ▸ c.anti (le_of_lt (not_le.1 h))) (h_bot_le_all _)
      rw [this, hbot]
  have hmeas : Measurable fun a => f (c.step a) := by
    intro s _
    have hpre : (fun a => f (c.step a)) ⁻¹' s =
        ⋃ 𝔟 ∈ Set.range c.step ∩ f ⁻¹' s, c.step ⁻¹' {𝔟} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff,
        exists_prop]
      exact ⟨fun h => ⟨c.step a, ⟨⟨a, rfl⟩, h⟩, rfl⟩, fun ⟨_, ⟨_, h⟩, rfl⟩ => h⟩
    rw [hpre]
    refine Set.Finite.measurableSet_biUnion (c.fin.subset Set.inter_subset_left) fun 𝔟 _ => ?_
    refine Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => ?_⟩
    exact le_antisymm (hx ▸ c.anti hz.1) (hy ▸ c.anti hz.2)
  obtain ⟨C, hC⟩ := ((c.fin.image fun 𝔟 => |f 𝔟|).bddAbove)
  have hbound : ∀ a, |f (c.step a)| ≤ C := fun a => hC ⟨c.step a, ⟨a, rfl⟩, rfl⟩
  have hg : MeasureTheory.Integrable ((Set.Icc lo hi).indicator fun _ => C) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine hg.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : a ∈ Set.Icc lo hi
  · rw [Set.indicator_of_mem ha, Real.norm_eq_abs]
    exact hbound a
  · rw [Set.indicator_of_notMem ha, house_zero_eq_zero_house_function_and_theta_polynomials a ha, norm_zero]

def integrated (c : step_function_structure_matrix_step_filtration_foundations A.M) (v : ZMod P) (q : ℕ) : ℝ := ∫ a, prime_exponent_existence P (c.step a) v q

theorem integrated_integrable (c : step_function_structure_matrix_step_filtration_foundations A.M) (v : ZMod P) (q : ℕ) :
    MeasureTheory.Integrable fun a => prime_exponent_existence P (c.step a) v q :=
  step_f_integrable c (fun 𝔟 => prime_exponent_existence P 𝔟 v q) (const_top_zero_additive_combinatorics_sieve P v q) (const_bot_zero_additive_combinatorics_sieve P v q)

theorem z_function_nonneg (c : step_function_structure_matrix_step_filtration_foundations A.M) (v : ZMod P) (q : ℕ) : 0 ≤ integrated P c v q :=
  MeasureTheory.integral_nonneg fun a => nonneg_additive_combinatorics_sieve_5 P (c.deg a) v q

theorem z_function_monotone (c : step_function_structure_matrix_step_filtration_foundations A.M) (v : ZMod P) : Monotone fun q => integrated P c v q := fun _ _ h_q_3 =>
  MeasureTheory.integral_mono (integrated_integrable P c v _) (integrated_integrable P c v _)
    fun a => monotone_scaled_section_coefficient_bounds P (c.deg a) v h_q_3

end additive_combinatorics_sieve
