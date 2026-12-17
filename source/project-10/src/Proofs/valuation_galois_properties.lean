module
public import Proofs.galois_height_averaging
public import Proofs.witt_valuation_properties

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework bounded_height_framework.height_bound_implications.Core NumberField IsDedekindDomain

namespace valuation_properties_and_galois_action
variable {L : Type} [Field L] [NumberField L] {w : well_typed_assignment L} {q : ℕ}

theorem valuation_mul_valuation_properties_and_galois_action (hw : Over w q) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) : normalized_valuation_ratio_core_diophantine_approximation w q (y * y') = normalized_valuation_ratio_core_diophantine_approximation w q y + normalized_valuation_ratio_core_diophantine_approximation w q y' :=
  (subalgebra_extension_existence.valuation_axioms_hold_witt_coefficient_bounds L w q hw).2.1 y y' hy hy'

theorem valuation_div_valuation_properties_and_galois_action (hw : Over w q) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) : normalized_valuation_ratio_core_diophantine_approximation w q (y / y') = normalized_valuation_ratio_core_diophantine_approximation w q y - normalized_valuation_ratio_core_diophantine_approximation w q y' := by
  rw [eq_sub_iff_add_eq, ← valuation_mul_valuation_properties_and_galois_action hw (div_ne_zero hy hy') hy', div_mul_cancel₀ _ hy']

theorem valuation_antitone_valuation_properties_and_galois_action (hw : Over w q) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) (h : w.valuation L y ≤ w.valuation L y') :
    normalized_valuation_ratio_core_diophantine_approximation w q y' ≤ normalized_valuation_ratio_core_diophantine_approximation w q y := by
  rw [← sub_nonneg, ← valuation_div_valuation_properties_and_galois_action hw hy hy', ← ((subalgebra_extension_existence.valuation_axioms_hold_witt_coefficient_bounds L w q hw).2.2 _ (div_ne_zero hy hy')).1, map_div₀]
  exact div_le_one_of_le₀ h zero_le

theorem valuation_additive_over_product (hw : Over w q) {ι : Type} (s : Finset ι) {y : ι → L} (hy : ∀ i, y i ≠ 0) :
    normalized_valuation_ratio_core_diophantine_approximation w q (∏ i ∈ s, y i) = ∑ i ∈ s, normalized_valuation_ratio_core_diophantine_approximation w q (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ((subalgebra_extension_existence.valuation_axioms_hold_witt_coefficient_bounds L w q hw).2.2 1 one_ne_zero).2.1 (map_one _)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, valuation_mul_valuation_properties_and_galois_action hw (hy a) (Finset.prod_ne_zero_iff.2 fun i _ => hy i), ih]

theorem valuation_factorial_vanishes (hw : Over w q) {d : ℕ} (hd : d < q) : normalized_valuation_ratio_core_diophantine_approximation w q (d.factorial : L) = 0 := by
  rw [normalized_valuation_ratio_core_diophantine_approximation, subalgebra_extension_existence.coprime_valuation_zero hw fun h => (hw.1.dvd_factorial.1 h).not_gt hd]
  simp

omit [NumberField L] in
theorem det_scaled_rows {s : ℕ} (c : Fin s → L) (r : Fin s → Fin s → L) :
    (Matrix.of fun a => c a • r a).det = (∏ a, c a) * (Matrix.of r).det := Matrix.det_mul_column c (Matrix.of r)

omit [NumberField L] in
theorem nonzero_nonone_preserved {y : L} (h : y ≠ 0 ∧ y ≠ 1) (u : Fin 3) : mobius_transforms u y ≠ 0 ∧ mobius_derivatives u y ≠ 0 := by
  fin_cases u <;> simp [mobius_transforms, mobius_derivatives, h.1, sub_ne_zero, h.2.symm]

theorem commute_galois_with_map (γ : L ≃ₐ[ℚ] L) (u : Fin 3) (y : L) : mobius_transforms u (γ y) = γ (mobius_transforms u y) := by
  fin_cases u <;> simp [mobius_transforms]

theorem small_truncation_span {d : ℕ} {ζ : L} {x : Fin d → L} {γ : L ≃ₐ[ℚ] L} {π : Equiv.Perm (Fin d)} (h : galois_action_condition_algebraic_height_bounds_5 ζ x γ π) (i : Fin d)
    (j : ℕ) : x ((π ^ j) i) = (γ ^ j) (x i) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, AlgEquiv.mul_apply, ← ih, h.2]

theorem valuation_invariant_under_galois_iterate {γ : L ≃ₐ[ℚ] L} (h : ∀ y, w.valuation L (γ y) = w.valuation L y) (j : ℕ) (y : L) :
    w.valuation L ((γ ^ j) y) = w.valuation L y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, h, ih]

end valuation_properties_and_galois_action
open valuation_properties_and_galois_action

theorem main_theorem_implication_proof : main_theorem_height_bound_implication := by
  classical
  intro h_intro_var_14 h_intro_10 h_eigenvalue q_pick h_join_defect h_intro_var_32 L _ _ _ d s ζ x g A w q γ π e hgen hw hd hγ hact he det_bound_divisibility
  choose u hu1 hu2 hu3 using fun a => h_join_defect L w q (x (A a)) (hgen.ne _).1 (hgen.ne _).2 hw
  have valuation_bound_submodule : (d.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have cast_ne_zero_2 := fun a => nonzero_nonone_preserved (hgen.ne (A a)) (u a)
  have hsum : (Matrix.of fun a => ∑ k, (branch_data_tuple_constructor π (u a) (A a) k).braid_vector ζ x g).det =
      (∏ a, (d.factorial : L) * mobius_derivatives (u a) (x (A a))) * (Matrix.of fun a => g (A a)).det := by
    simp only [fun a => (h_intro_10 L ζ x g π (u a) (A a) hgen.prim).2, smul_smul]
    exact det_scaled_rows _ _
  have p0 : ∀ a, (d.factorial : L) * mobius_derivatives (u a) (x (A a)) ≠ 0 := fun a => mul_ne_zero valuation_bound_submodule (cast_ne_zero_2 a).2
  have P0 := Finset.prod_ne_zero_iff.2 fun a (_ : a ∈ Finset.univ) => p0 a
  obtain ⟨κ, hG, boolean_component_weight⟩ := q_pick L w (fun a k => (branch_data_tuple_constructor π (u a) (A a) k).braid_vector ζ x g) (hsum ▸ mul_ne_zero P0 det_bound_divisibility)
  set H : Fin s → branch_data d := fun a => branch_data_tuple_constructor π (u a) (A a) (κ a) with hH
  have index_three : ∀ a, (H a).pair_def ζ x ≠ 0 := fun a => hgen.lift_nonzero _ fun h =>
    hG (Matrix.det_eq_zero_of_row_eq_zero a fun j => congrFun h j)
  have poly_f : ∀ a, (d.factorial : L) / (H a).pair_def ζ x ≠ 0 := fun a => div_ne_zero valuation_bound_submodule (index_three a)
  have pair_relation_def := Finset.prod_ne_zero_iff.2 fun a (_ : a ∈ Finset.univ) => poly_f a
  have det_ratio_eq : matrix_determinant_algebraic_height_bounds_5 ζ x g H = (∏ a, (d.factorial : L) / (H a).pair_def ζ x) * (Matrix.of fun a => (H a).braid_vector ζ x g).det :=
    det_scaled_rows _ _
  refine ⟨H, fun a => ⟨rfl, fun h => Bool.noConfusion h⟩, det_ratio_eq ▸ mul_ne_zero pair_relation_def hG, ?_⟩
  have h1 := valuation_antitone_valuation_properties_and_galois_action hw (hsum ▸ mul_ne_zero P0 det_bound_divisibility) hG boolean_component_weight
  rw [hsum, valuation_mul_valuation_properties_and_galois_action hw P0 det_bound_divisibility, valuation_additive_over_product hw _ p0] at h1
  rw [det_ratio_eq, valuation_mul_valuation_properties_and_galois_action hw pair_relation_def hG, valuation_additive_over_product hw _ poly_f]
  simp only [fun a => valuation_mul_valuation_properties_and_galois_action hw valuation_bound_submodule (cast_ne_zero_2 a).2, fun a => valuation_div_valuation_properties_and_galois_action hw valuation_bound_submodule (index_three a), valuation_factorial_vanishes hw hd, zero_add, zero_sub,
    Finset.sum_neg_distrib, hu2] at h1 ⊢
  have orbit_action : ∀ a j, w.valuation L (mobius_transforms (u a) (x ((π ^ j) (A a)))) = w.valuation L (mobius_transforms (u a) (x (A a))) :=
    fun a j => by rw [small_truncation_span hact, commute_galois_with_map, valuation_invariant_under_galois_iterate (h_intro_var_14 L w γ hγ.1)]
  have h_val_le_one_2 : w.valuation L ζ ≤ 1 :=
    (pow_le_one_iff d.factorial_ne_zero).1 (by rw [← map_pow, hgen.prim.pow_eq_one, map_one])
  have vb : ∀ a, w.valuation L ((H a).pair_def ζ x) ≤ w.valuation L (mobius_transforms (u a) (x (A a))) := fun a => by
    simp only [hH, branch_data.pair_def, branch_data_tuple_constructor, Bool.false_eq_true, ite_false, add_zero]
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul, map_pow, orbit_action]
    exact mul_le_of_le_one_left' (pow_le_one' h_val_le_one_2 _)
  have e1 : ∀ a, 1 / (e (A a) : ℝ) ≤ 1 := fun a =>
    (div_le_one (Nat.cast_pos.2 (he _).1)).2 (Nat.one_le_cast.2 (he _).1)
  set defect_quantity : Fin s → ℝ := fun a => normalized_valuation_ratio_core_diophantine_approximation w q ((H a).pair_def ζ x) - normalized_valuation_ratio_core_diophantine_approximation w q (mobius_transforms (u a) (x (A a))) +
    if w.valuation L (x (A a)) = 1 ∧ w.valuation L (1 - x (A a)) = 1 then 1 - 1 / (e (A a) : ℝ) else 1 with h_t_bound
  have s0 : ∀ a, 0 ≤ defect_quantity a := fun a => by
    refine add_nonneg (sub_nonneg.2 (valuation_antitone_valuation_properties_and_galois_action hw (index_three a) (cast_ne_zero_2 a).1 (vb a))) ?_
    split_ifs
    exacts [sub_nonneg.2 (e1 a), zero_le_one]
  have s1 : ∀ a, w.valuation L ((H a).pair_def ζ x) ≠ 1 → 1 ≤ defect_quantity a := fun a ha => by
    have low := valuation_antitone_valuation_properties_and_galois_action hw (index_three a) (cast_ne_zero_2 a).1 (vb a)
    simp only [h_t_bound]
    split_ifs with hc
    · rw [hu3 a hc] at low ⊢
      obtain ⟨eigenvector_derivation, sigma_tendsto_at_top⟩ := h_eigenvalue h_intro_var_32 L ζ x w q γ π (u a) (A a) (κ a) (e (A a)) hgen.prim hact
      suffices 1 / (e (A a) : ℝ) ≤ normalized_valuation_ratio_core_diophantine_approximation w q ((H a).pair_def ζ x) by linarith
      by_cases hk : (κ a : ℕ) = 0
      · rw [hk, pow_zero, one_mul] at eigenvector_derivation
        have fix : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) ((H a).pair_def ζ x) := eigenvector_derivation
        obtain ⟨n, hn⟩ := h_intro_var_32 L w q _ hw fun h hh => (Subgroup.zpowers_le.2 fix (hγ.2 h hh) :)
        have pos : 0 < normalized_valuation_ratio_core_diophantine_approximation w q ((H a).pair_def ζ x) :=
          low.lt_of_ne fun h => ha (((subalgebra_extension_existence.valuation_axioms_hold_witt_coefficient_bounds L w q hw).2.2 _ (index_three a)).2.2 h.symm)
        rw [hn] at pos ⊢
        exact (e1 a).trans (by exact_mod_cast pos)
      · refine sigma_tendsto_at_top hw hd hγ hk (he _).1 (fun j => ?_) (fun j => (orbit_action a j).trans_le (hu1 a)) (index_three a)
        rw [small_truncation_span hact, ← AlgEquiv.mul_apply, pow_mul_comm, AlgEquiv.mul_apply, (he _).2]
    · linarith
  have key : valuation_indicator_algebraic_height_bounds_5 ζ x w H ≤ ∑ a, defect_quantity a := by
    rw [valuation_indicator_algebraic_height_bounds_5]
    split_ifs with cubic_diophantine_bound_for_helper_fn
    · exact Finset.sum_nonneg fun a _ => s0 a
    · obtain ⟨a, ha⟩ := not_forall.1 cubic_diophantine_bound_for_helper_fn
      exact (s1 a ha).trans (Finset.single_le_sum (fun a _ => s0 a) (Finset.mem_univ a))
  simp only [h_t_bound, Finset.sum_add_distrib, Finset.sum_sub_distrib] at key ⊢
  linarith

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
