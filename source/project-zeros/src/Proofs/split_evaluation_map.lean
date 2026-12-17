module

public import Proofs.combined_shifted_map_entropy
public import Proofs.decomposition_approximation

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.evaluation_map_split

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def crt_project_to_divisor (E : main_structure_spectral_character_approximation L) {ι κ : Type} (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (r : ℕ) {q q' : ℕ} (X : κ → product_finite_type → vec_mod_q E.w.D q)
    (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q') (k₁ : κ) : product_finite_type → vec_mod_q E.w.D (E.P ^ r) :=
  fun o => E.lift_to_power r (full_theorem_hypotheses_bundle (block_diagonal_matrix_house_bound_infrastructure k₁)) o + E.lift_to_power r (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k₁) o

def split_high_low (E : main_structure_spectral_character_approximation L) {ι κ : Type} (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (r : ℕ) {q q' : ℕ} (X : κ → product_finite_type → vec_mod_q E.w.D q)
    (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q') (k₁ : κ) :
    product_finite_type → (κ → vec_mod_q E.w.D q) × ({b : ι // b ≠ block_diagonal_matrix_house_bound_infrastructure k₁} → vec_mod_q E.w.D (E.P ^ r)) :=
  fun o => (fun k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o, fun b => E.lift_to_power r (full_theorem_hypotheses_bundle b.1) o)

theorem decompose_zmod_fin (E : main_structure_spectral_character_approximation L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → product_finite_type → vec_mod_q E.w.D q)
    (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q') (infinite_place_coefficient_data : ℕ) (hF : E.parameter_constraints_diophantine_approximation_main_10 infinite_place_coefficient_data block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle) (r : ℕ)
    (hr : E.P ^ r ∣ q') (h_lin_indep_3 : (r : ℝ) ≤ E.Z ^ 3) (k₁ : κ) :
    uniform_random_variable (shifted_pair (crt_project_to_divisor E block_diagonal_matrix_house_bound_infrastructure r X full_theorem_hypotheses_bundle k₁) (split_high_low E block_diagonal_matrix_house_bound_infrastructure r X full_theorem_hypotheses_bundle k₁)) ∧
      probability_x (fun o => E.lift_to_power r (X k₁) o ≠ crt_project_to_divisor E block_diagonal_matrix_house_bound_infrastructure r X full_theorem_hypotheses_bundle k₁ o) ≤ E.sc.τ / 32 ∧
      kernel_quotient_path_construction E.w.W (shifted_pair (crt_project_to_divisor E block_diagonal_matrix_house_bound_infrastructure r X full_theorem_hypotheses_bundle k₁) (split_high_low E block_diagonal_matrix_house_bound_infrastructure r X full_theorem_hypotheses_bundle k₁)) = E.combined_mf_with_pair block_diagonal_matrix_house_bound_infrastructure (E.P ^ r) X full_theorem_hypotheses_bundle ∧
      Loc (E.lift_to_power r (X k₁)) ∧
      Real.log (Fintype.card (vec_mod_q E.w.D (E.P ^ r))) ≤ E.Z ^ 4 ∧
      Real.log (Fintype.card ((κ → vec_mod_q E.w.D q) × ({b : ι // b ≠ block_diagonal_matrix_house_bound_infrastructure k₁} → vec_mod_q E.w.D (E.P ^ r)))) ≤
        2 * E.Z ^ (infinite_place_coefficient_data + 4) := by
  classical
  have hV := spectral_character_approximation.approximation_decomposition_bounds.sum_elim_family_construction E block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle infinite_place_coefficient_data hF
  set b₀ := block_diagonal_matrix_house_bound_infrastructure k₁ with hb₀
  have hρ : ∀ {n : ℕ} (x : vec_mod_q E.w.D n) (j : E.w.D),
      additive_combinatorics_sieve.Field.basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ r) (additive_combinatorics_sieve.Field.lift_vec_to_O (E.w.basis_poly_term 1) x) j = (((x j).val : ℤ) : ZMod (E.P ^ r)) := by
    intro n x j
    show (((E.w.basis_poly_term 1).repr (additive_combinatorics_sieve.Field.lift_vec_to_O (E.w.basis_poly_term 1) x) j : ℤ) : ZMod (E.P ^ r)) = _
    rw [additive_combinatorics_sieve.Field.lift_vec_to_O, Module.Basis.repr_sum_self]
  let φ : vec_mod_q E.w.D q' →+ vec_mod_q E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom hr (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  have hφ : ∀ x : vec_mod_q E.w.D q', additive_combinatorics_sieve.Field.basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ r) (additive_combinatorics_sieve.Field.lift_vec_to_O (E.w.basis_poly_term 1) x) = φ x := by
    intro x
    funext j
    rw [hρ]
    show (((x j).val : ℤ) : ZMod (E.P ^ r)) = ZMod.castHom hr (ZMod (E.P ^ r)) (x j)
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]
  have hs_mem : Function.Surjective φ := by
    intro z
    have hs := ZMod.ringHom_surjective (ZMod.castHom hr (ZMod (E.P ^ r)))
    refine ⟨fun j => Classical.choose (hs (z j)), funext fun j => ?_⟩
    exact Classical.choose_spec (hs (z j))
  let h : (ι → vec_mod_q E.w.D q') × (κ → vec_mod_q E.w.D q) →+
      vec_mod_q E.w.D (E.P ^ r) × ((κ → vec_mod_q E.w.D q) × ({b : ι // b ≠ b₀} → vec_mod_q E.w.D (E.P ^ r))) :=
    { toFun := fun z => (additive_combinatorics_sieve.Field.basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ r) (additive_combinatorics_sieve.Field.lift_vec_to_O (E.w.basis_poly_term 1) (z.1 b₀)),
        (z.2, fun b => additive_combinatorics_sieve.Field.basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ r) (additive_combinatorics_sieve.Field.lift_vec_to_O (E.w.basis_poly_term 1) (z.1 b.1))))
      map_zero' := by
        simp only [hφ, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero] <;> rfl
      map_add' := by
        intro z z'
        simp only [hφ, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Prod.mk_add_mk] <;> rfl }
  have h_approx_cond_14 : Function.Surjective h := by
    rintro ⟨e, a, w⟩
    let g := Function.surjInv hs_mem
    let weighted_assignment_eval : ι → vec_mod_q E.w.D q' := fun b => if hb : b = b₀ then g e else g (w ⟨b, hb⟩)
    refine ⟨(weighted_assignment_eval, a), ?_⟩
    show (additive_combinatorics_sieve.Field.basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ r) (additive_combinatorics_sieve.Field.lift_vec_to_O (E.w.basis_poly_term 1) (weighted_assignment_eval b₀)),
        (a, fun b => additive_combinatorics_sieve.Field.basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ r) (additive_combinatorics_sieve.Field.lift_vec_to_O (E.w.basis_poly_term 1) (weighted_assignment_eval b.1)))) = (e, a, w)
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · show additive_combinatorics_sieve.Field.basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ r) (additive_combinatorics_sieve.Field.lift_vec_to_O (E.w.basis_poly_term 1) (weighted_assignment_eval b₀)) = e
      rw [hφ]
      simp only [weighted_assignment_eval, dif_pos rfl]
      exact Function.surjInv_eq hs_mem e
    · funext b
      show additive_combinatorics_sieve.Field.basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ r) (additive_combinatorics_sieve.Field.lift_vec_to_O (E.w.basis_poly_term 1) (weighted_assignment_eval b.1)) = w b
      rw [hφ]
      simp only [weighted_assignment_eval, dif_neg b.2]
      exact Function.surjInv_eq hs_mem _
  let c : (κ → vec_mod_q E.w.D q) → vec_mod_q E.w.D (E.P ^ r) := fun a =>
    additive_combinatorics_sieve.Field.basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ r) (additive_combinatorics_sieve.Field.lift_vec_to_O (E.w.basis_poly_term 1) (a k₁))
  let g2 : vec_mod_q E.w.D (E.P ^ r) × ((κ → vec_mod_q E.w.D q) × ({b : ι // b ≠ b₀} → vec_mod_q E.w.D (E.P ^ r))) ≃
      vec_mod_q E.w.D (E.P ^ r) × ((κ → vec_mod_q E.w.D q) × ({b : ι // b ≠ b₀} → vec_mod_q E.w.D (E.P ^ r))) :=
    { toFun := fun z => (z.1 + c z.2.1, z.2)
      invFun := fun z => (z.1 - c z.2.1, z.2)
      left_inv := fun z => Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (sub_add_cancel _ _) rfl }
  have extension_defect := uniform_random_variable.comp hV.1 (surjective_add_hom_is_measurable h h_approx_cond_14)
  have threshold_bound_indexing_construction := indep_equiv_map extension_defect g2
  have h_lift_preserves_pair : shifted_pair (crt_project_to_divisor E block_diagonal_matrix_house_bound_infrastructure r X full_theorem_hypotheses_bundle k₁) (split_high_low E block_diagonal_matrix_house_bound_infrastructure r X full_theorem_hypotheses_bundle k₁) =
      fun o => g2 (h ((fun b => full_theorem_hypotheses_bundle b o), fun k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o)) := rfl
  have four_k_eq : uniform_random_variable (X k₁) := (indep_pi_iff.1 (indep_fst hF.2.2.1)).1 k₁
  have log_witness_bound : ∀ (n : ℕ) [NeZero n], Real.log (Fintype.card (vec_mod_q E.w.D n)) = Fintype.card E.w.D * Real.log n := by
    intro n _
    rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow, ZMod.card]
  have direct_sum_zero : 0 ≤ Real.log (E.P : ℝ) := Real.log_natCast_nonneg _
  have card_log_bound_3 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
    have h_z_nonneg : 0 < E.Z := by linarith [E.lower_bound_z]
    rw [← Real.log_pow]
    have hP0 : (0 : ℝ) < E.P := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) E.lower_bound_on_M)
    refine (Real.log_le_log (pow_pos hP0 _) E.pow_le).trans ?_
    exact (Real.log_le_sub_one_of_pos h_z_nonneg).trans (by linarith)
  have weight_decomp_proximity : Real.log (Fintype.card (vec_mod_q E.w.D (E.P ^ r))) ≤ E.Z ^ 4 := by
    rw [log_witness_bound, Nat.cast_pow, Real.log_pow]
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    calc (Fintype.card E.w.D : ℝ) * (r * Real.log (E.P : ℝ)) = r * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ E.Z ^ 3 * E.Z := mul_le_mul h_lin_indep_3 card_log_bound_3 (mul_nonneg (Nat.cast_nonneg _) direct_sum_zero)
          (pow_nonneg (by linarith [E.lower_bound_z]) 3)
      _ = E.Z ^ 4 := by ring
  refine ⟨by rw [h_lift_preserves_pair]; exact threshold_bound_indexing_construction, (hV.2 k₁).2.2 r, ?_, four_k_eq.1.comp (fun x => additive_combinatorics_sieve.Field.basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ r) (additive_combinatorics_sieve.Field.lift_vec_to_O (E.w.basis_poly_term 1) x)), weight_decomp_proximity, ?_⟩
  ·
    unfold main_structure_spectral_character_approximation.combined_mf_with_pair
    apply W_eq_of_mutual_equiv
    · intro o o' he
      have hb := congrArg Prod.fst he
      have ha := congrArg Prod.snd he
      refine Prod.ext ?_ (Prod.ext ha ?_)
      · have h1 : E.lift_to_power r (full_theorem_hypotheses_bundle b₀) o = E.lift_to_power r (full_theorem_hypotheses_bundle b₀) o' := congrFun hb b₀
        have h2 : E.lift_to_power r (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k₁) o = E.lift_to_power r (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k₁) o' :=
          congrArg (fun z => additive_combinatorics_sieve.Field.basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ r) (additive_combinatorics_sieve.Field.lift_vec_to_O (E.w.basis_poly_term 1) z)) (congrFun ha k₁)
        show E.lift_to_power r (full_theorem_hypotheses_bundle b₀) o + E.lift_to_power r (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k₁) o =
          E.lift_to_power r (full_theorem_hypotheses_bundle b₀) o' + E.lift_to_power r (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k₁) o'
        rw [h1, h2]
      · funext b
        exact congrFun hb b.1
    · intro o o' he
      have hE := congrArg Prod.fst he
      have hA := congrArg (fun z => z.2.1) he
      have hR := congrArg (fun z => z.2.2) he
      refine Prod.ext (funext fun b => ?_) hA
      by_cases hb : b = b₀
      · subst hb
        have h2 : E.lift_to_power r (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k₁) o = E.lift_to_power r (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k₁) o' :=
          congrArg (fun z => additive_combinatorics_sieve.Field.basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ r) (additive_combinatorics_sieve.Field.lift_vec_to_O (E.w.basis_poly_term 1) z)) (congrFun hA k₁)
        have h_k_exists_2 : E.lift_to_power r (full_theorem_hypotheses_bundle b₀) o + E.lift_to_power r (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k₁) o =
            E.lift_to_power r (full_theorem_hypotheses_bundle b₀) o' + E.lift_to_power r (E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k₁) o' := hE
        rw [h2] at h_k_exists_2
        exact add_right_cancel h_k_exists_2
      · exact congrFun hR ⟨b, hb⟩
  ·
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Fintype.card_fun (α := κ) (β := vec_mod_q E.w.D q),
      Fintype.card_fun (α := {b : ι // b ≠ b₀}) (β := vec_mod_q E.w.D (E.P ^ r)), Nat.cast_pow, Nat.cast_pow,
      Real.log_pow, Real.log_pow]
    have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith [E.lower_bound_z]
    have hq : (Fintype.card κ : ℝ) * Real.log (Fintype.card (vec_mod_q E.w.D q)) ≤ E.Z ^ infinite_place_coefficient_data := by
      rw [log_witness_bound]
      have := hF.2.2.2.2.2.1
      unfold main_structure_spectral_character_approximation.entropy_bound_diophantine_approximation_main_10 at this
      linarith [mul_assoc (Fintype.card κ : ℝ) (Fintype.card E.w.D) (Real.log q)]
    have hsub : (Fintype.card {b : ι // b ≠ b₀} : ℝ) ≤ E.Z ^ infinite_place_coefficient_data :=
      (Nat.cast_le.2 (Fintype.card_subtype_le _)).trans hF.2.2.2.1
    have hs : (Fintype.card {b : ι // b ≠ b₀} : ℝ) * Real.log (Fintype.card (vec_mod_q E.w.D (E.P ^ r))) ≤
        E.Z ^ (infinite_place_coefficient_data + 4) := by
      rw [pow_add]
      exact mul_le_mul hsub weight_decomp_proximity (Real.log_natCast_nonneg _) (by positivity)
    have h4 : E.Z ^ infinite_place_coefficient_data ≤ E.Z ^ (infinite_place_coefficient_data + 4) := pow_le_pow_right₀ jac_det_field (by omega)
    linarith

end spectral_character_approximation.evaluation_map_split

end
