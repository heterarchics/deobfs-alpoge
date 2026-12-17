module
public import Proofs.symplectic_generating_forms
public import Proofs.symplectic_congruence_subgroup

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix symplectic_congruence_subgroup

variable {g : ℕ}

private def valid_params_structure (F : Finset (Fin g)) (p : Fin g) (a c : Fin g → ℤ) : Prop :=
  (∀ j ∉ F, a j = 0 ∧ c j = 0) ∧ primitive_vector (Sum.elim a c) ∧ a p % 2 = 1 ∧
    (∀ i, i ≠ p → a i % 2 = 0) ∧ ∀ i, c i % 2 = 0

private lemma valid_params_structure.parity_condition_preserved {F : Finset (Fin g)} {p : Fin g} {a c a' c' : Fin g → ℤ}
    (h : valid_params_structure F p a c) {m : symplecticGroup (Fin g) ℤ} (hm : m ∈ principal_congruence_subgroup_symplectic_congruence_subgroup g)
    (isderm_implies_homogeneity : fixes_basis_vectors_outside_finset F m) (boolean_component_weight : m.1 *ᵥ Sum.elim a c = Sum.elim a' c') :
    valid_params_structure F p a' c' := by
  obtain ⟨hs, hprim, h1, h2, h3⟩ := h
  have hd : ∀ x, (2 : ℤ) ∣ Sum.elim a' c' x - Sum.elim a c x := fun x => by
    rw [← boolean_component_weight]; exact congruent_two_matvec_congruent_id (principal_congruence_subgroup_mod_two hm) _ x
  refine ⟨fun j hj => ?_, by rw [← boolean_component_weight]; exact hprim.parity_condition_preserved m, ?_, fun i hi => ?_, fun i => ?_⟩
  · have e := isderm_implies_homogeneity.symplectic_fixes_outside_support (Sum.elim a c) hj
    rw [boolean_component_weight] at e
    simp only [Sum.elim_inl, Sum.elim_inr] at e
    exact ⟨e.1.trans (hs j hj).1, e.2.trans (hs j hj).2⟩
  · have e := hd (Sum.inl p)
    simp only [Sum.elim_inl] at e
    omega
  · have e := hd (Sum.inl i)
    simp only [Sum.elim_inl] at e
    have := h2 i hi
    omega
  · have e := hd (Sum.inr i)
    simp only [Sum.elim_inr] at e
    have := h3 i
    omega

private def is_approximately_pth_power (F : Finset (Fin g)) (p : Fin g) (a c : Fin g → ℤ) : Prop :=
  ∃ h : symplecticGroup (Fin g) ℤ, h ∈ principal_congruence_subgroup_symplectic_congruence_subgroup g ∧ fixes_basis_vectors_outside_finset F h ∧
    h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0

private def sum_nat_abs_except (p : Fin g) (f : Fin g → ℤ) : ℕ :=
  ∑ i ∈ Finset.univ.erase p, (f i).natAbs

private lemma sum_nat_abs_congr {p : Fin g} {f f' : Fin g → ℤ} (h : ∀ i, i ≠ p → f' i = f i) :
    sum_nat_abs_except p f' = sum_nat_abs_except p f :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.ne_of_mem_erase hi)]

private lemma sum_nat_abs_strict_decrease {p i : Fin g} {f f' : Fin g → ℤ} (hip : i ≠ p)
    (h : ∀ x, x ≠ i → x ≠ p → f' x = f x) (hi : (f' i).natAbs < (f i).natAbs) :
    sum_nat_abs_except p f' < sum_nat_abs_except p f := by
  refine Finset.sum_lt_sum (fun x hx => ?_) ⟨i, Finset.mem_erase.2 ⟨hip, Finset.mem_univ _⟩, hi⟩
  by_cases hxi : x = i
  · subst hxi; exact hi.le
  · rw [h x hxi (Finset.ne_of_mem_erase hx)]

private lemma exists_smaller_mod_addition (x y : ℤ) (hy : y ≠ 0) (h : y.natAbs < x.natAbs) :
    ∃ k : ℤ, (x + 2 * k * y).natAbs < x.natAbs := by
  refine ⟨if (0 < x) = (0 < y) then -1 else 1, ?_⟩
  split_ifs with hs <;> simp at hs <;> omega

private lemma reduce_to_single_pivot (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) :
    ∀ n₁ n₂ n₃ n₄ : ℕ, ∀ a c : Fin g → ℤ, (a p).natAbs = n₁ → sum_nat_abs_except p c = n₂ →
      (c p).natAbs = n₃ → sum_nat_abs_except p a = n₄ → valid_params_structure F p a c → is_approximately_pth_power F p a c := by
  intro n₁
  induction n₁ using Nat.strong_induction_on with
  | _ n₁ ih₁ =>
  intro n₂
  induction n₂ using Nat.strong_induction_on with
  | _ n₂ ih₂ =>
  intro n₃
  induction n₃ using Nat.strong_induction_on with
  | _ n₃ h_sum_congr =>
  intro n₄
  induction n₄ using Nat.strong_induction_on with
  | _ n₄ h_26 =>
  intro a c hn₁ hn₂ hn₃ hn₄ hA
  subst hn₁ hn₂ hn₃ hn₄
  obtain ⟨hs, hprim, hp1, hpa, hpc⟩ := hA
  have isderm_implies_vanishing : ∀ i, (a i ≠ 0 ∨ c i ≠ 0) → i ∈ F := fun i hi => by
    by_contra h
    rcases hi with hi | hi
    · exact hi (hs i h).1
    · exact hi (hs i h).2
  have step : ∀ (m : symplecticGroup (Fin g) ℤ) (a' c' : Fin g → ℤ), m ∈ principal_congruence_subgroup_symplectic_congruence_subgroup g →
      fixes_basis_vectors_outside_finset F m → m.1 *ᵥ Sum.elim a c = Sum.elim a' c' →
      (valid_params_structure F p a' c' → is_approximately_pth_power F p a' c') → is_approximately_pth_power F p a c := by
    intro m a' c' hm isderm_implies_homogeneity alg_hom_result hr
    obtain ⟨h, hh, h_inductive_result_2, h_log_height_eq_2⟩ := hr (valid_params_structure.parity_condition_preserved ⟨hs, hprim, hp1, hpa, hpc⟩ hm isderm_implies_homogeneity alg_hom_result)
    exact ⟨h * m, mul_mem hh hm, h_inductive_result_2.mul isderm_implies_homogeneity, by
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, alg_hom_result, h_log_height_eq_2]⟩
  have hap : a p ≠ 0 := by omega
  by_cases hcp : c p = 0
  swap
  · have kernel_nonzero : (c p).natAbs ≠ (a p).natAbs := by have := hpc p; omega
    rcases lt_or_gt_of_ne kernel_nonzero with hlt | hgt
    · obtain ⟨k, hk⟩ := exists_smaller_mod_addition                       (a p) (c p) hcp hlt
      have hlt' : ((a + Pi.single p (2 * k * c p)     : Fin g → ℤ) p).natAbs < (a p).natAbs := by
        simpa using hk
      exact step _ _ _ (transvection_diag_in_generating_set p k) (elem_lower_add_left_supported         hp k) (elem_lower_add_left_action p k a c)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl    rfl h'
    · obtain ⟨k, hk⟩ := exists_smaller_mod_addition                       (c p) (a p) hap hgt
      have hlt' : ((Pi.single p (2 * k * a p) + c     : Fin g → ℤ) p).natAbs < (c p).natAbs := by
        simpa [add_comm] using hk
      exact step _ _ _ (elem_upper_add_left_mem_gen_elem_mat p k) (elem_upper_add_left_supported         hp k)
        (elem_upper_add_left_action p k a c)
        fun h' => h_sum_congr _ hlt' _ _ _ rfl (sum_nat_abs_congr   fun i hi => by simp [hi]) rfl rfl h'
  by_cases hC : ∃ i, i ≠ p ∧ c i ≠ 0
  · obtain ⟨i, hip, hci⟩ := hC
    have not_in_separation := isderm_implies_vanishing i (Or.inr hci)
    have kernel_nonzero : (c i).natAbs ≠ (a p).natAbs := by have := hpc i; omega
    rcases lt_or_gt_of_ne kernel_nonzero with hlt | hgt
    · obtain ⟨k, hk⟩ := exists_smaller_mod_addition (a p) (c i) hci hlt
      have hlt' :
          ((a + Pi.single i (2 * k * c p) + Pi.single p (2 * k * c i) : Fin g → ℤ) p).natAbs <
            (a p).natAbs := by simpa [hcp, hip] using hk
      exact step _ _ _ (transvection_offdiag_in_generating_set i p k) (in_relation_set_symplectic_congruence_subgroup_4 not_in_separation hp k) (action_on_split_symplectic_congruence_subgroup_4 i p k a c)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl rfl h'
    · obtain ⟨k, hk⟩ := exists_smaller_mod_addition (c i) (a p) hap hgt
      have hlt' : sum_nat_abs_except p (c + Pi.single i (2 * k * a p) + Pi.single p (2 * k * a i)) <
          sum_nat_abs_except p c := sum_nat_abs_strict_decrease hip (fun x hxi hxp => by simp [hxi, hxp])
            (by simpa [hip] using hk)
      exact step _ _ _ (elem_in_generators_symplectic_congruence_subgroup_2 i p k) (in_relation_set_symplectic_congruence_subgroup_5 not_in_separation hp k)
        (action_on_split_symplectic_congruence_subgroup_5 i p k a c)
        fun h' => ih₂ _ hlt' _ _ _ _ rfl rfl rfl rfl h'
  push Not at hC
  have hc0 : c = 0 := funext fun i => by
    by_cases hi : i = p
    · subst hi; exact hcp
    · exact hC i hi
  subst hc0
  by_cases hA' : ∃ i, i ≠ p ∧ a i ≠ 0
  · obtain ⟨i, hip, hai⟩ := hA'
    have not_in_separation := isderm_implies_vanishing i (Or.inl hai)
    have kernel_nonzero : (a i).natAbs ≠ (a p).natAbs := by have := hpa i hip; omega
    rcases lt_or_gt_of_ne kernel_nonzero with hlt | hgt
    · obtain ⟨k, hk⟩ := exists_smaller_mod_addition (a p) (a i) hai hlt
      have hlt' : ((a + Pi.single p (2 * k * a i) : Fin g → ℤ) p).natAbs < (a p).natAbs := by
        simpa using hk
      exact step _ (a + Pi.single p (2 * k * a i)) 0 (elem_swap_add_mem_gen_elem_mat p i k (Ne.symm hip))
        (elem_swap_add_supported hp not_in_separation k _) (by rw [elem_swap_add_action]; simp)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl rfl h'
    · obtain ⟨k, hk⟩ := exists_smaller_mod_addition (a i) (a p) hap hgt
      have hlt' : sum_nat_abs_except p (a + Pi.single i (2 * k * a p)) < sum_nat_abs_except p a :=
        sum_nat_abs_strict_decrease hip (fun x hxi _ => by simp [hxi]) (by simpa using hk)
      exact step _ (a + Pi.single i (2 * k * a p)) 0 (elem_swap_add_mem_gen_elem_mat i p k hip)
        (elem_swap_add_supported not_in_separation hp k _) (by rw [elem_swap_add_action]; simp)
        fun h' => h_26 _ hlt' _ _ (by simp [Ne.symm hip]) rfl rfl rfl h'
  push Not at hA'
  obtain ⟨u, ha⟩ : ∃ u, a = Pi.single p u := ⟨a p, funext fun x => by
    by_cases hx : x = p
    · subst hx; simp
    · simp [hx, hA' x hx]⟩
  subst ha
  have hu : IsUnit u := hprim u (fun x => by
    cases x with
    | inl x => by_cases hx : x = p <;> simp [hx]
    | inr x => simp)
  rcases Int.isUnit_iff.1 hu with rfl | rfl
  · exact ⟨1, one_mem _, identity_supported F, by rw [OneMemClass.coe_one, one_mulVec]⟩
  · refine ⟨symplectic_negation_at_p p, elem_in_generators_symplectic_congruence_subgroup_4 p, in_relation_set_symplectic_congruence_subgroup_7 hp, ?_⟩
    rw [action_on_split_symplectic_congruence_subgroup_7]
    congr 1
    · funext x; simp [Pi.single_apply]; split_ifs <;> omega
    · simp

private lemma pivot_stabilizer_exists (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (a c : Fin g → ℤ)
    (hs : ∀ j ∉ F, a j = 0 ∧ c j = 0) (hcp : c p = 1) (main_implication_one_holds_number_theoretic_transfer : ∀ i, a i % 2 = 0)
    (norm_inv_two_complex_le_one : ∀ i, i ≠ p → c i % 2 = 0) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ principal_congruence_subgroup_symplectic_congruence_subgroup g ∧ fixes_basis_vectors_outside_finset F h ∧
      h.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      h.1 *ᵥ Sum.elim a c = Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set e : Fin g → ℤ := Pi.single p 1 with he
  set S : Matrix (Fin g) (Fin g) ℤ := single p p (a ⬝ᵥ c) - (vecMulVec a e + vecMulVec e a)
    with h_s_def_3
  have hS : Sᵀ = S := by
    rw [h_s_def_3, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e a)]
  set b : Fin g → ℤ := fun i => a i / 2 with b_def_3
  have hab : a = 2 • b := funext fun i => by
    simp only [Pi.smul_apply, b_def_3, nsmul_eq_mul, Nat.cast_ofNat]
    have := main_implication_one_holds_number_theoretic_transfer i
    omega
  set S' : Matrix (Fin g) (Fin g) ℤ := single p p (b ⬝ᵥ c) - (vecMulVec b e + vecMulVec e b)
    with filtered_set
  have hS' : S'ᵀ = S' := by
    rw [filtered_set, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e b)]
  have hS2 : S = 2 • S' := by
    rw [h_s_def_3, filtered_set, hab, smul_dotProduct]
    ext x y
    simp [vecMulVec_apply, single_apply]
    split_ifs <;> ring
  set d : Fin g → ℤ := c - e with h_diff_def
  have hd : d p = 0 := by simp [h_diff_def, he, hcp]
  have iterated_deriv_eq : vecMulVec e d * vecMulVec e d = 0 := by
    ext x y
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single p (fun z _ hz => by simp [he, hz]) (by simp)]
    simp [hd]
  have hUV : (1 + vecMulVec e d) * (1 - vecMulVec e d) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, iterated_deriv_eq]; abel
  have hU : congruent_identity_mod_n 2 (1 + vecMulVec e d) := congruent_two_iff_entrywise.2 fun x y => by
    simp only [add_sub_cancel_left, vecMulVec_apply]
    apply Dvd.dvd.mul_left
    by_cases hy : y = p
    · subst hy; simp [hd]
    · have := norm_inv_two_complex_le_one y hy
      simp [h_diff_def, he, hy]
      omega
  have hSc : a + S *ᵥ c = 0 := by
    funext x
    simp [h_s_def_3, sub_mulVec, add_mulVec, vecMulVec_mulVec, single_mulVec, he, hcp,
      Pi.single_apply, Function.update_apply]
  refine ⟨unit_block_symplectic _ _ hUV * symm_block_symplectic S hS,
    mul_mem (inverse_pair_is_symplectic _ _ _ hU) (upper_block_in_subgroup _ S' _ hS' hS2), ?_, ?_, ?_⟩
  · intro j hj
    have h_nonneg_3 : p ≠ j := fun h => hj (h ▸ hp)
    have hdj : d j = 0 := by simp [h_diff_def, he, (hs j hj).2, Ne.symm h_nonneg_3]
    have h_sv_single_zero : S *ᵥ Pi.single j 1 = 0 := by
      funext x
      simp [h_s_def_3, he, h_nonneg_3, Ne.symm h_nonneg_3, (hs j hj).1, Pi.single_apply, vecMulVec_apply]
    constructor
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upper_block_action, diagonal_block_action]
      congr 1 <;> funext x <;>
        simp [he, hdj, Pi.single_apply, vecMulVec_apply, one_apply]
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upper_block_action, h_sv_single_zero,
        diagonal_block_action]
      congr 1 <;> funext x <;>
        simp [he, Ne.symm h_nonneg_3, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upper_block_action, diagonal_block_action]
    congr 1 <;> funext x <;>
      simp [he, hd, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upper_block_action, hSc, diagonal_block_action]
    congr 1 <;> funext x <;>
      simp [sub_mulVec, vecMulVec_mulVec, he, h_diff_def, hcp, Pi.single_apply]

private lemma congruent_identity_mod_n.mod2_matrix_offdiag_condition {ι : Type} [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hM : congruent_identity_mod_n 2 M) (x y : ι) : (M x y - if x = y then 1 else 0) % 2 = 0 := by
  have := congruent_two_iff_entrywise.1 hM x y
  simp only [Matrix.sub_apply, one_apply] at this
  omega

private lemma fix_basis_vectors_mod2 (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F)
    (γ : symplecticGroup (Fin g) ℤ) (hγ : fixes_basis_vectors_outside_finset F γ) (bounded_shift_3 : congruent_identity_mod_n 2 γ.1) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ principal_congruence_subgroup_symplectic_congruence_subgroup g ∧ fixes_basis_vectors_outside_finset F h ∧
      (h * γ).1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      (h * γ).1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) =
        Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set v := γ.1 *ᵥ Sum.elim (Pi.single p 1) 0 with boolean_component_weight
  have integrality_under_hasse_derivative_property : ∀ j ∉ F, (v ∘ Sum.inl) j = 0 ∧ (v ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, boolean_component_weight, symplectic_action_on_pivot,
      fixing_inl_implies_inr_row γ j (hγ j hj).1, fixing_inr_implies_inl_row γ j (hγ j hj).2]
    simp [J, one_apply, hpj]
  have hprim : primitive_vector (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) := by
    rw [Sum.elim_comp_inl_inr, boolean_component_weight]
    refine primitive_vector.parity_condition_preserved (fun d hd => isUnit_of_dvd_one ?_) γ
    simpa using hd (Sum.inl p)
  have hadm : valid_params_structure F p (v ∘ Sum.inl) (v ∘ Sum.inr) := by
    refine ⟨integrality_under_hasse_derivative_property, hprim, ?_, fun i hi => ?_, fun i => ?_⟩
    · have h0 := bounded_shift_3.mod2_matrix_offdiag_condition (Sum.inl p) (Sum.inl p)
      simp only [↓reduceIte] at h0
      simp only [Function.comp_apply, boolean_component_weight, symplectic_action_on_pivot]
      omega
    · have h0 := bounded_shift_3.mod2_matrix_offdiag_condition (Sum.inl i) (Sum.inl p)
      simp only [Sum.inl.injEq, hi, ↓reduceIte] at h0
      simp only [Function.comp_apply, boolean_component_weight, symplectic_action_on_pivot]
      omega
    · have h0 := bounded_shift_3.mod2_matrix_offdiag_condition (Sum.inr i) (Sum.inl p)
      simp only [reduceCtorEq, ↓reduceIte] at h0
      simp only [Function.comp_apply, boolean_component_weight, symplectic_action_on_pivot]
      omega
  obtain ⟨h₁, hh₁, hF₁, hv₁⟩ := reduce_to_single_pivot F p hp _ _ _ _ _ _ rfl rfl rfl rfl hadm
  rw [Sum.elim_comp_inl_inr] at hv₁
  set δ := h₁ * γ with hδ
  have hδ₁ : δ.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 := by
    rw [hδ, MulMemClass.coe_mul, ← mulVec_mulVec, ← boolean_component_weight, hv₁]
  have h_det_eq_5 : fixes_basis_vectors_outside_finset F δ := hF₁.mul hγ
  have hδ2 : congruent_identity_mod_n 2 δ.1 := by
    rw [hδ, MulMemClass.coe_mul]
    exact congruent_two_mul (principal_congruence_subgroup_mod_two hh₁) bounded_shift_3
  set w := δ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) with hw
  have theta_series_eq : ∀ j ∉ F, (w ∘ Sum.inl) j = 0 ∧ (w ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, hw, symplectic_mul_single_inr_eval,
      fixing_inl_implies_inr_row δ j (h_det_eq_5 j hj).1, fixing_inr_implies_inl_row δ j (h_det_eq_5 j hj).2]
    simp [J, one_apply, hpj]
  have hwp : (w ∘ Sum.inr) p = 1 := by
    simp only [Function.comp_apply, hw, symplectic_mul_single_inr_eval, fixing_inl_implies_inr_row δ p hδ₁]
    simp [J]
  have hwa : ∀ i, (w ∘ Sum.inl) i % 2 = 0 := fun i => by
    have h0 := hδ2.mod2_matrix_offdiag_condition (Sum.inl i) (Sum.inr p)
    simp only [reduceCtorEq, ↓reduceIte] at h0
    simp only [Function.comp_apply, hw, symplectic_mul_single_inr_eval]
    omega
  have hwc : ∀ i, i ≠ p → (w ∘ Sum.inr) i % 2 = 0 := fun i hi => by
    have h0 := hδ2.mod2_matrix_offdiag_condition (Sum.inr i) (Sum.inr p)
    simp only [Sum.inr.injEq, hi, ↓reduceIte] at h0
    simp only [Function.comp_apply, hw, symplectic_mul_single_inr_eval]
    omega
  obtain ⟨h₂, hh₂, hF₂, he₂, hf₂⟩ := pivot_stabilizer_exists F p hp _ _ theta_series_eq hwp hwa hwc
  rw [Sum.elim_comp_inl_inr] at hf₂
  refine ⟨h₂ * h₁, mul_mem hh₂ hh₁, hF₂.mul hF₁, ?_, ?_⟩
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, hδ₁, he₂]
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, ← hw, hf₂]

private lemma symplectic_group_membership (F : Finset (Fin g)) :
    ∀ γ : symplecticGroup (Fin g) ℤ, fixes_basis_vectors_outside_finset F γ → congruent_identity_mod_n 2 γ.1 →
      γ ∈ principal_congruence_subgroup_symplectic_congruence_subgroup g := by
  induction F using Finset.induction_on with
  | empty =>
    intro γ hγ _
    have h_gamma_bound_4 : γ = 1 := by
      apply Subtype.ext
      ext x y
      rw [OneMemClass.coe_one]
      cases y with
      | inl j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).1 x
        rw [symplectic_action_on_pivot, sum_elim_inl_single_symplectic_congruence_subgroup] at this
        rw [this]; simp [one_apply, Pi.single_apply]
      | inr j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).2 x
        rw [symplectic_mul_single_inr_eval, sum_elim_inr_single_symplectic_congruence_subgroup] at this
        rw [this]; simp [one_apply, Pi.single_apply]
    rw [h_gamma_bound_4]; exact one_mem _
  | insert p F hp ih =>
    intro γ hγ bounded_shift_3
    obtain ⟨h, hh, h_inductive_result_2, h₁, h₂⟩ :=
      fix_basis_vectors_mod2 _ p (Finset.mem_insert_self p F) γ hγ bounded_shift_3
    have hF : fixes_basis_vectors_outside_finset F (h * γ) := by
      intro j hj
      by_cases h_nonneg_3 : j = p
      · subst h_nonneg_3; exact ⟨h₁, h₂⟩
      · exact (h_inductive_result_2.mul hγ) j (by simp [h_nonneg_3, hj])
    have hc : congruent_identity_mod_n 2 (h * γ).1 := by
      rw [MulMemClass.coe_mul]
      exact congruent_two_mul (principal_congruence_subgroup_mod_two hh) bounded_shift_3
    have hγ' : γ = h⁻¹ * (h * γ) := by group
    rw [hγ']
    exact mul_mem (inv_mem hh) (ih _ hF hc)

theorem symplectic_generated_by_forms_gaussian_theta_transformations_3 : symplectic_generated_by_forms_gaussian_theta_transformations_2 := by
  intro g γ hγ h2
  exact element_in_submonoid_closure (γ := ⟨γ, hγ⟩)
    (symplectic_group_membership Finset.univ ⟨γ, hγ⟩
      (fun j hj => absurd (Finset.mem_univ j) hj) h2)

end bounded_height_framework.gaussian_theta_transformations
