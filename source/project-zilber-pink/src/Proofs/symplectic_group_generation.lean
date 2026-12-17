module
public import Proofs.fourier_vanishing_ideal

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix

variable {g : ℕ}

private def symplectic_subgroup_generated (g : ℕ) : Subgroup (symplecticGroup (Fin g) ℤ) :=
  Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ}

private def symm_block_symplectic (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 S 0 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp [hS], by simp⟩⟩

private def symm_block_symplectic_lower (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 0 S 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp [hS], by simp, by simp⟩⟩

private def unit_block_symplectic (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks U 0 0 Vᵀ, SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
    rw [← transpose_mul, mul_eq_one_comm.1 h]; simp⟩⟩

private lemma upper_block_in_subgroup (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symm_block_symplectic S hS ∈ symplectic_subgroup_generated g :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨S, hS, rfl⟩))

private lemma inverse_pair_is_symplectic (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    unit_block_symplectic U V h ∈ symplectic_subgroup_generated g := by
  refine Subgroup.subset_closure (Or.inr (Or.inr ⟨U, isUnit_det_of_right_inverse h, ?_⟩))
  simp [unit_block_symplectic, inv_eq_right_inv h]

private lemma lower_block_in_subgroup (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symm_block_symplectic_lower S hS ∈ symplectic_subgroup_generated g := by
  have left_kernel_of_one_minus_eps : SymplecticGroup.symJ (Fin g) ℤ ∈ symplectic_subgroup_generated g :=
    Subgroup.subset_closure (Or.inl rfl)
  have hneg : (-S)ᵀ = -S := by rw [transpose_neg, hS]
  have key : symm_block_symplectic_lower S hS = SymplecticGroup.symJ (Fin g) ℤ *
      symm_block_symplectic (-S) hneg * (SymplecticGroup.symJ (Fin g) ℤ)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    simp [symm_block_symplectic_lower, symm_block_symplectic, SymplecticGroup.coe_J, J, fromBlocks_multiply]
  rw [key]
  exact mul_mem (mul_mem left_kernel_of_one_minus_eps (upper_block_in_subgroup _ _)) (inv_mem left_kernel_of_one_minus_eps)

private lemma upper_block_action (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (symm_block_symplectic S hS).1 *ᵥ Sum.elim a c = Sum.elim (a + S *ᵥ c) c := by
  simp [symm_block_symplectic, fromBlocks_mulVec]

private lemma lower_block_action (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (symm_block_symplectic_lower S hS).1 *ᵥ Sum.elim a c = Sum.elim a (S *ᵥ a + c) := by
  simp [symm_block_symplectic_lower, fromBlocks_mulVec]

private lemma diagonal_block_action (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1)
    (a c : Fin g → ℤ) :
    (unit_block_symplectic U V h).1 *ᵥ Sum.elim a c = Sum.elim (U *ᵥ a) (Vᵀ *ᵥ c) := by
  simp [unit_block_symplectic, fromBlocks_mulVec]

private def fixes_basis_vectors_outside_finset (F : Finset (Fin g)) (γ : symplecticGroup (Fin g) ℤ) : Prop :=
  ∀ j ∉ F, γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0 ∧
    γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)

private lemma fixes_basis_vectors_outside_finset.mul {F : Finset (Fin g)} {γ δ : symplecticGroup (Fin g) ℤ}
    (hγ : fixes_basis_vectors_outside_finset F γ) (hδ : fixes_basis_vectors_outside_finset F δ) : fixes_basis_vectors_outside_finset F (γ * δ) := by
  intro j hj
  simp only [MulMemClass.coe_mul, ← mulVec_mulVec, (hδ j hj).1, (hδ j hj).2, (hγ j hj).1,
    (hγ j hj).2, and_self]

private lemma sum_elim_inl_single_symplectic_congruence_subgroup (j : Fin g) :
    (Sum.elim (Pi.single j 1) 0 : Fin g ⊕ Fin g → ℤ) = Pi.single (Sum.inl j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

private lemma sum_elim_inr_single_symplectic_congruence_subgroup (j : Fin g) :
    (Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) : Fin g ⊕ Fin g → ℤ) =
      Pi.single (Sum.inr j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

private lemma fixing_inl_implies_inr_row (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inr j) y = J (Fin g) ℤ y (Sum.inl j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inl j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← sum_elim_inl_single_symplectic_congruence_subgroup, h] at h2
  rw [sum_elim_inl_single_symplectic_congruence_subgroup, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

private lemma fixing_inr_implies_inl_row (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inl j) y = -J (Fin g) ℤ y (Sum.inr j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inr j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← sum_elim_inr_single_symplectic_congruence_subgroup, h] at h2
  rw [sum_elim_inr_single_symplectic_congruence_subgroup, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

private def primitive_vector (v : Fin g ⊕ Fin g → ℤ) : Prop :=
  ∀ d : ℤ, (∀ x, d ∣ v x) → IsUnit d

private lemma primitive_vector.analytic_family_matvec {v : Fin g ⊕ Fin g → ℤ} (boolean_component_weight : primitive_vector v)
    (γ : symplecticGroup (Fin g) ℤ) : primitive_vector (γ.1 *ᵥ v) := by
  intro d hd
  apply boolean_component_weight d
  have hv' : v = (γ⁻¹).1 *ᵥ (γ.1 *ᵥ v) := by
    rw [mulVec_mulVec, ← MulMemClass.coe_mul, inv_mul_cancel]; simp
  intro x
  rw [hv']
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun y _ => Dvd.dvd.mul_left (hd y) _

private def symplectic_transvection_diag (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  symm_block_symplectic (single i i k) (by simp)

private def symplectic_transvection_lower (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  symm_block_symplectic_lower (single i i k) (by simp)

private def symplectic_hyperbolic_element (i j : Fin g) (k : ℤ) (hij : i ≠ j) : symplecticGroup (Fin g) ℤ :=
  unit_block_symplectic (1 + single i j k) (1 - single i j k) (by
    have h0 : single i j k * single i j k = 0 := by simp [Ne.symm hij]
    rw [add_mul, one_mul, mul_sub, mul_one, h0]; abel)

private lemma transvection_diag_in_generating_set (i : Fin g) (k : ℤ) : symplectic_transvection_diag i k ∈ symplectic_subgroup_generated g :=
  upper_block_in_subgroup _ _

private lemma elem_upper_add_left_mem_gen_elem_mat (i : Fin g) (k : ℤ) : symplectic_transvection_lower i k ∈ symplectic_subgroup_generated g :=
  lower_block_in_subgroup _ _

private lemma elem_swap_add_mem_gen_elem_mat (i j : Fin g) (k : ℤ) (hij : i ≠ j) :
    symplectic_hyperbolic_element i j k hij ∈ symplectic_subgroup_generated g :=
  inverse_pair_is_symplectic _ _ _

private lemma elem_lower_add_left_action (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (symplectic_transvection_diag i k).1 *ᵥ Sum.elim a c = Sum.elim (a + Pi.single i (k * c i)) c := by
  rw [symplectic_transvection_diag, upper_block_action]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

private lemma elem_upper_add_left_action (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (symplectic_transvection_lower i k).1 *ᵥ Sum.elim a c = Sum.elim a (Pi.single i (k * a i) + c) := by
  rw [symplectic_transvection_lower, lower_block_action]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

private lemma elem_swap_add_action (i j : Fin g) (k : ℤ) (hij : i ≠ j) (a c : Fin g → ℤ) :
    (symplectic_hyperbolic_element i j k hij).1 *ᵥ Sum.elim a c =
      Sum.elim (a + Pi.single i (k * a j)) (c - Pi.single j (k * c i)) := by
  rw [symplectic_hyperbolic_element, diagonal_block_action]
  congr 1 <;> funext x <;>
    simp [add_mulVec, sub_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]

private lemma elem_lower_add_left_supported {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    fixes_basis_vectors_outside_finset F (symplectic_transvection_diag i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [elem_lower_add_left_action] <;> congr 1 <;> funext x <;> simp [Pi.single_apply, hij]

private lemma elem_upper_add_left_supported {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    fixes_basis_vectors_outside_finset F (symplectic_transvection_lower i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [elem_upper_add_left_action] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hij]

private lemma elem_swap_add_supported {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) (hij : i ≠ j) : fixes_basis_vectors_outside_finset F (symplectic_hyperbolic_element i j k hij) := by
  intro l hl
  have zero_set_degree_bound_degree_bounds_and_linear_dependence : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [elem_swap_add_action] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, zero_set_degree_bound_degree_bounds_and_linear_dependence, hjl]

private def action_2 (a c : Fin g → ℤ) : ℕ :=
  ∑ x, ((a x).natAbs + 2 * (c x).natAbs)

private lemma weighted_nat_abs_sum_decreases {a c a' c' : Fin g → ℤ} (i : Fin g)
    (h : ∀ x, x ≠ i → a' x = a x ∧ c' x = c x)
    (hi : (a' i).natAbs + 2 * (c' i).natAbs < (a i).natAbs + 2 * (c i).natAbs) :
    action_2 a' c' < action_2 a c := by
  refine Finset.sum_lt_sum (fun x _ => ?_) ⟨i, Finset.mem_univ _, hi⟩
  by_cases hx : x = i
  · subst hx; exact hi.le
  · rw [(h x hx).1, (h x hx).2]

private lemma exists_reduce_abs_lt (x y : ℤ) (hy : y ≠ 0) (h : y.natAbs ≤ x.natAbs) :
    ∃ k : ℤ, (x + k * y).natAbs < x.natAbs := by
  refine ⟨if (0 < x) = (0 < y) then -1 else 1, ?_⟩
  split_ifs with hs <;> simp at hs <;> omega

private lemma identity_supported (F : Finset (Fin g)) : fixes_basis_vectors_outside_finset F 1 := by
  intro j _
  simp only [OneMemClass.coe_one, one_mulVec, and_self]

private lemma reduce_to_single_pivot (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (n : ℕ) :
    ∀ a c : Fin g → ℤ, action_2 a c = n → (∀ j ∉ F, a j = 0 ∧ c j = 0) →
      primitive_vector (Sum.elim a c) → ∃ h : symplecticGroup (Fin g) ℤ, h ∈ symplectic_subgroup_generated g ∧
        fixes_basis_vectors_outside_finset F h ∧ h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a c hn hs hprim
  have step : ∀ (m : symplecticGroup (Fin g) ℤ) (a' c' : Fin g → ℤ), m ∈ symplectic_subgroup_generated g →
      fixes_basis_vectors_outside_finset F m → m.1 *ᵥ Sum.elim a c = Sum.elim a' c' → action_2 a' c' < action_2 a c →
      (∀ j ∉ F, a' j = 0 ∧ c' j = 0) →
        ∃ h : symplecticGroup (Fin g) ℤ, h ∈ symplectic_subgroup_generated g ∧
          fixes_basis_vectors_outside_finset F h ∧ h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0 := by
    intro m a' c' hm isderm_implies_homogeneity alg_hom_result hw hs'
    obtain ⟨h, hh, h_inductive_result_2, h_log_height_eq_2⟩ := ih _ (hn ▸ hw) a' c' rfl hs' (alg_hom_result ▸ hprim.analytic_family_matvec m)
    exact ⟨h * m, mul_mem hh hm, h_inductive_result_2.mul isderm_implies_homogeneity, by
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, alg_hom_result, h_log_height_eq_2]⟩
  have isderm_implies_vanishing : ∀ i, (a i ≠ 0 ∨ c i ≠ 0) → i ∈ F := fun i hi => by
    by_contra h
    rcases hi with hi | hi
    · exact hi (hs i h).1
    · exact hi (hs i h).2
  have supp : ∀ (i : Fin g) (t : ℤ) (f : Fin g → ℤ), i ∈ F → (∀ j ∉ F, f j = 0) →
      ∀ j ∉ F, (f + Pi.single i t : Fin g → ℤ) j = 0 := by
    intro i t f hi hf j hj
    have : j ≠ i := fun h => hj (h ▸ hi)
    simp [hf j hj, this]
  have coeff_support_x : ∀ (i : Fin g) (t : ℤ) (f : Fin g → ℤ), i ∈ F → (∀ j ∉ F, f j = 0) →
      ∀ j ∉ F, (Pi.single i t + f : Fin g → ℤ) j = 0 := by
    intro i t f hi hf j hj
    rw [add_comm]; exact supp i t f hi hf j hj
  by_cases hA : ∃ i, a i ≠ 0 ∧ c i ≠ 0
  · obtain ⟨i, hai, hci⟩ := hA
    have not_in_separation := isderm_implies_vanishing i (Or.inl hai)
    rcases le_or_gt (c i).natAbs (a i).natAbs with hle | hlt
    · obtain ⟨k, hk⟩ := exists_reduce_abs_lt (a i) (c i) hci hle
      exact step (symplectic_transvection_diag i k) _ _ (transvection_diag_in_generating_set i k) (elem_lower_add_left_supported not_in_separation k)
        (elem_lower_add_left_action i k a c) (weighted_nat_abs_sum_decreases i (fun x hx => by simp [hx]) (by simp; omega))
        (fun j hj => ⟨supp i _ a not_in_separation (fun j hj => (hs j hj).1) j hj, (hs j hj).2⟩)
    · obtain ⟨k, hk⟩ := exists_reduce_abs_lt (c i) (a i) hai hlt.le
      exact step (symplectic_transvection_lower i k) _ _ (elem_upper_add_left_mem_gen_elem_mat i k) (elem_upper_add_left_supported not_in_separation k)
        (elem_upper_add_left_action i k a c) (weighted_nat_abs_sum_decreases i (fun x hx => by simp [hx]) (by simp; omega))
        (fun j hj => ⟨(hs j hj).1, coeff_support_x i _ c not_in_separation (fun j hj => (hs j hj).2) j hj⟩)
  push Not at hA
  by_cases hB : ∃ i, c i ≠ 0
  · obtain ⟨i, hci⟩ := hB
    have hai : a i = 0 := by
      by_contra h; exact hci (hA i h)
    have not_in_separation := isderm_implies_vanishing i (Or.inr hci)
    refine step (symplectic_transvection_lower i (-1) * symplectic_transvection_diag i 1) (a + Pi.single i (c i))
      (Pi.single i (-(c i)) + c) (mul_mem (elem_upper_add_left_mem_gen_elem_mat i _) (transvection_diag_in_generating_set i _))
      ((elem_upper_add_left_supported not_in_separation _).mul (elem_lower_add_left_supported not_in_separation _)) ?_
      (weighted_nat_abs_sum_decreases i (fun x hx => by simp [hx]) (by simp [hai]; omega))
      (fun j hj => ⟨supp i _ a not_in_separation (fun j hj => (hs j hj).1) j hj,
        coeff_support_x i _ c not_in_separation (fun j hj => (hs j hj).2) j hj⟩)
    rw [MulMemClass.coe_mul, ← mulVec_mulVec, elem_lower_add_left_action, elem_upper_add_left_action]
    simp [hai]
  push Not at hB
  have hc : c = 0 := funext hB
  subst hc
  by_cases hC : ∃ i j, i ≠ j ∧ a i ≠ 0 ∧ a j ≠ 0
  · have key : ∀ i j (hij : i ≠ j), a i ≠ 0 → a j ≠ 0 →
        (a j).natAbs ≤ (a i).natAbs →
        ∃ h : symplecticGroup (Fin g) ℤ, h ∈ symplectic_subgroup_generated g ∧ fixes_basis_vectors_outside_finset F h ∧
          h.1 *ᵥ Sum.elim a 0 = Sum.elim (Pi.single p 1) 0 := by
      intro i j hij hai haj hle
      obtain ⟨k, hk⟩ := exists_reduce_abs_lt (a i) (a j) haj hle
      have not_in_separation := isderm_implies_vanishing i (Or.inl hai)
      have h_remaining_4 := isderm_implies_vanishing j (Or.inl haj)
      refine step (symplectic_hyperbolic_element i j k hij) (a + Pi.single i (k * a j)) 0
        (elem_swap_add_mem_gen_elem_mat i j k hij) (elem_swap_add_supported not_in_separation h_remaining_4 k hij) ?_
        (weighted_nat_abs_sum_decreases i (fun x hx => by simp [hx]) (by simp; omega))
        (fun l hl => ⟨supp i _ a not_in_separation (fun j hj => (hs j hj).1) l hl, rfl⟩)
      rw [elem_swap_add_action]; simp
    obtain ⟨i, j, hij, hai, haj⟩ := hC
    rcases le_total (a j).natAbs (a i).natAbs with hle | hle
    · exact key i j hij hai haj hle
    · exact key j i hij.symm haj hai hle
  push Not at hC
  obtain ⟨q, hq⟩ : ∃ q, a q ≠ 0 := by
    by_contra h
    push Not at h
    have h2 := hprim 2 (fun x => by cases x <;> simp [h])
    rw [Int.isUnit_iff] at h2
    omega
  have lie_basis_def := isderm_implies_vanishing q (Or.inl hq)
  obtain ⟨u, ha⟩ : ∃ u, a = Pi.single q u := ⟨a q, funext fun x => by
    by_cases hx : x = q
    · subst hx; simp
    · simp [hx, hC q x (Ne.symm hx) hq]⟩
  subst ha
  have hu : IsUnit u := hprim u (fun x => by
    cases x with
    | inl x => by_cases hx : x = q <;> simp [hx]
    | inr x => simp)
  rcases Int.isUnit_iff.1 hu with rfl | rfl
  · by_cases hqp : q = p
    · subst hqp
      exact ⟨1, one_mem _, identity_supported F, by rw [OneMemClass.coe_one, one_mulVec]⟩
    · refine ⟨symplectic_hyperbolic_element q p (-1) hqp * symplectic_hyperbolic_element p q 1 (Ne.symm hqp),
        mul_mem (elem_swap_add_mem_gen_elem_mat _ _ _ _) (elem_swap_add_mem_gen_elem_mat _ _ _ _),
        (elem_swap_add_supported lie_basis_def hp _ _).mul (elem_swap_add_supported hp lie_basis_def _ _), ?_⟩
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, elem_swap_add_action, elem_swap_add_action]
      congr 1 <;> funext x <;> simp [Pi.single_apply, Ne.symm hqp] <;> split_ifs <;> omega
  · by_cases hqp : q = p
    · subst hqp
      refine ⟨symplectic_transvection_lower q 1 * symplectic_transvection_diag q (-2) * symplectic_transvection_lower q 1,
        mul_mem (mul_mem (elem_upper_add_left_mem_gen_elem_mat _ _) (transvection_diag_in_generating_set _ _)) (elem_upper_add_left_mem_gen_elem_mat _ _),
        ((elem_upper_add_left_supported hp _).mul (elem_lower_add_left_supported hp _)).mul (elem_upper_add_left_supported hp _), ?_⟩
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec,
        elem_upper_add_left_action, elem_lower_add_left_action, elem_upper_add_left_action]
      congr 1 <;> funext x <;> simp [Pi.single_apply] <;> split_ifs <;> omega
    · refine ⟨symplectic_hyperbolic_element q p 1 hqp * symplectic_hyperbolic_element p q (-1) (Ne.symm hqp),
        mul_mem (elem_swap_add_mem_gen_elem_mat _ _ _ _) (elem_swap_add_mem_gen_elem_mat _ _ _ _),
        (elem_swap_add_supported lie_basis_def hp _ _).mul (elem_swap_add_supported hp lie_basis_def _ _), ?_⟩
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, elem_swap_add_action, elem_swap_add_action]
      congr 1 <;> funext x <;> simp [Pi.single_apply, Ne.symm hqp] <;> split_ifs <;> omega

private lemma pivot_stabilizer_exists (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (a c : Fin g → ℤ)
    (hs : ∀ j ∉ F, a j = 0 ∧ c j = 0) (hcp : c p = 1) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ symplectic_subgroup_generated g ∧ fixes_basis_vectors_outside_finset F h ∧
      h.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      h.1 *ᵥ Sum.elim a c = Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set e : Fin g → ℤ := Pi.single p 1 with he
  set S : Matrix (Fin g) (Fin g) ℤ := single p p (a ⬝ᵥ c) - (vecMulVec a e + vecMulVec e a)
    with h_s_def_3
  have hS : Sᵀ = S := by
    rw [h_s_def_3, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e a)]
  set d : Fin g → ℤ := c - e with h_diff_def
  have hd : d p = 0 := by simp [h_diff_def, he, hcp]
  have iterated_deriv_eq : vecMulVec e d * vecMulVec e d = 0 := by
    ext x y
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single p (fun z _ hz => by simp [he, hz]) (by simp)]
    simp [hd]
  have hUV : (1 + vecMulVec e d) * (1 - vecMulVec e d) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, iterated_deriv_eq]; abel
  have hSc : a + S *ᵥ c = 0 := by
    funext x
    simp [h_s_def_3, sub_mulVec, add_mulVec, vecMulVec_mulVec, single_mulVec, he, hcp,
      Pi.single_apply, Function.update_apply]
  refine ⟨unit_block_symplectic _ _ hUV * symm_block_symplectic S hS,
    mul_mem (inverse_pair_is_symplectic _ _ _) (upper_block_in_subgroup _ _), ?_, ?_, ?_⟩
  · intro j hj
    have h_nonneg : p ≠ j := fun h => hj (h ▸ hp)
    have hdj : d j = 0 := by simp [h_diff_def, he, (hs j hj).2, Ne.symm h_nonneg]
    have h_sv_single_zero : S *ᵥ Pi.single j 1 = 0 := by
      funext x
      simp [h_s_def_3, he, h_nonneg, Ne.symm h_nonneg, (hs j hj).1, Pi.single_apply, vecMulVec_apply]
    constructor
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upper_block_action, diagonal_block_action]
      congr 1 <;> funext x <;>
        simp [he, hdj, Pi.single_apply, vecMulVec_apply, one_apply]
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upper_block_action, h_sv_single_zero,
        diagonal_block_action]
      congr 1 <;> funext x <;>
        simp [he, Ne.symm h_nonneg, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upper_block_action, diagonal_block_action]
    congr 1 <;> funext x <;>
      simp [he, hd, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upper_block_action, hSc, diagonal_block_action]
    congr 1 <;> funext x <;>
      simp [sub_mulVec, vecMulVec_mulVec, he, h_diff_def, hcp, Pi.single_apply]

private lemma symplectic_action_on_pivot (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) : (γ.1 *ᵥ Sum.elim (Pi.single p 1) 0) x = γ.1 x (Sum.inl p) := by
  rw [sum_elim_inl_single_symplectic_congruence_subgroup, mulVec_single_one]; rfl

private lemma symplectic_mul_single_inr_eval (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) :
    (γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1)) x = γ.1 x (Sum.inr p) := by
  rw [sum_elim_inr_single_symplectic_congruence_subgroup, mulVec_single_one]; rfl

private lemma fix_basis_vectors_mod2 (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F)
    (γ : symplecticGroup (Fin g) ℤ) (hγ : fixes_basis_vectors_outside_finset F γ) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ symplectic_subgroup_generated g ∧ fixes_basis_vectors_outside_finset F h ∧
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
    refine primitive_vector.analytic_family_matvec (fun d hd => isUnit_of_dvd_one ?_) γ
    simpa using hd (Sum.inl p)
  obtain ⟨h₁, hh₁, hF₁, hv₁⟩ := reduce_to_single_pivot F p hp _ _ _ rfl integrality_under_hasse_derivative_property hprim
  rw [Sum.elim_comp_inl_inr] at hv₁
  set δ := h₁ * γ with hδ
  have hδ₁ : δ.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 := by
    rw [hδ, MulMemClass.coe_mul, ← mulVec_mulVec, ← boolean_component_weight, hv₁]
  have h_det_eq_9 : fixes_basis_vectors_outside_finset F δ := hF₁.mul hγ
  set w := δ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) with hw
  have theta_series_eq : ∀ j ∉ F, (w ∘ Sum.inl) j = 0 ∧ (w ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, hw, symplectic_mul_single_inr_eval,
      fixing_inl_implies_inr_row δ j (h_det_eq_9 j hj).1, fixing_inr_implies_inl_row δ j (h_det_eq_9 j hj).2]
    simp [J, one_apply, hpj]
  have hwp : (w ∘ Sum.inr) p = 1 := by
    simp only [Function.comp_apply, hw, symplectic_mul_single_inr_eval, fixing_inl_implies_inr_row δ p hδ₁]
    simp [J]
  obtain ⟨h₂, hh₂, hF₂, he₂, hf₂⟩ := pivot_stabilizer_exists F p hp _ _ theta_series_eq hwp
  rw [Sum.elim_comp_inl_inr] at hf₂
  refine ⟨h₂ * h₁, mul_mem hh₂ hh₁, hF₂.mul hF₁, ?_, ?_⟩
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, hδ₁, he₂]
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, ← hw, hf₂]

private lemma implies_subgroup_membership (F : Finset (Fin g)) :
    ∀ γ : symplecticGroup (Fin g) ℤ, fixes_basis_vectors_outside_finset F γ → γ ∈ symplectic_subgroup_generated g := by
  induction F using Finset.induction_on with
  | empty =>
    intro γ hγ
    have h_gamma_bound_6 : γ = 1 := by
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
    rw [h_gamma_bound_6]; exact one_mem _
  | insert p F hp ih =>
    intro γ hγ
    obtain ⟨h, hh, h_inductive_result_2, h₁, h₂⟩ :=
      fix_basis_vectors_mod2 _ p (Finset.mem_insert_self p F) γ hγ
    have hF : fixes_basis_vectors_outside_finset F (h * γ) := by
      intro j hj
      by_cases h_nonneg : j = p
      · subst h_nonneg; exact ⟨h₁, h₂⟩
      · exact (h_inductive_result_2.mul hγ) j (by simp [h_nonneg, hj])
    have hγ' : γ = h⁻¹ * (h * γ) := by group
    rw [hγ']
    exact mul_mem (inv_mem hh) (ih _ hF)

theorem symplectic_group_generation : symplectic_group_generated_by_three_types := by
  intro g
  rw [eq_top_iff]
  intro γ _
  exact implies_subgroup_membership Finset.univ γ fun j hj => absurd (Finset.mem_univ j) hj

end bounded_height_framework.gaussian_theta_transformations
