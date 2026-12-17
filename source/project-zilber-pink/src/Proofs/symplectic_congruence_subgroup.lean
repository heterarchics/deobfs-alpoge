module
public import Proofs.symplectic_generating_forms

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.symplectic_congruence_subgroup

open Matrix

variable {g : ℕ}

lemma congruent_two_iff_entrywise {ι : Type} [DecidableEq ι] {M : Matrix ι ι ℤ} :
    congruent_identity_mod_n 2 M ↔ ∀ i j, (2 : ℤ) ∣ (M - 1) i j := by
  simp only [congruent_identity_mod_n, Nat.cast_ofNat]

lemma congruent_two_mul {ι : Type} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι ℤ}
    (hM : congruent_identity_mod_n 2 M) (hN : congruent_identity_mod_n 2 N) : congruent_identity_mod_n 2 (M * N) := by
  rw [congruent_two_iff_entrywise] at *
  intro i j
  have e : M * N - 1 = (M - 1) * N + (N - 1) := by rw [sub_mul, one_mul]; abel
  rw [e, Matrix.add_apply, mul_apply]
  exact dvd_add (Finset.dvd_sum fun k _ => (hM i k).mul_right _) (hN i j)

lemma congruent_two_inverse {ι : Type} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℤ} (hNM : N * M = 1) (hM : congruent_identity_mod_n 2 M) : congruent_identity_mod_n 2 N := by
  rw [congruent_two_iff_entrywise] at *
  intro i j
  have e : N - 1 = -(N * (M - 1)) := by rw [mul_sub, hNM, mul_one]; abel
  rw [e, neg_apply, dvd_neg, mul_apply]
  exact Finset.dvd_sum fun k _ => (hM k j).mul_left _

lemma congruent_two_matvec_congruent_id {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hM : congruent_identity_mod_n 2 M) (v : ι → ℤ) (x : ι) : (2 : ℤ) ∣ (M *ᵥ v) x - v x := by
  have e : (M *ᵥ v) x - v x = ((M - 1) *ᵥ v) x := by simp [sub_mulVec]
  rw [e, mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ => ((congruent_two_iff_entrywise.1 hM) x k).mul_right _

lemma generating_symplectic_forms.implies_congruent_two {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : generating_symplectic_forms γ) : congruent_identity_mod_n 2 γ := by
  rw [congruent_two_iff_entrywise]
  rcases h with ⟨B, -, rfl⟩ | ⟨B, -, rfl⟩ | ⟨U, hU, threshold_bound_indexing_construction, rfl⟩
  · rintro (i | i) (j | j) <;> simp [one_apply, -nsmul_eq_mul]
  · rintro (i | i) (j | j) <;> simp [one_apply, -nsmul_eq_mul]
  · have hV := congruent_two_iff_entrywise.1 (congruent_two_inverse (nonsing_inv_mul U hU) threshold_bound_indexing_construction)
    have h_entrywise_congruence := congruent_two_iff_entrywise.1 threshold_bound_indexing_construction
    rintro (i | i) (j | j)
    · simpa [one_apply] using h_entrywise_congruence i j
    · simp
    · simp
    · have := hV j i
      simp only [Matrix.sub_apply, one_apply] at this
      simp only [Matrix.sub_apply, fromBlocks_apply₂₂, transpose_apply, one_apply, Sum.inr.injEq]
      by_cases hij : i = j
      · subst hij; simpa using this
      · simpa [hij, Ne.symm hij] using this

def principal_congruence_subgroup_symplectic_congruence_subgroup (g : ℕ) : Subgroup (symplecticGroup (Fin g) ℤ) :=
  Subgroup.closure {γ | generating_symplectic_forms γ.1}

lemma principal_congruence_subgroup_mod_two {γ : symplecticGroup (Fin g) ℤ}
    (h : γ ∈ principal_congruence_subgroup_symplectic_congruence_subgroup g) : congruent_identity_mod_n 2 γ.1 := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact generating_symplectic_forms.implies_congruent_two hx
  | one => intro i j; simp
  | mul x y _ _ hx hy => rw [MulMemClass.coe_mul]; exact congruent_two_mul hx hy
  | inv x _ hx =>
    refine congruent_two_inverse ?_ hx
    rw [← MulMemClass.coe_mul, inv_mul_cancel, OneMemClass.coe_one]

lemma generating_symplectic_forms.action_preserves_membership {γ : symplecticGroup (Fin g) ℤ} (h : generating_symplectic_forms γ.1) :
    generating_symplectic_forms (γ⁻¹).1 := by
  have key : ∀ N, γ.1 * N = 1 → (γ⁻¹).1 = N := fun N hN => by
    calc (γ⁻¹).1 = (γ⁻¹).1 * (γ.1 * N) := by rw [hN, mul_one]
      _ = N := by
        rw [← mul_assoc, ← MulMemClass.coe_mul, inv_mul_cancel, OneMemClass.coe_one, one_mul]
  rcases h with ⟨B, hB, hγ⟩ | ⟨B, hB, hγ⟩ | ⟨U, hU, threshold_bound_indexing_construction, hγ⟩
  · refine Or.inl ⟨-B, hB.neg, key _ ?_⟩
    rw [hγ, fromBlocks_multiply]; simp
  · refine Or.inr (Or.inl ⟨-B, hB.neg, key _ ?_⟩)
    rw [hγ, fromBlocks_multiply]; simp
  · refine Or.inr (Or.inr ⟨U⁻¹, isUnit_nonsing_inv_det U hU,
      congruent_two_inverse (nonsing_inv_mul U hU) threshold_bound_indexing_construction, key _ ?_⟩)
    rw [hγ, nonsing_inv_nonsing_inv U hU, fromBlocks_multiply]
    simp [mul_nonsing_inv U hU, ← transpose_mul]

lemma element_in_submonoid_closure {γ : symplecticGroup (Fin g) ℤ} (h : γ ∈ principal_congruence_subgroup_symplectic_congruence_subgroup g) :
    γ.1 ∈ Submonoid.closure {δ | generating_symplectic_forms δ} := by
  rw [principal_congruence_subgroup_symplectic_congruence_subgroup, ← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at h
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact Submonoid.subset_closure hx
    · have := generating_symplectic_forms.action_preserves_membership (γ := x⁻¹) (Set.mem_inv.1 hx)
      rw [inv_inv] at this
      exact Submonoid.subset_closure this
  | one => exact one_mem _
  | mul x y _ _ hx hy => rw [MulMemClass.coe_mul]; exact mul_mem hx hy

def symm_block_symplectic (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 S 0 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp [hS], by simp⟩⟩

def symm_block_symplectic_lower (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 0 S 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp [hS], by simp, by simp⟩⟩

def unit_block_symplectic (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks U 0 0 Vᵀ, SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
    rw [← transpose_mul, mul_eq_one_comm.1 h]; simp⟩⟩

lemma upper_block_in_subgroup (S S' : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (hS' : S'ᵀ = S') (h : S = 2 • S') : symm_block_symplectic S hS ∈ principal_congruence_subgroup_symplectic_congruence_subgroup g :=
  Subgroup.subset_closure (Or.inl ⟨S', hS', by subst h; rfl⟩)

lemma lower_block_in_subgroup (S S' : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (hS' : S'ᵀ = S') (h : S = 2 • S') : symm_block_symplectic_lower S hS ∈ principal_congruence_subgroup_symplectic_congruence_subgroup g :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨S', hS', by subst h; rfl⟩))

lemma inverse_pair_is_symplectic (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1)
    (hU : congruent_identity_mod_n 2 U) : unit_block_symplectic U V h ∈ principal_congruence_subgroup_symplectic_congruence_subgroup g :=
  Subgroup.subset_closure (Or.inr (Or.inr ⟨U, isUnit_det_of_right_inverse h, hU, by
    simp [unit_block_symplectic, inv_eq_right_inv h]⟩))

lemma upper_block_action (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (symm_block_symplectic S hS).1 *ᵥ Sum.elim a c = Sum.elim (a + S *ᵥ c) c := by
  simp [symm_block_symplectic, fromBlocks_mulVec]

lemma lower_block_action (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (symm_block_symplectic_lower S hS).1 *ᵥ Sum.elim a c = Sum.elim a (S *ᵥ a + c) := by
  simp [symm_block_symplectic_lower, fromBlocks_mulVec]

lemma diagonal_block_action (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1)
    (a c : Fin g → ℤ) :
    (unit_block_symplectic U V h).1 *ᵥ Sum.elim a c = Sum.elim (U *ᵥ a) (Vᵀ *ᵥ c) := by
  simp [unit_block_symplectic, fromBlocks_mulVec]

def fixes_basis_vectors_outside_finset (F : Finset (Fin g)) (γ : symplecticGroup (Fin g) ℤ) : Prop :=
  ∀ j ∉ F, γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0 ∧
    γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)

lemma fixes_basis_vectors_outside_finset.mul {F : Finset (Fin g)} {γ δ : symplecticGroup (Fin g) ℤ}
    (hγ : fixes_basis_vectors_outside_finset F γ) (hδ : fixes_basis_vectors_outside_finset F δ) : fixes_basis_vectors_outside_finset F (γ * δ) := by
  intro j hj
  simp only [MulMemClass.coe_mul, ← mulVec_mulVec, (hδ j hj).1, (hδ j hj).2, (hγ j hj).1,
    (hγ j hj).2, and_self]

lemma identity_supported (F : Finset (Fin g)) : fixes_basis_vectors_outside_finset F 1 := by
  intro j _
  simp only [OneMemClass.coe_one, one_mulVec, and_self]

lemma sum_elim_inl_single_symplectic_congruence_subgroup (j : Fin g) :
    (Sum.elim (Pi.single j 1) 0 : Fin g ⊕ Fin g → ℤ) = Pi.single (Sum.inl j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

lemma sum_elim_inr_single_symplectic_congruence_subgroup (j : Fin g) :
    (Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) : Fin g ⊕ Fin g → ℤ) =
      Pi.single (Sum.inr j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

lemma fixing_inl_implies_inr_row (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inr j) y = J (Fin g) ℤ y (Sum.inl j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inl j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← sum_elim_inl_single_symplectic_congruence_subgroup, h] at h2
  rw [sum_elim_inl_single_symplectic_congruence_subgroup, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

lemma fixing_inr_implies_inl_row (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inl j) y = -J (Fin g) ℤ y (Sum.inr j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inr j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← sum_elim_inr_single_symplectic_congruence_subgroup, h] at h2
  rw [sum_elim_inr_single_symplectic_congruence_subgroup, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

lemma fixes_basis_vectors_outside_finset.symplectic_fixes_outside_support {F : Finset (Fin g)} {γ : symplecticGroup (Fin g) ℤ}
    (hγ : fixes_basis_vectors_outside_finset F γ) (v : Fin g ⊕ Fin g → ℤ) {j : Fin g} (hj : j ∉ F) :
    (γ.1 *ᵥ v) (Sum.inl j) = v (Sum.inl j) ∧ (γ.1 *ᵥ v) (Sum.inr j) = v (Sum.inr j) := by
  constructor
  · simp [mulVec, dotProduct, fixing_inr_implies_inl_row γ j (hγ j hj).2, J, Fintype.sum_sum_type,
      one_apply]
  · simp [mulVec, dotProduct, fixing_inl_implies_inr_row γ j (hγ j hj).1, J, Fintype.sum_sum_type,
      one_apply]

def primitive_vector (v : Fin g ⊕ Fin g → ℤ) : Prop :=
  ∀ d : ℤ, (∀ x, d ∣ v x) → IsUnit d

lemma primitive_vector.analytic_family_matvec {v : Fin g ⊕ Fin g → ℤ} (boolean_component_weight : primitive_vector v)
    (γ : symplecticGroup (Fin g) ℤ) : primitive_vector (γ.1 *ᵥ v) := by
  intro d hd
  apply boolean_component_weight d
  have hv' : v = (γ⁻¹).1 *ᵥ (γ.1 *ᵥ v) := by
    rw [mulVec_mulVec, ← MulMemClass.coe_mul, inv_mul_cancel]; simp
  intro x
  rw [hv']
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun y _ => Dvd.dvd.mul_left (hd y) _

lemma symplectic_action_on_pivot (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) : (γ.1 *ᵥ Sum.elim (Pi.single p 1) 0) x = γ.1 x (Sum.inl p) := by
  rw [sum_elim_inl_single_symplectic_congruence_subgroup, mulVec_single_one]; rfl

lemma symplectic_mul_single_inr_eval (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) :
    (γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1)) x = γ.1 x (Sum.inr p) := by
  rw [sum_elim_inr_single_symplectic_congruence_subgroup, mulVec_single_one]; rfl

def symplectic_transvection_diag (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  symm_block_symplectic (single i i (2 * k)) (by simp)

def symplectic_transvection_lower (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  symm_block_symplectic_lower (single i i (2 * k)) (by simp)

def symplectic_transvection_offdiag (i j : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  symm_block_symplectic (single i j (2 * k) + single j i (2 * k)) (by simp [add_comm])

def symplectic_transvection_offdiag_alt (i j : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  symm_block_symplectic_lower (single i j (2 * k) + single j i (2 * k)) (by simp [add_comm])

def symplectic_hyperbolic_element (i j : Fin g) (k : ℤ) (hij : i ≠ j) : symplecticGroup (Fin g) ℤ :=
  unit_block_symplectic (1 + single i j (2 * k)) (1 - single i j (2 * k)) (by
    have h0 : single i j (2 * k) * single i j (2 * k) = 0 := by simp [Ne.symm hij]
    rw [add_mul, one_mul, mul_sub, mul_one, h0]; abel)

def symplectic_negation_at_p (p : Fin g) : symplecticGroup (Fin g) ℤ :=
  unit_block_symplectic (1 - single p p 2) (1 - single p p 2) (by
    ext x y
    by_cases hx : x = p <;> by_cases hy : y = p <;>
      simp [sub_mul, mul_sub, single_mul_single_same, hx, hy, one_apply, single_apply] <;> omega)

lemma transvection_diag_in_generating_set (i : Fin g) (k : ℤ) : symplectic_transvection_diag i k ∈ principal_congruence_subgroup_symplectic_congruence_subgroup g :=
  upper_block_in_subgroup _ (single i i k) _ (by simp) (by simp [smul_single])

lemma elem_upper_add_left_mem_gen_elem_mat (i : Fin g) (k : ℤ) : symplectic_transvection_lower i k ∈ principal_congruence_subgroup_symplectic_congruence_subgroup g :=
  lower_block_in_subgroup _ (single i i k) _ (by simp) (by simp [smul_single])

lemma transvection_offdiag_in_generating_set (i j : Fin g) (k : ℤ) : symplectic_transvection_offdiag i j k ∈ principal_congruence_subgroup_symplectic_congruence_subgroup g :=
  upper_block_in_subgroup _ (single i j k + single j i k) _ (by simp [add_comm])
    (by simp [smul_add, smul_single])

lemma elem_in_generators_symplectic_congruence_subgroup_2 (i j : Fin g) (k : ℤ) : symplectic_transvection_offdiag_alt i j k ∈ principal_congruence_subgroup_symplectic_congruence_subgroup g :=
  lower_block_in_subgroup _ (single i j k + single j i k) _ (by simp [add_comm])
    (by simp [smul_add, smul_single])

lemma elem_swap_add_mem_gen_elem_mat (i j : Fin g) (k : ℤ) (hij : i ≠ j) :
    symplectic_hyperbolic_element i j k hij ∈ principal_congruence_subgroup_symplectic_congruence_subgroup g := by
  refine inverse_pair_is_symplectic _ _ _ (congruent_two_iff_entrywise.2 fun x y => ?_)
  simp only [add_sub_cancel_left, single_apply]
  split_ifs <;> simp

lemma elem_in_generators_symplectic_congruence_subgroup_4 (p : Fin g) : symplectic_negation_at_p p ∈ principal_congruence_subgroup_symplectic_congruence_subgroup g := by
  refine inverse_pair_is_symplectic _ _ _ (congruent_two_iff_entrywise.2 fun x y => ?_)
  simp only [sub_sub_cancel_left, neg_apply, single_apply]
  split_ifs <;> simp

lemma elem_lower_add_left_action (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (symplectic_transvection_diag i k).1 *ᵥ Sum.elim a c = Sum.elim (a + Pi.single i (2 * k * c i)) c := by
  rw [symplectic_transvection_diag, upper_block_action]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

lemma elem_upper_add_left_action (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (symplectic_transvection_lower i k).1 *ᵥ Sum.elim a c = Sum.elim a (Pi.single i (2 * k * a i) + c) := by
  rw [symplectic_transvection_lower, lower_block_action]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

lemma action_on_split_symplectic_congruence_subgroup_4 (i j : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (symplectic_transvection_offdiag i j k).1 *ᵥ Sum.elim a c =
      Sum.elim (a + Pi.single i (2 * k * c j) + Pi.single j (2 * k * c i)) c := by
  rw [symplectic_transvection_offdiag, upper_block_action]
  congr 1
  funext x
  simp [add_mulVec, single_mulVec, Pi.single_apply, Function.update_apply, add_assoc]

lemma action_on_split_symplectic_congruence_subgroup_5 (i j : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (symplectic_transvection_offdiag_alt i j k).1 *ᵥ Sum.elim a c =
      Sum.elim a (c + Pi.single i (2 * k * a j) + Pi.single j (2 * k * a i)) := by
  rw [symplectic_transvection_offdiag_alt, lower_block_action]
  congr 1
  funext x
  simp [add_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]
  ring

lemma elem_swap_add_action (i j : Fin g) (k : ℤ) (hij : i ≠ j) (a c : Fin g → ℤ) :
    (symplectic_hyperbolic_element i j k hij).1 *ᵥ Sum.elim a c =
      Sum.elim (a + Pi.single i (2 * k * a j)) (c - Pi.single j (2 * k * c i)) := by
  rw [symplectic_hyperbolic_element, diagonal_block_action]
  congr 1 <;> funext x <;>
    simp [add_mulVec, sub_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]

lemma action_on_split_symplectic_congruence_subgroup_7 (p : Fin g) (a c : Fin g → ℤ) :
    (symplectic_negation_at_p p).1 *ᵥ Sum.elim a c =
      Sum.elim (a - Pi.single p (2 * a p)) (c - Pi.single p (2 * c p)) := by
  rw [symplectic_negation_at_p, diagonal_block_action]
  congr 1 <;> funext x <;>
    simp [sub_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]

lemma elem_lower_add_left_supported {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    fixes_basis_vectors_outside_finset F (symplectic_transvection_diag i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [elem_lower_add_left_action] <;> congr 1 <;> funext x <;> simp [Pi.single_apply, hij]

lemma elem_upper_add_left_supported {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    fixes_basis_vectors_outside_finset F (symplectic_transvection_lower i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [elem_upper_add_left_action] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hij]

lemma in_relation_set_symplectic_congruence_subgroup_4 {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) : fixes_basis_vectors_outside_finset F (symplectic_transvection_offdiag i j k) := by
  intro l hl
  have zero_set_degree_bound_degree_bounds_and_linear_dependence : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [action_on_split_symplectic_congruence_subgroup_4] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, zero_set_degree_bound_degree_bounds_and_linear_dependence, hjl]

lemma in_relation_set_symplectic_congruence_subgroup_5 {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) : fixes_basis_vectors_outside_finset F (symplectic_transvection_offdiag_alt i j k) := by
  intro l hl
  have zero_set_degree_bound_degree_bounds_and_linear_dependence : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [action_on_split_symplectic_congruence_subgroup_5] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, zero_set_degree_bound_degree_bounds_and_linear_dependence, hjl]

lemma elem_swap_add_supported {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) (hij : i ≠ j) : fixes_basis_vectors_outside_finset F (symplectic_hyperbolic_element i j k hij) := by
  intro l hl
  have zero_set_degree_bound_degree_bounds_and_linear_dependence : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [elem_swap_add_action] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, zero_set_degree_bound_degree_bounds_and_linear_dependence, hjl]

lemma in_relation_set_symplectic_congruence_subgroup_7 {F : Finset (Fin g)} {p : Fin g} (hp : p ∈ F) :
    fixes_basis_vectors_outside_finset F (symplectic_negation_at_p p) := by
  intro l hl
  have intertwining_structured_decomposition_partition_3 : p ≠ l := fun h => hl (h ▸ hp)
  constructor <;> rw [action_on_split_symplectic_congruence_subgroup_7] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, intertwining_structured_decomposition_partition_3]

end bounded_height_framework.gaussian_theta_transformations.symplectic_congruence_subgroup
