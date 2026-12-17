module
public import Proofs.renaming_subgroup

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant

def perm_extend_by_zero_slot (g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) : coordinate_function_space pair_index_type_entropy_decomposition_determinant := fun n =>
  if (Nat.unpair n.2).1 = 0 then (g (pair_index_type_entropy_decomposition_determinant.lift_to_power 0 ω) (n.1, (Nat.unpair n.2).2) : Fin (n.1 + 2))
  else (ω n : Fin (n.1 + 2))

theorem congruence_of_omega_under_eq (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) {n n' : pair_index_type_entropy_decomposition_determinant} (h : n = n') : (ω n : ℕ) = (ω n' : ℕ) := by
  subst h; rfl

theorem unpair_of_zero (m : pair_index_type_entropy_decomposition_determinant) : Nat.unpair (pair_index_type_entropy_decomposition_determinant.pair_shift 0 m).2 = (0, m.2) := Nat.unpair_pair 0 m.2

theorem zero_inverts_unpair_zero_slot {n : pair_index_type_entropy_decomposition_determinant} (h : (Nat.unpair n.2).1 = 0) : pair_index_type_entropy_decomposition_determinant.pair_shift 0 (n.1, (Nat.unpair n.2).2) = n := by
  have h2 : Nat.pair 0 (Nat.unpair n.2).2 = n.2 := by
    rw [← h]; exact Nat.pair_unpair n.2
  show ((n.1, Nat.pair 0 (Nat.unpair n.2).2) : ℕ × ℕ) = n
  rw [h2]
  rfl

theorem of_perm_extend (g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) : pair_index_type_entropy_decomposition_determinant.lift_to_power 0 (perm_extend_by_zero_slot g ω) = g (pair_index_type_entropy_decomposition_determinant.lift_to_power 0 ω) := by
  funext m
  apply Fin.ext
  show ((perm_extend_by_zero_slot g ω (pair_index_type_entropy_decomposition_determinant.pair_shift 0 m)) : ℕ) = _
  have h0 : (Nat.unpair (pair_index_type_entropy_decomposition_determinant.pair_shift 0 m).2).1 = 0 := by rw [unpair_of_zero]
  unfold perm_extend_by_zero_slot
  rw [if_pos h0]
  exact congruence_of_omega_under_eq _ (by rw [unpair_of_zero]; rfl)

theorem perm_extend_identity_off_zero_slot (g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) {n : pair_index_type_entropy_decomposition_determinant} (h : (Nat.unpair n.2).1 ≠ 0) :
    perm_extend_by_zero_slot g ω n = ω n := by
  unfold perm_extend_by_zero_slot
  rw [if_neg h]

theorem renaming_apply_at_zero_unpair (g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) {n : pair_index_type_entropy_decomposition_determinant} (h : (Nat.unpair n.2).1 = 0) :
    (perm_extend_by_zero_slot g ω n : ℕ) = (g (pair_index_type_entropy_decomposition_determinant.lift_to_power 0 ω) (n.1, (Nat.unpair n.2).2) : ℕ) := by
  have this : ((pair_index_type_entropy_decomposition_determinant.lift_to_power 0 (perm_extend_by_zero_slot g ω)) (n.1, (Nat.unpair n.2).2) : ℕ) =
      (g (pair_index_type_entropy_decomposition_determinant.lift_to_power 0 ω) (n.1, (Nat.unpair n.2).2) : ℕ) := by rw [of_perm_extend]
  rw [← this]
  exact congruence_of_omega_under_eq _ (zero_inverts_unpair_zero_slot h).symm

theorem renaming_fixes_when_g_fixes_zero (g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (hg : g (pair_index_type_entropy_decomposition_determinant.lift_to_power 0 ω) = pair_index_type_entropy_decomposition_determinant.lift_to_power 0 ω) :
    perm_extend_by_zero_slot g ω = ω := by
  funext n
  by_cases h : (Nat.unpair n.2).1 = 0
  · apply Fin.ext
    rw [renaming_apply_at_zero_unpair g ω h, hg]
    exact congruence_of_omega_under_eq _ (zero_inverts_unpair_zero_slot h)
  · exact perm_extend_identity_off_zero_slot g ω h

theorem renaming_composition_approximation_and_galois_module_lifting (g g' : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) :
    perm_extend_by_zero_slot g (perm_extend_by_zero_slot g' ω) = perm_extend_by_zero_slot (g * g') ω := by
  funext n
  by_cases h : (Nat.unpair n.2).1 = 0
  · apply Fin.ext
    rw [renaming_apply_at_zero_unpair _ _ h, renaming_apply_at_zero_unpair _ _ h, of_perm_extend]
    rfl
  · rw [perm_extend_identity_off_zero_slot _ _ h, perm_extend_identity_off_zero_slot _ _ h, perm_extend_identity_off_zero_slot _ _ h]

theorem agree_outside_finset {J : Finset pair_index_type_entropy_decomposition_determinant} {a b : coordinate_function_space pair_index_type_entropy_decomposition_determinant} : (sqrt_2 J) a b ↔ ∀ n, n ∉ J → a n = b n := by
  constructor
  · intro h n hn
    have h' : (fun (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (n : {n // n ∉ J}) => ω n) a = (fun ω (n : {n // n ∉ J}) => ω n) b := h
    exact congrFun h' ⟨n, hn⟩
  · intro h
    show (fun (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (n : {n // n ∉ J}) => ω n) a = (fun ω (n : {n // n ∉ J}) => ω n) b
    funext ⟨n, hn⟩
    exact h n hn

theorem agree_on_finset {J : Finset pair_index_type_entropy_decomposition_determinant} {a b : coordinate_function_space pair_index_type_entropy_decomposition_determinant} : (rescaled_eta J) a b ↔ ∀ n ∈ J, a n = b n := by
  constructor
  · intro h n hn
    have h' : (fun (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (n : J) => ω n) a = (fun ω (n : J) => ω n) b := h
    exact congrFun h' ⟨n, hn⟩
  · intro h
    show (fun (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (n : J) => ω n) a = (fun ω (n : J) => ω n) b
    funext ⟨n, hn⟩
    exact h n hn

theorem renaming_inverse_left (g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) : perm_extend_by_zero_slot g⁻¹ (perm_extend_by_zero_slot g ω) = ω := by
  rw [renaming_composition_approximation_and_galois_module_lifting]
  apply renaming_fixes_when_g_fixes_zero
  rw [inv_mul_cancel]
  rfl

theorem renaming_inverse_right (g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) : perm_extend_by_zero_slot g (perm_extend_by_zero_slot g⁻¹ ω) = ω := by
  rw [renaming_composition_approximation_and_galois_module_lifting]
  apply renaming_fixes_when_g_fixes_zero
  rw [mul_inv_cancel]
  rfl

def renaming_equiv (g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)) : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant) :=
  ⟨perm_extend_by_zero_slot g, perm_extend_by_zero_slot g⁻¹, renaming_inverse_left g, renaming_inverse_right g⟩

theorem renaming_equiv_one : renaming_equiv 1 = 1 := by
  ext ω n
  exact congrArg (fun x : coordinate_function_space pair_index_type_entropy_decomposition_determinant => (x n : ℕ)) (renaming_fixes_when_g_fixes_zero 1 ω rfl)

theorem renaming_equiv_mul (g g' : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)) : renaming_equiv (g * g') = renaming_equiv g * renaming_equiv g' := by
  ext ω n
  show (perm_extend_by_zero_slot (g * g') ω n : ℕ) = (perm_extend_by_zero_slot g (perm_extend_by_zero_slot g' ω) n : ℕ)
  by_cases h : (Nat.unpair n.2).1 = 0
  · rw [renaming_apply_at_zero_unpair _ _ h, renaming_apply_at_zero_unpair _ _ h, of_perm_extend]
    rfl
  · rw [perm_extend_identity_off_zero_slot _ _ h, perm_extend_identity_off_zero_slot _ _ h, perm_extend_identity_off_zero_slot _ _ h]

theorem renaming_equiv_preserves_renaming {g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} {I : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g I) :
    Renaming (renaming_equiv g) (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift 0)) := by
  refine ⟨fun ω => agree_outside_finset.2 fun n hn => ?_, fun ω ω' hω => agree_on_finset.2 fun n hn => ?_⟩
  · show perm_extend_by_zero_slot g ω n = ω n
    by_cases h : (Nat.unpair n.2).1 = 0
    · have hm : (n.1, (Nat.unpair n.2).2) ∉ I := fun hm =>
        hn (Finset.mem_image.2 ⟨_, hm, zero_inverts_unpair_zero_slot h⟩)
      apply Fin.ext
      rw [renaming_apply_at_zero_unpair g ω h, agree_outside_finset.1 (hg.1 (pair_index_type_entropy_decomposition_determinant.lift_to_power 0 ω)) _ hm]
      exact congruence_of_omega_under_eq _ (zero_inverts_unpair_zero_slot h)
    · exact perm_extend_identity_off_zero_slot g ω h
  · show perm_extend_by_zero_slot g ω n = perm_extend_by_zero_slot g ω' n
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    have h0 : (Nat.unpair (pair_index_type_entropy_decomposition_determinant.pair_shift 0 m).2).1 = 0 := by rw [unpair_of_zero]
    have hres : (rescaled_eta I) (pair_index_type_entropy_decomposition_determinant.lift_to_power 0 ω) (pair_index_type_entropy_decomposition_determinant.lift_to_power 0 ω') :=
      agree_on_finset.2 fun m' hm' => agree_on_finset.1 hω _ (Finset.mem_image_of_mem _ hm')
    have hgm := agree_on_finset.1 (hg.2 _ _ hres)
    apply Fin.ext
    rw [renaming_apply_at_zero_unpair g ω h0, renaming_apply_at_zero_unpair g ω' h0]
    have hmm : ((pair_index_type_entropy_decomposition_determinant.pair_shift 0 m).1, (Nat.unpair (pair_index_type_entropy_decomposition_determinant.pair_shift 0 m).2).2) = m := by rw [unpair_of_zero]; rfl
    rw [congruence_of_omega_under_eq _ hmm, congruence_of_omega_under_eq _ hmm, hgm m hm]

theorem renaming_equiv_subtype_property (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : is_renaming_perm (renaming_equiv g.1) := by
  obtain ⟨I, hI⟩ := g.2
  exact ⟨_, renaming_equiv_preserves_renaming hI⟩

def pair_shift : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant →* exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant where
  toFun g := ⟨renaming_equiv g.1, renaming_equiv_subtype_property g⟩
  map_one' := Subtype.ext renaming_equiv_one
  map_mul' g g' := Subtype.ext (renaming_equiv_mul g.1 g'.1)

theorem renaming_monoid_hom_apply_shifted (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (m : pair_index_type_entropy_decomposition_determinant) :
    ((pair_shift g).1 ω (pair_index_type_entropy_decomposition_determinant.pair_shift 0 m) : ℕ) = (g.1 (pair_index_type_entropy_decomposition_determinant.lift_to_power 0 ω) m : ℕ) := by
  have := congrArg (fun x : coordinate_function_space pair_index_type_entropy_decomposition_determinant => (x m : ℕ)) (of_perm_extend g.1 ω)
  exact this

theorem renaming_monoid_hom_fixes_unshifted (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) {n : pair_index_type_entropy_decomposition_determinant} (hn : ∀ m, pair_index_type_entropy_decomposition_determinant.pair_shift 0 m ≠ n) :
    (pair_shift g).1 ω n = ω n := by
  have h : (Nat.unpair n.2).1 ≠ 0 := fun h => hn _ (zero_inverts_unpair_zero_slot h)
  exact perm_extend_identity_off_zero_slot g.1 ω h

theorem conjugation_by_shift_equals_renaming {I : Finset pair_index_type_entropy_decomposition_determinant} {g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant} (hg : Renaming g.1 I) (σ : Equiv.Perm pair_index_type_entropy_decomposition_determinant) (s : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)
    (hs : ∀ (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (n : pair_index_type_entropy_decomposition_determinant), (s.1 ω (σ n) : ℕ) = ω n) (hσ : ∀ n ∈ I, σ n = pair_index_type_entropy_decomposition_determinant.pair_shift 0 n) :
    s * g * s⁻¹ = pair_shift g := by
  have hsi : ∀ (ω : coordinate_function_space pair_index_type_entropy_decomposition_determinant) (n : pair_index_type_entropy_decomposition_determinant), ((s.1⁻¹ ω) n : ℕ) = (ω (σ n) : ℕ) := by
    intro ω n
    have := hs (s.1⁻¹ ω) n
    rw [show s.1 (s.1⁻¹ ω) = ω from Equiv.apply_symm_apply s.1 ω] at this
    exact this.symm
  apply Subtype.ext
  ext ω n
  show (s.1 (g.1 (s.1⁻¹ ω)) n : ℕ) = (perm_extend_by_zero_slot g.1 ω n : ℕ)
  have hL : (s.1 (g.1 (s.1⁻¹ ω)) n : ℕ) = (g.1 (s.1⁻¹ ω) (σ.symm n) : ℕ) := by
    have := hs (g.1 (s.1⁻¹ ω)) (σ.symm n)
    rw [Equiv.apply_symm_apply] at this
    exact this
  rw [hL]
  by_cases hI : σ.symm n ∈ I
  ·
    have hn : pair_index_type_entropy_decomposition_determinant.pair_shift 0 (σ.symm n) = n := by rw [← hσ _ hI, Equiv.apply_symm_apply]
    have h0 : (Nat.unpair n.2).1 = 0 := by rw [← hn, unpair_of_zero]
    have h_move_eq_2 : (rescaled_eta I) (s.1⁻¹ ω) (pair_index_type_entropy_decomposition_determinant.lift_to_power 0 ω) := agree_on_finset.2 fun m hm => by
      apply Fin.ext
      rw [hsi, hσ m hm]
      rfl
    have hg' := agree_on_finset.1 (hg.2 _ _ h_move_eq_2) _ hI
    rw [hg', renaming_apply_at_zero_unpair g.1 ω h0]
    exact congruence_of_omega_under_eq _ (pair_index_type_entropy_decomposition_determinant.shift_pair_injective (hn.trans (zero_inverts_unpair_zero_slot h0).symm)).2
  ·
    rw [agree_outside_finset.1 (hg.1 (s.1⁻¹ ω)) _ hI, hsi, Equiv.apply_symm_apply]
    by_cases h0 : (Nat.unpair n.2).1 = 0
    · have hm : (n.1, (Nat.unpair n.2).2) ∉ I := by
        intro hm
        apply hI
        have : σ.symm n = (n.1, (Nat.unpair n.2).2) :=
          (Equiv.symm_apply_eq σ).2 (by rw [hσ _ hm, zero_inverts_unpair_zero_slot h0])
        rw [this]; exact hm
      rw [renaming_apply_at_zero_unpair g.1 ω h0, agree_outside_finset.1 (hg.1 (pair_index_type_entropy_decomposition_determinant.lift_to_power 0 ω)) _ hm]
      exact congruence_of_omega_under_eq _ (zero_inverts_unpair_zero_slot h0).symm
    · rw [perm_extend_identity_off_zero_slot g.1 ω h0]

def support_function_maximizer_membership (I : Finset pair_index_type_entropy_decomposition_determinant) : Prop := ∀ n ∈ I, ∀ m, pair_index_type_entropy_decomposition_determinant.pair_shift 0 m ≠ n

end spectral_character_approximation.matroid_extension
