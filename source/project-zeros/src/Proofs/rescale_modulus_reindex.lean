module

public import Proofs.box_surjectivity_constructions
public import Proofs.sieve_predicate_ops
public import Proofs.zmod_sieve_equidistribution
public import Proofs.box_packing_bound
public import Proofs.multicomplex_approximation
public import Proofs.product_barycenter_decomposition
public import Proofs.weighted_integral_cone
public import Proofs.finite_sum_convex_fubini
public import Proofs.finset_sum_pairing_identities
public import Proofs.convex_finsum_properties

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.box_zmod_reindexing

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.canonical_submodule_pair.box_surjectivity_constructions

abbrev auxiliary_type_unit_fin2_or_empty : Type := (Unit × Fin 2) ⊕ Empty

def e₂ : root_continuity_and_factorization Unit Empty auxiliary_type_unit_fin2_or_empty := Equiv.refl _

section Blocks

variable {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_pl_type]
  [DecidableEq h_pl_type] (e : root_continuity_and_factorization Pl h_pl_type σ)

def inj (π : Pl) (α : auxiliary_type_unit_fin2_or_empty) : σ :=
  e (Sum.elim (fun p : Unit × Fin 2 => (Sum.inl (π, p.2) : (Pl × Fin 2) ⊕ h_pl_type)) (fun x : Empty => x.elim) α)

abbrev reindexed_Q (Q : σ → ℕ) (π : Pl) : auxiliary_type_unit_fin2_or_empty → ℕ := fun α => Q (inj e π α)

theorem inj_equiv (Q : σ → ℕ) (a : ℕ) (π : Pl) (α : auxiliary_type_unit_fin2_or_empty) :
    e.rescale_modulus a Q (inj e π α) = e₂.rescale_modulus a (reindexed_Q e Q π) α := by
  rcases α with ⟨u, i⟩ | x
  · simp [root_continuity_and_factorization.rescale_modulus, inj, e₂, reindexed_Q]
  · exact x.elim

instance nezero_reindexed (Q : σ → ℕ) (a : ℕ) [∀ α, NeZero (e.rescale_modulus a Q α)] (π : Pl) (α : auxiliary_type_unit_fin2_or_empty) :
    NeZero (e₂.rescale_modulus a (reindexed_Q e Q π) α) :=
  ⟨by rw [← inj_equiv]; exact NeZero.ne _⟩

def partition_block (Q : σ → ℕ) : Pl ⊕ h_pl_type → Type :=
  Sum.elim (fun π => Box (reindexed_Q e Q π)) (fun i => ZMod (Q (e (Sum.inr i))))

def box_or_zmod_family_shifted (a : ℕ) (Q : σ → ℕ) : Pl ⊕ h_pl_type → Type :=
  Sum.elim (fun π => Box (e₂.rescale_modulus a (reindexed_Q e Q π))) (fun i => ZMod (e.rescale_modulus a Q (e (Sum.inr i))))

instance fintype_box_or_zmod (Q : σ → ℕ) [∀ α, NeZero (Q α)] : ∀ β, Fintype (partition_block e Q β)
  | .inl _ => inferInstanceAs (Fintype (Box _))
  | .inr _ => inferInstanceAs (Fintype (ZMod _))

instance fintype_box_or_zmod_shifted (a : ℕ) (Q : σ → ℕ) [∀ α, NeZero (e.rescale_modulus a Q α)] : ∀ β, Fintype (box_or_zmod_family_shifted e a Q β)
  | .inl _ => inferInstanceAs (Fintype (Box _))
  | .inr _ => inferInstanceAs (Fintype (ZMod _))

def box_to_family (Q : σ → ℕ) (X : Box Q) : ∀ β, partition_block e Q β
  | .inl π => fun α => X (inj e π α)
  | .inr i => X (e (Sum.inr i))

def family_to_box (Q : σ → ℕ) (Z : ∀ β, partition_block e Q β) : Box Q := fun α =>
  match e.symm α with
  | .inl (π, i) => (((Z (.inl π) : Box (reindexed_Q e Q π)) (.inl ((), i))).val : ZMod (Q α))
  | .inr i => ((Z (.inr i) : ZMod (Q (e (Sum.inr i)))).val : ZMod (Q α))

def box_equiv_family (Q : σ → ℕ) [∀ α, NeZero (Q α)] : Box Q ≃ ∀ β, partition_block e Q β where
  toFun := box_to_family e Q
  invFun := family_to_box e Q
  left_inv := by
    intro X
    funext α
    obtain ⟨p, rfl⟩ := e.surjective α
    rcases p with ⟨π, i⟩ | i
    · simp only [family_to_box, box_to_family, inj, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val _
    · simp only [family_to_box, box_to_family, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val _
  right_inv := by
    intro Z
    funext β
    rcases β with π | i
    · funext α
      rcases α with ⟨⟨⟩, i⟩ | x
      · simp only [family_to_box, box_to_family, inj, Sum.elim_inl, Equiv.symm_apply_apply]
        exact ZMod.natCast_zmod_val (Z (Sum.inl π) (Sum.inl ((), i)) : ZMod (Q (e (Sum.inl (π, i)))))
      · exact x.elim
    · simp only [family_to_box, box_to_family, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val (Z (Sum.inr i) : ZMod (Q (e (Sum.inr i))))

theorem zmod_val_cast_eq {n m : ℕ} (h : n = m) (x : ZMod n) : ((x.val : ZMod m)).val = x.val := by
  subst h
  rw [ZMod.val_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : NeZero n := ⟨hn.ne'⟩
    exact Nat.mod_eq_of_lt (ZMod.val_lt x)

def box_to_family_forward (a : ℕ) (Q : σ → ℕ) (X' : Box (e.rescale_modulus a Q)) : ∀ β, box_or_zmod_family_shifted e a Q β
  | .inl π => fun α => ((X' (inj e π α)).val : ZMod (e₂.rescale_modulus a (reindexed_Q e Q π) α))
  | .inr i => X' (e (Sum.inr i))

def box_to_family_inverse (a : ℕ) (Q : σ → ℕ) (Z : ∀ β, box_or_zmod_family_shifted e a Q β) : Box (e.rescale_modulus a Q) := fun α =>
  match e.symm α with
  | .inl (π, i) => (((Z (.inl π) : Box (e₂.rescale_modulus a (reindexed_Q e Q π))) (.inl ((), i))).val : ZMod (e.rescale_modulus a Q α))
  | .inr i => ((Z (.inr i) : ZMod (e.rescale_modulus a Q (e (Sum.inr i)))).val : ZMod (e.rescale_modulus a Q α))

def box_family_equiv (a : ℕ) (Q : σ → ℕ) [∀ α, NeZero (e.rescale_modulus a Q α)] : Box (e.rescale_modulus a Q) ≃ ∀ β, box_or_zmod_family_shifted e a Q β where
  toFun := box_to_family_forward e a Q
  invFun := box_to_family_inverse e a Q
  left_inv := by
    intro X
    funext α
    obtain ⟨p, rfl⟩ := e.surjective α
    rcases p with ⟨π, i⟩ | i
    · simp only [box_to_family_inverse, box_to_family_forward, Equiv.symm_apply_apply]
      rw [zmod_val_cast_eq (inj_equiv e Q a π (Sum.inl ((), i)))]
      exact ZMod.natCast_zmod_val _
    · simp only [box_to_family_inverse, box_to_family_forward, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val _
  right_inv := by
    intro Z
    funext β
    rcases β with π | i
    · funext α
      rcases α with ⟨⟨⟩, i⟩ | x
      · have h := zmod_val_cast_eq (inj_equiv e Q a π (Sum.inl ((), i))).symm
          (Z (Sum.inl π) (Sum.inl ((), i)) : ZMod (e₂.rescale_modulus a (reindexed_Q e Q π) (Sum.inl ((), i))))
        show ((box_to_family_inverse e a Q Z (e (Sum.inl (π, i)))).val : ZMod (e₂.rescale_modulus a (reindexed_Q e Q π) (Sum.inl ((), i)))) = _
        simp only [box_to_family_inverse, Equiv.symm_apply_apply]
        erw [h]
        exact ZMod.natCast_zmod_val _
      · exact x.elim
    · simp only [box_to_family_inverse, box_to_family_forward, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val (Z (Sum.inr i) : ZMod (e.rescale_modulus a Q (e (Sum.inr i))))

theorem coprimality_preserved_under_reindex {Q : σ → ℕ} {a : ℕ} (ha : e.parameter_constraints_modular_lift_approximations a Q) (π : Pl) : e₂.parameter_constraints_modular_lift_approximations a (reindexed_Q e Q π) := by
  exact ⟨ha.1, fun _ => ha.2 π⟩

theorem shift_commutes_with_inl (Q : σ → ℕ) (v : ℤ) (X : Box Q) (π : Pl) :
    box_to_family e Q (e.rel_update v X) (.inl π) = e₂.rel_update v (box_to_family e Q X (.inl π) : Box (reindexed_Q e Q π)) := by
  funext α
  rcases α with ⟨⟨⟩, i⟩ | x
  · show e.box_shift v X (e (Sum.inl (π, i))) = e₂.box_shift v (box_to_family e Q X (Sum.inl π)) (Sum.inl ((), i))
    simp only [root_continuity_and_factorization.box_shift, Equiv.symm_apply_apply, e₂, Equiv.refl_symm, Equiv.refl_apply]
    rfl
  · exact x.elim

theorem shift_commutes_with_inr (Q : σ → ℕ) (v : ℤ) (X : Box Q) (i : h_pl_type) :
    box_to_family e Q (e.rel_update v X) (.inr i) = box_to_family e Q X (.inr i) := by
  show e.box_shift v X (e (Sum.inr i)) = X (e (Sum.inr i))
  simp only [root_continuity_and_factorization.box_shift, Equiv.symm_apply_apply]

theorem forward_map_val_at_inj (a : ℕ) (Q : σ → ℕ) (X' : Box (e.rescale_modulus a Q)) (π : Pl) (α : auxiliary_type_unit_fin2_or_empty) :
    ((box_to_family_forward e a Q X' (.inl π) : Box (e₂.rescale_modulus a (reindexed_Q e Q π))) α).val = (X' (inj e π α)).val :=
  zmod_val_cast_eq (inj_equiv e Q a π α) _

theorem degree_preserved_under_forward_map (a : ℕ) (Q : σ → ℕ) (X' : Box (e.rescale_modulus a Q)) (π : Pl) :
    e₂.lifted_coordinate a (box_to_family_forward e a Q X' (.inl π) : Box (e₂.rescale_modulus a (reindexed_Q e Q π))) () = e.lifted_coordinate a X' π := by
  unfold root_continuity_and_factorization.lifted_coordinate
  rw [forward_map_val_at_inj, forward_map_val_at_inj]
  rfl

theorem weight_preserved_under_forward_map (a : ℕ) (Q : σ → ℕ) (wi : ℤ) (X' : Box (e.rescale_modulus a Q)) (π : Pl) :
    e₂.lifted_offset a wi (box_to_family_forward e a Q X' (.inl π) : Box (e₂.rescale_modulus a (reindexed_Q e Q π))) () = e.lifted_offset a wi X' π := by
  unfold root_continuity_and_factorization.lifted_offset
  rw [degree_preserved_under_forward_map, forward_map_val_at_inj, forward_map_val_at_inj]
  rfl

theorem exponentiation_commutes_inl (Q : σ → ℕ) [∀ α, NeZero (Q α)] (a : ℕ) (wi : ℤ) (X' : Box (e.rescale_modulus a Q)) (π : Pl) :
    box_to_family e Q (e.ex a wi X') (.inl π) = e₂.ex a wi (box_to_family_forward e a Q X' (.inl π) : Box (e₂.rescale_modulus a (reindexed_Q e Q π))) := by
  funext α
  rcases α with ⟨⟨⟩, i⟩ | x
  · show e.ex a wi X' (e (Sum.inl (π, i))) = e₂.ex a wi (box_to_family_forward e a Q X' (Sum.inl π)) (Sum.inl ((), i))
    have hs : e₂.symm (Sum.inl ((), i)) = Sum.inl ((), i) := rfl
    simp only [root_continuity_and_factorization.ex, Equiv.symm_apply_apply, hs]
    rw [weight_preserved_under_forward_map, degree_preserved_under_forward_map]
    rfl
  · exact x.elim

theorem exponentiation_commutes_inr (Q : σ → ℕ) (a : ℕ) (wi : ℤ) (X' : Box (e.rescale_modulus a Q)) (i : h_pl_type) :
    box_to_family e Q (e.ex a wi X') (.inr i) =
      (((box_to_family_forward e a Q X' (.inr i) : ZMod (e.rescale_modulus a Q (e (Sum.inr i))))).val : ZMod (Q (e (Sum.inr i)))) := by
  show e.ex a wi X' (e (Sum.inr i)) = _
  simp only [root_continuity_and_factorization.ex, Equiv.symm_apply_apply]
  rfl

end Blocks

end spectral_character_approximation.box_zmod_reindexing
