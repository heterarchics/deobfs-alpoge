import Mathlib
import Proofs.hecke_character_lseries
import Proofs.ideal_congruence_mod

namespace invariant_function_structure

namespace artin_l_frobenius

namespace sign_maps_zeta_bounds

open NumberField NumberField.InfinitePlace Filter Topology

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] (m : Ideal (𝓞 K))

def coprime_nonzero_ideal_submonoid : Submonoid (Ideal (𝓞 K)) where
  carrier := {I | I ≠ ⊥ ∧ IsCoprime I m}
  mul_mem' := fun ha hb => ideal_coprime_mul ha hb
  one_mem' := by
    rw [Ideal.one_eq_top]
    exact top_ideal_coprime m

def coprime_ideal_congruence : Con (coprime_nonzero_ideal_submonoid K m) where
  r I J := equiv_ideal_relation K M m I.1 J.1
  iseqv := ⟨fun I => ideal_congruent_refl I.1, fun h => ideal_congruent_symm h,
    fun h₁ h₂ => ideal_congruent_trans h₁ h₂⟩
  mul' := fun h h' => ideal_congruent_mul h h'

abbrev coprime_ideal_quotient_type : Type := (coprime_ideal_congruence K M m).Quotient

variable {K M m}

def mk_coprime_ideal_class {I : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) : coprime_ideal_quotient_type K M m :=
  (coprime_ideal_congruence K M m).mk' ⟨I, hI⟩

variable (K M m) in
theorem card_coprime_ideal_quotient : Nat.card (coprime_ideal_quotient_type K M m) = equiv_class_count K M m := by
  unfold equiv_class_count
  symm
  apply Nat.card_congr
  exact Quot.congr
    { toFun := fun I => ⟨I.1, I.2⟩
      invFun := fun I => ⟨I.1, I.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } (fun _ _ => Iff.rfl)

variable (K M m) in
theorem coprime_ideal_quotient_cancel_mul : IsCancelMul (coprime_ideal_quotient_type K M m) := by
  have hl : ∀ a b c : coprime_ideal_quotient_type K M m, a * b = a * c → b = c := by
    intro a b c
    induction a using Con.induction_on with
    | H x =>
    induction b using Con.induction_on with
    | H y =>
    induction c using Con.induction_on with
    | H z =>
    intro h
    rw [← Con.coe_mul, ← Con.coe_mul, Con.eq] at h
    rw [Con.eq]
    have h' : equiv_ideal_relation K M m (y.1 * x.1) (z.1 * x.1) := by
      rw [mul_comm y.1, mul_comm z.1]
      exact h
    exact ideal_congruent_cancel_mul x.2.1 h'
  exact
    { mul_left_cancel := fun a b c h => hl a b c h
      mul_right_cancel := fun a b c h => by
        have h' : a * b = a * c := by
          rw [mul_comm a b, mul_comm a c]
          exact h
        exact hl a b c h' }

theorem mk_eq_iff_congruent {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (left_kernel_of_one_minus_eps : J ≠ ⊥ ∧ IsCoprime J m) :
    mk_coprime_ideal_class (M := M) hI = mk_coprime_ideal_class left_kernel_of_one_minus_eps ↔ equiv_ideal_relation K M m I J := by
  exact (coprime_ideal_congruence K M m).eq

theorem mk_mul_homomorphism {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (left_kernel_of_one_minus_eps : J ≠ ⊥ ∧ IsCoprime J m) :
    mk_coprime_ideal_class (M := M) (ideal_coprime_mul hI left_kernel_of_one_minus_eps) = mk_coprime_ideal_class hI * mk_coprime_ideal_class left_kernel_of_one_minus_eps := by
  unfold mk_coprime_ideal_class
  rw [← map_mul]
  rfl

theorem mk_top_ideal_eq_one : mk_coprime_ideal_class (M := M) (top_ideal_coprime m) = 1 := by
  unfold mk_coprime_ideal_class
  rw [← map_one ((coprime_ideal_congruence K M m).mk')]
  congr 1
  exact Subtype.ext Ideal.one_eq_top.symm

theorem quotient_surjective_sign_maps_zeta_bounds (x : coprime_ideal_quotient_type K M m) :
    ∃ (I : Ideal (𝓞 K)) (hI : I ≠ ⊥ ∧ IsCoprime I m), mk_coprime_ideal_class hI = x := by
  obtain ⟨y, hy⟩ := Con.mk'_surjective x
  exact ⟨y.1, y.2, hy⟩

end sign_maps_zeta_bounds

end artin_l_frobenius

end invariant_function_structure
