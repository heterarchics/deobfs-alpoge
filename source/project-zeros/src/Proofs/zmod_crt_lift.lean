module

public import Proofs.zmod_tuple_bijections

@[expose] public section

open scoped BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.crt_lift_and_zmod_family

open additive_combinatorics_sieve entropy_decomposition_determinant

def min_add_x (n j : ℕ) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) : ZMod (2 ^ j) :=
  ((p.1.val + 2 ^ n * p.2.val : ℕ) : ZMod (2 ^ j))

theorem crt_combine_val {n j : ℕ} (hnj : n ≤ j) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :
    (min_add_x n j p).val = p.1.val + 2 ^ n * p.2.val := by
  have h1 : p.1.val < 2 ^ n := ZMod.val_lt _
  have h2 : p.2.val + 1 ≤ 2 ^ (j - n) := ZMod.val_lt _
  have h3 : 2 ^ n * 2 ^ (j - n) = 2 ^ j := by rw [← pow_add, Nat.add_sub_cancel' hnj]
  have hlt : p.1.val + 2 ^ n * p.2.val < 2 ^ j := by
    calc p.1.val + 2 ^ n * p.2.val < 2 ^ n + 2 ^ n * p.2.val := Nat.add_lt_add_right h1 _
      _ = 2 ^ n * (p.2.val + 1) := by ring
      _ ≤ 2 ^ n * 2 ^ (j - n) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ j := h3
  unfold min_add_x
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem zmod_crt_lift_injective {n j : ℕ} (hnj : n ≤ j) : Function.Injective (min_add_x n j) := by
  intro p q h
  have boolean_component_weight := congrArg ZMod.val h
  rw [crt_combine_val hnj, crt_combine_val hnj] at boolean_component_weight
  have hP : 0 < 2 ^ n := by positivity
  have h1 : p.1.val = q.1.val := by
    have := congrArg (· % 2 ^ n) boolean_component_weight
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt p.1),
      Nat.mod_eq_of_lt (ZMod.val_lt q.1)] using this
  have h2 : p.2.val = q.2.val := by
    have := congrArg (· / 2 ^ n) boolean_component_weight
    simpa [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (ZMod.val_lt p.1),
      Nat.div_eq_of_lt (ZMod.val_lt q.1)] using this
  exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)

theorem crt_encode_bijective {n j : ℕ} (hnj : n ≤ j) : Function.Bijective (min_add_x n j) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨zmod_crt_lift_injective hnj, ?_⟩
  simp only [Fintype.card_prod, ZMod.card]
  rw [← pow_add, Nat.add_sub_cancel' hnj]

abbrev main_arithmetic_geometry_results (κ m n : ℕ) : Type := is_norm_on_R2 κ m → ZMod (2 ^ n)

abbrev Top (κ m : ℕ) (k : Fin (m + 1) → ℕ) (n : ℕ) : Type := ∀ α : is_norm_on_R2 κ m, ZMod (2 ^ (k α.2 - n))

def prod_equiv_pi_zmod {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (hk : ∀ i, n ≤ k i) :
    main_arithmetic_geometry_results κ m n × Top κ m k n ≃ ultrametric_germ_davenport (κ := κ) (fun i => 2 ^ k i) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
    (Equiv.piCongrRight fun α : is_norm_on_R2 κ m => Equiv.ofBijective _ (crt_encode_bijective (hk α.2)))

theorem prod_equiv_pi_zmod_apply {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (hk : ∀ i, n ≤ k i)
    (p : main_arithmetic_geometry_results κ m n × Top κ m k n) (α : is_norm_on_R2 κ m) : prod_equiv_pi_zmod hk p α = min_add_x n (k α.2) (p.1 α, p.2 α) := rfl

def shift_by_error {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (N : ℕ)
    (p : main_arithmetic_geometry_results κ m n × Top κ m k n) (x : lifted_state 𝓔 N) : main_arithmetic_geometry_results κ m n × Top κ m k n :=
  (fun α => p.1 α + ((lifted_eval 𝓔 N x α : ℤ) : ZMod (2 ^ n)), p.2)

theorem shift_by_error_bijective {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (N : ℕ)
    (x : lifted_state 𝓔 N) : Function.Bijective fun p : main_arithmetic_geometry_results κ m n × Top κ m k n => shift_by_error 𝓔 N p x :=
  (Equiv.prodCongr (Equiv.addRight fun α => ((lifted_eval 𝓔 N x α : ℤ) : ZMod (2 ^ n)))
    (Equiv.refl (Top κ m k n))).bijective

end spectral_character_approximation.Filter.crt_lift_and_zmod_family
