module
public import Proofs.matroid_field_bridge
public import Proofs.scaled_power_increment_density

@[expose] public section

noncomputable section
open scoped ENNReal
namespace additive_combinatorics_sieve.Field.field_bridge_data
open entropy_decomposition_determinant
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem valuation_injects_naturals (T : ring_like_structure_on_relation) {m n : ℕ}
    (h : T.nat_poly_bound_growth_bound_predicates (m : ℝ) (T.o.pow Unit) = T.nat_poly_bound_growth_bound_predicates (n : ℝ) (T.o.pow Unit)) : m = n := by
  have hm := scaled_increment_density.rel_of_equals_card (T := T) (ι := Unit) (Nat.cast_nonneg m)
  rw [h, scaled_increment_density.rel_of_equals_card (Nat.cast_nonneg n)] at hm
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hm
  rw [ENNReal.ofReal_eq_ofReal_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hm
  exact_mod_cast hm.symm

theorem nonzero_integer_maps_nonzero_to_ring (K : Type) [Field K] [CharZero K] [Algebra O K] {q : ℤ} (hq : q ≠ 0) : (q : O) ≠ 0 := by
  intro h
  have h' := congrArg (algebraMap O K) h
  rw [map_intCast, map_zero, Int.cast_eq_zero] at h'
  exact hq h'

theorem nonzero_natural_maps_nonzero_to_ring (K : Type) [Field K] [CharZero K] [Algebra O K] {n : ℕ} (hn : n ≠ 0) : (n : O) ≠ 0 := by
  have h := nonzero_integer_maps_nonzero_to_ring (O := O) K (q := (n : ℤ)) (by exact_mod_cast hn)
  rwa [Int.cast_natCast] at h

theorem val_map_mul {a b : O} (ha : a ≠ 0) (hb : b ≠ 0) : B.val (a * b) = B.val a + B.val b := by
  have h_valuation_eq : B.T.o.pow Unit ∈ B.T.C Unit := ring_like_structure_on_relation.pow_in_class
  have h1 := B.scalar (κ := Unit) (a * b) (mul_ne_zero ha hb) _ h_valuation_eq
  have h2 := B.scalar (κ := Unit) b hb _ h_valuation_eq
  have h3 := B.scalar (κ := Unit) a ha _ (B.T.power_in_span (B.val b : ℝ) _ h_valuation_eq)
  have P_holds_for_algebra_map : (a * b) • (1 : Matrix Unit Unit O) = (a • (1 : Matrix Unit Unit O)) * (b • 1) := by
    rw [smul_mul_smul_comm, one_mul]
  have h2' : ((B.iso Unit).symm (B.T.o.pow Unit)).map (b • (1 : Matrix Unit Unit O)) =
      (B.iso Unit).symm (B.T.nat_poly_bound_growth_bound_predicates (B.val b : ℝ) (B.T.o.pow Unit)) := by
    rw [← h2, OrderIso.symm_apply_apply]
  rw [P_holds_for_algebra_map, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, h2', h3, scaled_increment_density.additive_composition] at h1
  have h4 := valuation_injects_naturals B.T (m := B.val a + B.val b) (n := B.val (a * b)) (by push_cast; exact h1)
  omega

theorem val_phi_one : B.val 1 = 0 := by
  have h_valuation_eq : B.T.o.pow Unit ∈ B.T.C Unit := ring_like_structure_on_relation.pow_in_class
  have h := B.scalar (κ := Unit) (1 : O) one_ne_zero _ h_valuation_eq
  rw [one_smul, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, OrderIso.apply_symm_apply] at h
  apply valuation_injects_naturals B.T
  rw [← h, Nat.cast_zero, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity h_valuation_eq]

theorem valuation_of_negation_equals_valuation {a : O} (ha : a ≠ 0) : B.val (-a) = B.val a := by
  have hn1 : (-1 : O) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h1 : B.val (-1 : O) = 0 := by
    have h := B.val_map_mul hn1 hn1
    rw [neg_one_mul, neg_neg, B.val_phi_one] at h
    omega
  rw [neg_eq_neg_one_mul, B.val_map_mul hn1 ha, h1, zero_add]

theorem valuation_of_prime_power_field_valuation_submodule (e : ℕ) : B.val (((P : ℕ) : O) ^ e) = e := by
  have hP : ((P : ℕ) : O) ≠ 0 := nonzero_natural_maps_nonzero_to_ring 𝔽 P.prop.ne_zero
  induction e with
  | zero => rw [pow_zero]; exact B.val_phi_one
  | succ e ih => rw [pow_succ, B.val_map_mul (pow_ne_zero _ hP) hP, ih, B.val_eq_one_4]

theorem valuation_of_coprime_natural_is_zero {n : ℕ} (hn : n ≠ 0) (hd : ¬ (P : ℕ) ∣ n) : B.val (n : O) = 0 := by
  have hn' : (n : O) ≠ 0 := nonzero_natural_maps_nonzero_to_ring 𝔽 hn
  have hP : ((P : ℕ) : O) ≠ 0 := nonzero_natural_maps_nonzero_to_ring 𝔽 P.prop.ne_zero
  have p_mem_prime : ((P : ℕ) : O) ∈ 𝔓 := by
    have h := (B.val_residue_exists _ hP 1).2 (by rw [B.val_eq_one_4])
    rwa [pow_one] at h
  have hcop : IsCoprime (n : ℤ) ((P : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd P.prop).mpr hd)
  obtain ⟨u, v, huv⟩ := hcop
  by_contra h0
  have hmem : (n : O) ∈ 𝔓 := by
    have h := (B.val_residue_exists _ hn' 1).2 (by omega)
    rwa [pow_one] at h
  have h1 : (1 : O) ∈ 𝔓 := by
    have h := congrArg (Int.cast : ℤ → O) huv
    push_cast at h
    rw [← h]
    exact 𝔓.add_mem (𝔓.mul_mem_left _ hmem) (𝔓.mul_mem_left _ p_mem_prime)
  have h2 := (B.val_residue_exists 1 one_ne_zero 1).1 (by rwa [pow_one])
  rw [B.val_phi_one] at h2
  omega

theorem val_phi_nat_cast {n : ℕ} (hn : n ≠ 0) : B.val (n : O) = padicValNat P n := by
  have : Fact (Nat.Prime (P : ℕ)) := ⟨P.prop⟩
  obtain ⟨e, m, hd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn P P.prop.ne_one
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  have hP : ((P : ℕ) : O) ≠ 0 := nonzero_natural_maps_nonzero_to_ring 𝔽 P.prop.ne_zero
  rw [Nat.cast_mul, Nat.cast_pow, B.val_map_mul (pow_ne_zero _ hP) (nonzero_natural_maps_nonzero_to_ring 𝔽 hm),
    B.valuation_of_prime_power_field_valuation_submodule, B.valuation_of_coprime_natural_is_zero hm hd, padicValNat.mul (pow_ne_zero _ P.prop.ne_zero) hm,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hd]

theorem val_phi_int_cast {q : ℤ} (hq : q ≠ 0) : B.val (q : O) = padicValInt P q := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg q
  · have hn : n ≠ 0 := by rintro rfl; simp at hq
    rw [Int.cast_natCast, B.val_phi_nat_cast hn]
    simp [padicValInt]
  · have hn : n ≠ 0 := by rintro rfl; simp at hq
    rw [Int.cast_neg, Int.cast_natCast, B.valuation_of_negation_equals_valuation (nonzero_natural_maps_nonzero_to_ring 𝔽 hn), B.val_phi_nat_cast hn]
    simp [padicValInt]

theorem val_is_valuation : B.T.scalar_map_padic_val_property P := by
  intro ι _ _ S hS q hq
  have h := B.scalar ((q : ℤ) : O) (nonzero_integer_maps_nonzero_to_ring 𝔽 hq) S hS
  have ht : ((q : ℤ) : O) • (1 : Matrix ι ι O) = tomain_hypotheses_bundle_automorphic_transfer_framework_2 (q • (1 : Matrix ι ι ℤ)) := by
    ext i j
    simp only [tomain_hypotheses_bundle_automorphic_transfer_framework_2, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [ht, B.iso_map, OrderIso.apply_symm_apply, B.val_phi_int_cast hq] at h
  exact h

end additive_combinatorics_sieve.Field.field_bridge_data

namespace additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois
open entropy_decomposition_determinant
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}

end additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois
