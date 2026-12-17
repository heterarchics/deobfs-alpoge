module
public import Proofs.squarefree_value_density_2
public import Proofs.poly_divisibility_lemma

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

namespace primorial_local_density

theorem coprime_mod_n_iff (x n : ℕ) : (x % n).Coprime n ↔ x.Coprime n := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]

theorem coprime_crt_counting {a b : ℕ} (h : a.Coprime b) (P R : ℕ → Prop) [DecidablePred P] [DecidablePred R]
    (hP : ∀ x, P x ↔ P (x % a)) (hR : ∀ x, R x ↔ R (x % b)) :
    {x ∈ Finset.range (a * b) | P x ∧ R x}.card =
      {x ∈ Finset.range a | P x}.card * {x ∈ Finset.range b | R x}.card := by
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun x => (x % a, x % b))
    (fun p => (Nat.chineseRemainder h p.1 p.2 : ℕ)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    obtain ⟨h_lt_one, hPx, h_config_exists⟩ := hx
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at h_lt_one)
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at h_lt_one)
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨⟨Nat.mod_lt _ ha, (hP x).mp hPx⟩, ⟨Nat.mod_lt _ hb, (hR x).mp h_config_exists⟩⟩
  · intro p hp
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod,
      Set.mem_ofPred_eq] at hp
    obtain ⟨⟨h_hp_left, h1⟩, ⟨h_pair_right, h2⟩⟩ := hp
    have ha : a ≠ 0 := by rintro rfl; simp at h_hp_left
    have hb : b ≠ 0 := by rintro rfl; simp at h_pair_right
    have hc := (Nat.chineseRemainder h p.1 p.2).2
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨Nat.chineseRemainder_lt_mul h p.1 p.2 ha hb, (hP _).mpr ?_, (hR _).mpr ?_⟩
    · rw [hc.1, Nat.mod_eq_of_lt h_hp_left]
      exact h1
    · rw [hc.2, Nat.mod_eq_of_lt h_pair_right]
      exact h2
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    have hc := (Nat.chineseRemainder h (x % a) (x % b)).2
    have infimum_related_value : (Nat.chineseRemainder h (x % a) (x % b) : ℕ) ≡ x [MOD a * b] :=
      (Nat.modEq_and_modEq_iff_modEq_mul h).mp
        ⟨hc.1.trans (Nat.mod_modEq x a), hc.2.trans (Nat.mod_modEq x b)⟩
    have ha : a ≠ 0 := by rintro rfl; simp at hx
    have hb : b ≠ 0 := by rintro rfl; simp at hx
    exact infimum_related_value.eq_of_lt_of_lt (Nat.chineseRemainder_lt_mul h _ _ ha hb) hx.1
  · intro p hp
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod,
      Set.mem_ofPred_eq] at hp
    have hc := (Nat.chineseRemainder h p.1 p.2).2
    ext
    · exact Eq.trans hc.1 (Nat.mod_eq_of_lt hp.1.1)
    · exact Eq.trans hc.2 (Nat.mod_eq_of_lt hp.2.1)

theorem poly_eval_divisibility_mod (f : ℤ[X]) {n m : ℕ} (hnm : n ^ 2 ∣ m) (x : ℕ) :
    (n : ℤ) ^ 2 ∣ f.eval (x : ℤ) ↔ (n : ℤ) ^ 2 ∣ f.eval ((x % m : ℕ) : ℤ) := by
  have key := eval_mod_divisibility.eval_mod_divisibility_2 f (n ^ 2)
  have hcast : ((n ^ 2 : ℕ) : ℤ) = (n : ℤ) ^ 2 := by push_cast; rfl
  rw [← hcast, key x, key (x % m), Nat.mod_mod_of_dvd x hnm]

theorem primorial_prime_step {z : ℕ} (hp : (z + 1).Prime) : primorial (z + 1) = primorial z * (z + 1) := by
  unfold primorial
  rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_left hp,
    Finset.prod_insert (by simp), mul_comm]

theorem primorial_composite_step {z : ℕ} (hp : ¬ (z + 1).Prime) : primorial (z + 1) = primorial z := by
  unfold primorial
  rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_right hp]

theorem prime_step {z : ℕ} (hp : (z + 1).Prime) : primorial_squared (z + 1) = primorial_squared z * (z + 1) ^ 2 := by
  unfold primorial_squared
  rw [primorial_prime_step hp, mul_pow]

theorem totient_z_coprime_prime_sq {z : ℕ} (hp : (z + 1).Prime) : (primorial_squared z).Coprime ((z + 1) ^ 2) := by
  unfold primorial_squared
  refine Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr ?_).symm
  rw [hp.dvd_primorial_iff]
  omega

theorem card_succ_prime (f : ℤ[X]) {z : ℕ} (hp : (z + 1).Prime) :
    (good_residue_set f (z + 1)).card = (good_residue_set f z).card * coprime_nondivisor_count f (z + 1) := by
  have hcop := totient_z_coprime_prime_sq hp
  set l := z + 1 with hl
  unfold good_residue_set coprime_nondivisor_count
  rw [prime_step hp, ← coprime_crt_counting hcop
    (fun x => x.Coprime (primorial_squared z) ∧
      ∀ l' ∈ Finset.range (z + 1), l'.Prime → ¬ (l' : ℤ) ^ 2 ∣ f.eval ((x : ℕ) : ℤ))
    (fun x => x.Coprime l ∧ ¬ (l : ℤ) ^ 2 ∣ f.eval ((x : ℕ) : ℤ))]
  · refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    rw [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff two_pos, hl, Finset.range_add_one (n := z + 1),
      Finset.forall_mem_insert]
    constructor
    · rintro ⟨⟨hQx, rank_subset_le⟩, hlast, h_prod_bound_2⟩
      exact ⟨⟨hQx, h_prod_bound_2⟩, rank_subset_le, hlast hp⟩
    · rintro ⟨⟨hQx, h_prod_bound_2⟩, rank_subset_le, hlast⟩
      exact ⟨⟨hQx, rank_subset_le⟩, fun _ => hlast, h_prod_bound_2⟩
  · intro x
    refine and_congr (coprime_mod_n_iff x _).symm (forall₂_congr fun l' hl' => imp_congr_right fun h_coprime_mod => ?_)
    refine not_congr (poly_eval_divisibility_mod f ?_ x)
    unfold primorial_squared
    refine pow_dvd_pow_of_dvd ((h_coprime_mod.dvd_primorial_iff).mpr ?_) 2
    simpa [Nat.lt_succ_iff] using hl'
  · intro x
    refine and_congr ?_ (not_congr (poly_eval_divisibility_mod f dvd_rfl x))
    rw [← Nat.coprime_pow_right_iff two_pos x l, ← Nat.coprime_pow_right_iff two_pos (x % l ^ 2) l,
      coprime_mod_n_iff]

theorem succ_nonprime_eq (f : ℤ[X]) {z : ℕ} (hp : ¬ (z + 1).Prime) :
    good_residue_set f (z + 1) = good_residue_set f z := by
  unfold good_residue_set
  rw [primorial_squared, primorial_composite_step hp, ← primorial_squared]
  refine Finset.filter_congr fun x _ => and_congr_right fun _ => ?_
  rw [Finset.range_add_one (n := z + 1), Finset.forall_mem_insert]
  exact ⟨fun h => h.2, fun h => ⟨fun h' => absurd h' hp, h⟩⟩

end primorial_local_density

open primorial_local_density in
theorem product_formula_local_density_squarefree_value_density_3_2 : primorial_local_density := by
  intro f z
  induction z with
  | zero =>
    have hadm : good_residue_set f 0 = {0} := by
      ext x
      simp [good_residue_set, primorial_squared, primorial_zero, Nat.not_prime_zero]
    simp [local_density_ratio, hadm, primorial_squared, primorial_zero, Finset.filter_singleton, Nat.not_prime_zero]
  | succ z ih =>
    by_cases hp : (z + 1).Prime
    · rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_left hp, Finset.prod_insert (by simp), ← ih]
      unfold local_density_ratio
      rw [card_succ_prime f hp, prime_step hp, Nat.totient_mul (totient_z_coprime_prime_sq hp)]
      push_cast
      rw [mul_div_mul_comm, mul_comm]
    · rw [Finset.range_add_one (n := z + 1), Finset.filter_insert, ite_eq_right hp, ← ih]
      unfold local_density_ratio
      rw [succ_nonprime_eq f hp, primorial_squared, primorial_composite_step hp, ← primorial_squared]

end bounded_height_framework.squarefree_value_density_3
