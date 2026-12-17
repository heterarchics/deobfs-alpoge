module

public import Proofs.zmod_crt_lift

@[expose] public section

open scoped BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.crt_lift_and_zmod_family

open additive_combinatorics_sieve entropy_decomposition_determinant

namespace sparsity_height_conditions

theorem zmod_val_add_int {n : ℕ} (a : ZMod (2 ^ n)) (t : ℤ) (h0 : 0 ≤ (a.val : ℤ) + t)
    (h1 : (a.val : ℤ) + t < 2 ^ n) : ((a + (t : ZMod (2 ^ n))).val : ℤ) = a.val + t := by
  have ha : a + (t : ZMod (2 ^ n)) = (((a.val : ℤ) + t : ℤ) : ZMod (2 ^ n)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [ha, ZMod.val_intCast]
  exact Int.emod_eq_of_lt h0 (by exact_mod_cast h1)

theorem zmod_trunc_add_int {n j : ℕ} (a : ZMod (2 ^ n)) (h : ZMod (2 ^ (j - n))) (t : ℤ)
    (h0 : 0 ≤ (a.val : ℤ) + t) (h1 : (a.val : ℤ) + t < 2 ^ n) :
    min_add_x n j (a + (t : ZMod (2 ^ n)), h) = min_add_x n j (a, h) + ((1 * t : ℤ) : ZMod (2 ^ j)) := by
  have boolean_component_weight := zmod_val_add_int a t h0 h1
  have e : ((((a + (t : ZMod (2 ^ n))).val + 2 ^ n * h.val : ℕ) : ℤ)) =
      (a.val : ℤ) + t + 2 ^ n * h.val := by
    rw [Nat.cast_add, Nat.cast_mul, boolean_component_weight]
    push_cast
    ring
  unfold min_add_x
  calc (((a + (t : ZMod (2 ^ n))).val + 2 ^ n * h.val : ℕ) : ZMod (2 ^ j))
      = ((((a + (t : ZMod (2 ^ n))).val + 2 ^ n * h.val : ℕ) : ℤ) : ZMod (2 ^ j)) :=
        (Int.cast_natCast _).symm
    _ = (((a.val : ℤ) + t + 2 ^ n * h.val : ℤ) : ZMod (2 ^ j)) := by rw [e]
    _ = ((a.val + 2 ^ n * h.val : ℕ) : ZMod (2 ^ j)) + ((1 * t : ℤ) : ZMod (2 ^ j)) := by
        push_cast
        ring

theorem filter_composition_identity {κ m N n : ℕ} {k : Fin (m + 1) → ℕ} (hk : ∀ i, n ≤ k i)
    {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} (p : main_arithmetic_geometry_results κ m n × Top κ m k n) (x : lifted_state 𝓔 N)
    (h : ∀ α, 0 ≤ ((p.1 α).val : ℤ) + lifted_eval 𝓔 N x α ∧ ((p.1 α).val : ℤ) + lifted_eval 𝓔 N x α < 2 ^ n) :
    shift_by_error 𝓔 N p x = (prod_equiv_pi_zmod hk).symm (shift_by_integer_modulus 1 (prod_equiv_pi_zmod hk p) x) := by
  rw [Equiv.eq_symm_apply]
  funext α
  show prod_equiv_pi_zmod hk (shift_by_error 𝓔 N p x) α = prod_equiv_pi_zmod hk p α + ((1 * lifted_eval 𝓔 N x α : ℤ) : ZMod (2 ^ k α.2))
  rw [prod_equiv_pi_zmod_apply, prod_equiv_pi_zmod_apply]
  exact zmod_trunc_add_int (p.1 α) (p.2 α) _ (h α).1 (h α).2

theorem crt_collision_bound {n : ℕ} (t : ℤ) :
    ((Finset.univ.filter fun a : ZMod (2 ^ n) =>
        ¬ (0 ≤ (a.val : ℤ) + t ∧ (a.val : ℤ) + t < 2 ^ n)).card : ℤ) ≤ |t| := by
  rcases le_or_gt 0 t with ht | ht
  · have hsub : (Finset.univ.filter fun a : ZMod (2 ^ n) =>
        ¬ (0 ≤ (a.val : ℤ) + t ∧ (a.val : ℤ) + t < 2 ^ n)).card ≤
        (Finset.Ico ((2 : ℤ) ^ n - t) (2 ^ n)).card := by
      apply Finset.card_le_card_of_injOn (fun a : ZMod (2 ^ n) => (a.val : ℤ))
      · intro a ha
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Ico] at ha ⊢
        have h1 : (a.val : ℤ) < 2 ^ n := by exact_mod_cast ZMod.val_lt a
        generalize (2 : ℤ) ^ n = P at *
        omega
      · intro a _ b _ hab
        exact ZMod.val_injective _ (by simp only at hab; exact_mod_cast hab)
    calc _ ≤ ((Finset.Ico ((2 : ℤ) ^ n - t) (2 ^ n)).card : ℤ) := by exact_mod_cast hsub
      _ = |t| := by rw [Int.card_Ico, sub_sub_cancel, Int.toNat_of_nonneg ht, abs_of_nonneg ht]
  · have hsub : (Finset.univ.filter fun a : ZMod (2 ^ n) =>
        ¬ (0 ≤ (a.val : ℤ) + t ∧ (a.val : ℤ) + t < 2 ^ n)).card ≤
        (Finset.Ico (0 : ℤ) (-t)).card := by
      apply Finset.card_le_card_of_injOn (fun a : ZMod (2 ^ n) => (a.val : ℤ))
      · intro a ha
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Ico] at ha ⊢
        have h1 : (a.val : ℤ) < 2 ^ n := by exact_mod_cast ZMod.val_lt a
        generalize (2 : ℤ) ^ n = P at *
        omega
      · intro a _ b _ hab
        exact ZMod.val_injective _ (by simp only at hab; exact_mod_cast hab)
    calc _ ≤ ((Finset.Ico (0 : ℤ) (-t)).card : ℤ) := by exact_mod_cast hsub
      _ = |t| := by rw [Int.card_Ico, sub_zero, Int.toNat_of_nonneg (by omega), abs_of_neg ht]

theorem fiber_cardinality_identity_zmod_equidistribution_main {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] {M : ℕ} [NeZero M]
    (i : ι) (Q : ZMod M → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun p : (ι → ZMod M) × T => Q (p.1 i)).card * M =
      (Finset.univ.filter Q).card * Fintype.card ((ι → ZMod M) × T) := by
  let e : (ι → ZMod M) × T ≃ ZMod M × (({ j // j ≠ i } → ZMod M) × T) :=
    (Equiv.prodCongr (Equiv.piSplitAt i _) (Equiv.refl T)).trans (Equiv.prodAssoc _ _ _)
  have h1 := Fintype.card_congr ((e.subtypeEquiv (p := fun p => Q (p.1 i)) (q := fun s => Q s.1)
    (fun _ => Iff.rfl)).trans (Equiv.prodSubtypeFstEquivSubtypeProd (p := Q)))
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_subtype] at h1
  have h2 : Fintype.card ((ι → ZMod M) × T) = M * Fintype.card (({ j // j ≠ i } → ZMod M) × T) := by
    rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card]
  rw [h1, h2]
  ring

end sparsity_height_conditions

open Classical in
theorem product_filter_card_ineq {κ m N n : ℕ} [NeZero N] {k : Fin (m + 1) → ℕ} (hk : ∀ i, n ≤ k i)
    {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} {pairwise_ord_bounded : ℝ} (hR : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) :
    ((Finset.univ.filter fun p : (main_arithmetic_geometry_results κ m n × Top κ m k n) × lifted_state 𝓔 N =>
        shift_by_error 𝓔 N p.1 p.2 ≠ (prod_equiv_pi_zmod hk).symm (shift_by_integer_modulus 1 (prod_equiv_pi_zmod hk p.1) p.2)).card : ℝ) ≤
      Fintype.card (is_norm_on_R2 κ m) * max pairwise_ord_bounded 0 / 2 ^ n *
        (Fintype.card (main_arithmetic_geometry_results κ m n × Top κ m k n) * Fintype.card (lifted_state 𝓔 N)) := by
  let S : lifted_state 𝓔 N × is_norm_on_R2 κ m → Finset ((main_arithmetic_geometry_results κ m n × Top κ m k n) × lifted_state 𝓔 N) := fun xa =>
    (Finset.univ.filter fun p : main_arithmetic_geometry_results κ m n × Top κ m k n =>
      ¬ (0 ≤ ((p.1 xa.2).val : ℤ) + lifted_eval 𝓔 N xa.1 xa.2 ∧
        ((p.1 xa.2).val : ℤ) + lifted_eval 𝓔 N xa.1 xa.2 < 2 ^ n)) ×ˢ {xa.1}
  have hsub : (Finset.univ.filter fun p : (main_arithmetic_geometry_results κ m n × Top κ m k n) × lifted_state 𝓔 N =>
      shift_by_error 𝓔 N p.1 p.2 ≠ (prod_equiv_pi_zmod hk).symm (shift_by_integer_modulus 1 (prod_equiv_pi_zmod hk p.1) p.2)) ⊆
      Finset.univ.biUnion S := by
    intro q hq
    rw [Finset.mem_filter] at hq
    have hex : ∃ α, ¬ (0 ≤ ((q.1.1 α).val : ℤ) + lifted_eval 𝓔 N q.2 α ∧
        ((q.1.1 α).val : ℤ) + lifted_eval 𝓔 N q.2 α < 2 ^ n) := by
      by_contra hno
      exact hq.2 (sparsity_height_conditions.filter_composition_identity hk q.1 q.2 fun α => by
        by_contra hα
        exact hno ⟨α, hα⟩)
    obtain ⟨α, hα⟩ := hex
    rw [Finset.mem_biUnion]
    exact ⟨(q.2, α), Finset.mem_univ _, Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩, Finset.mem_singleton_self _⟩⟩
  have log_height_bound : ∀ xa : lifted_state 𝓔 N × is_norm_on_R2 κ m, ((S xa).card : ℝ) ≤
      max pairwise_ord_bounded 0 / 2 ^ n * (Fintype.card (main_arithmetic_geometry_results κ m n × Top κ m k n) : ℝ) := by
    intro xa
    have hc : (S xa).card = (Finset.univ.filter fun p : main_arithmetic_geometry_results κ m n × Top κ m k n =>
        ¬ (0 ≤ ((p.1 xa.2).val : ℤ) + lifted_eval 𝓔 N xa.1 xa.2 ∧
          ((p.1 xa.2).val : ℤ) + lifted_eval 𝓔 N xa.1 xa.2 < 2 ^ n)).card := by
      simp only [S, Finset.card_product, Finset.card_singleton, mul_one]
    have hf := sparsity_height_conditions.fiber_cardinality_identity_zmod_equidistribution_main (T := Top κ m k n) (M := 2 ^ n) xa.2
      (fun a : ZMod (2 ^ n) => ¬ (0 ≤ (a.val : ℤ) + lifted_eval 𝓔 N xa.1 xa.2 ∧
        (a.val : ℤ) + lifted_eval 𝓔 N xa.1 xa.2 < 2 ^ n))
    beta_reduce at hf
    have hb := sparsity_height_conditions.crt_collision_bound (n := n) (lifted_eval 𝓔 N xa.1 xa.2)
    have hA : ((Finset.univ.filter fun a : ZMod (2 ^ n) => ¬ (0 ≤ (a.val : ℤ) + lifted_eval 𝓔 N xa.1 xa.2 ∧
        (a.val : ℤ) + lifted_eval 𝓔 N xa.1 xa.2 < 2 ^ n)).card : ℝ) ≤ max pairwise_ord_bounded 0 := by
      have h1 : ((Finset.univ.filter fun a : ZMod (2 ^ n) => ¬ (0 ≤ (a.val : ℤ) + lifted_eval 𝓔 N xa.1 xa.2 ∧
          (a.val : ℤ) + lifted_eval 𝓔 N xa.1 xa.2 < 2 ^ n)).card : ℝ) ≤
          ((|lifted_eval 𝓔 N xa.1 xa.2| : ℤ) : ℝ) := by exact_mod_cast hb
      rw [Int.cast_abs] at h1
      exact h1.trans ((hR xa.1 xa.2).trans (le_max_left _ _))
    have hf' := congrArg (Nat.cast : ℕ → ℝ) hf
    push_cast at hf'
    rw [hc, div_mul_eq_mul_div, le_div_iff₀ (by positivity), hf']
    exact mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)
  calc _ ≤ ((Finset.univ.biUnion S).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ xa, ((S xa).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ h_sum_index : lifted_state 𝓔 N × is_norm_on_R2 κ m, max pairwise_ord_bounded 0 / 2 ^ n * (Fintype.card (main_arithmetic_geometry_results κ m n × Top κ m k n) : ℝ) :=
        Finset.sum_le_sum fun xa _ => log_height_bound xa
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod (lifted_state 𝓔 N) (is_norm_on_R2 κ m), nsmul_eq_mul]
        push_cast
        ring

end spectral_character_approximation.Filter.crt_lift_and_zmod_family
