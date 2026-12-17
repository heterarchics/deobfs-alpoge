module
public import Proofs.basis_repr_zmod_quotient
public import Proofs.measure_lift_carry_bounds

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field.collision_probability_and_fiber_cardinality
open entropy_decomposition_determinant probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace basis_expansion_and_zmod_filtering

theorem basis_linear_combination_expand (b : Module.Basis D ℤ O) {q M : ℕ} (s : ℕ) (y : vec_mod_q D q) (z : vec_mod_q D M) :
    lift_vec_to_O b y + (s : O) * lift_vec_to_O b z = ∑ c, (((y c).val : ℤ) + s * (z c).val) • b c := by
  simp only [lift_vec_to_O, Finset.mul_sum, add_smul, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem basis_round_trip_identity (b : Module.Basis D ℤ O) {N : ℕ} [NeZero N] (n : D → ℤ)
    (h0 : ∀ c, 0 ≤ n c) (hN : ∀ c, n c < N) :
    lift_vec_to_O b (basis_repr_to_zmod b N (∑ c, n c • b c)) = ∑ c, n c • b c := by
  simp only [lift_vec_to_O, basis_repr_to_zmod, b.repr_sum_self]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h0 c) (hN c)]

theorem zmod_pair_cardinality_bound_surjection_cardinality_and_zmod_shift {s M N₁ : ℕ} [NeZero M] (h_s_dvd_n1 : s ∣ N₁) (hs : 0 < s) {a : ℕ} (ha : a < N₁)
    {_ : DecidablePred fun c : ZMod M => s * M ≤ a + s * c.val} :
    ((Finset.univ.filter fun c : ZMod M => s * M ≤ a + s * c.val).card : ℝ) ≤ (N₁ / s : ℕ) := by
  obtain ⟨k, rfl⟩ := h_s_dvd_n1
  rw [Nat.mul_div_cancel_left k hs]
  have hle : (Finset.univ.filter fun c : ZMod M => s * M ≤ a + s * c.val).card ≤
      (Finset.Ico (M - k) M).card := by
    refine Finset.card_le_card_of_injOn (fun c => c.val) ?_ ?_
    · intro c hc
      have hc' : s * M ≤ a + s * c.val := (Finset.mem_filter.1 hc).2
      have hlt : c.val < M := ZMod.val_lt c
      have hMk : M < k + c.val + 1 := by
        by_contra hh
        push_neg at hh
        have h1 : s * (k + c.val + 1) ≤ s * M := Nat.mul_le_mul_left s hh
        nlinarith
      simp only [Finset.coe_Ico, Set.mem_Ico]
      omega
    · intro c _ c' _ h
      exact ZMod.val_injective M h
  rw [Nat.card_Ico] at hle
  exact_mod_cast hle.trans (by omega)

end basis_expansion_and_zmod_filtering

open basis_expansion_and_zmod_filtering additive_combinatorics_sieve.Field.measure_basis_lift_bounds in
theorem collision_probability_bound_collision_probability_and_fiber_cardinality (b : Module.Basis D ℤ O) {s N N₁ M : ℕ} [NeZero N] [NeZero N₁] [NeZero M]
    (hNM : N = s * M) (h_s_dvd_n1 : s ∣ N₁) {X₁ : product_finite_type → vec_mod_q D N₁} {T : product_finite_type → O} {Z' : product_finite_type → vec_mod_q D M}
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z') (hi : Indep Z' fun ω => (X₁ ω, T ω)) :
    probability_x (fun ω => lift_vec_to_O b (basis_repr_to_zmod b N (lift_vec_to_O b (add_basis_repr_to_zmod b (X₁ ω) (T ω)) + (s : O) * lift_vec_to_O b (Z' ω))) ≠
      lift_vec_to_O b (add_basis_repr_to_zmod b (X₁ ω) (T ω)) + (s : O) * lift_vec_to_O b (Z' ω)) ≤ Fintype.card D * (N₁ : ℝ) / N := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exact absurd (by rw [hNM, h, zero_mul]) (NeZero.ne N)
    · exact h
  have h_discrepancy_bound : ∀ j, probability_x (fun ω => s * M ≤ (add_basis_repr_to_zmod b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) ≤
      (N₁ : ℝ) / N := by
    intro j
    have hij : Indep (fun ω => Z' ω j) (fun ω => (X₁ ω, T ω)) :=
      hi.mono (fun ω ω' h => by rw [h]) (fun ω ω' h => h)
    refine (modular_update_probability.filtered_measure_bound (a_measurable one_point_weighted_sum_probabilistic_independence_bounds j) hij
      (fun eval_option_sum c => s * M ≤ (add_basis_repr_to_zmod b eval_option_sum.1 eval_option_sum.2 j).val + s * c.val) (m := ((N₁ / s : ℕ) : ℝ))
      fun ω => zmod_pair_cardinality_bound_surjection_cardinality_and_zmod_shift h_s_dvd_n1 hs (ZMod.val_lt (add_basis_repr_to_zmod b (X₁ ω) (T ω) j))).trans
      (le_of_eq ?_)
    rw [ZMod.card, Nat.cast_div h_s_dvd_n1 (by exact_mod_cast hs.ne'), hNM, Nat.cast_mul]
    field_simp
  calc probability_x _ ≤ probability_x (fun ω => ∃ j ∈ (Finset.univ : Finset D),
        s * M ≤ (add_basis_repr_to_zmod b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) := by
        refine modular_update_probability.entropy_monotone_in_event fun ω hω => ?_
        by_contra hc
        push_neg at hc
        apply hω
        rw [basis_linear_combination_expand]
        refine basis_round_trip_identity b _ (fun c => by positivity) fun c => ?_
        have := hc c (Finset.mem_univ c)
        rw [hNM]
        exact_mod_cast this
    _ ≤ ∑ j ∈ (Finset.univ : Finset D),
        probability_x (fun ω => s * M ≤ (add_basis_repr_to_zmod b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) := outer_measure_subadditivity_2 _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset D), ((N₁ : ℝ) / N) := Finset.sum_le_sum fun j _ => h_discrepancy_bound j
    _ = Fintype.card D * (N₁ : ℝ) / N := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end additive_combinatorics_sieve.Field.collision_probability_and_fiber_cardinality
