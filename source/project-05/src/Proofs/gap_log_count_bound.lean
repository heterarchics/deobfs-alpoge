module
public import Proofs.squarefree_gap_density_4

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

namespace gap_implies_log_count

theorem separated_set_card_bound_separated_set_cardinality (X : ℕ) (s : Finset ℕ) (hs : ∀ x ∈ s, 1 ≤ x ∧ x ≤ X)
    (sieve_nonzero_cond : ∀ x ∈ s, ∀ y ∈ s, x < y → 2 * x ≤ y) : s.card ≤ Nat.log 2 X + 1 := by
  induction X using Nat.strong_induction_on generalizing s with
  | _ X ih =>
  rcases s.eq_empty_or_nonempty with rfl | kernel_nonzero
  · simp
  have hm : s.max' kernel_nonzero ∈ s := s.max'_mem kernel_nonzero
  have hsub : ∀ x ∈ s.erase (s.max' kernel_nonzero), 1 ≤ x ∧ x ≤ X / 2 := by
    intro x hx
    obtain ⟨hxm, hxs⟩ := Finset.mem_erase.1 hx
    have hlt : x < s.max' kernel_nonzero := lt_of_le_of_ne (s.le_max' x hxs) hxm
    have h2 := sieve_nonzero_cond x hxs _ hm hlt
    have h_dvd_count := (hs _ hm).2
    exact ⟨(hs x hxs).1, by omega⟩
  have hcard : s.card = (s.erase (s.max' kernel_nonzero)).card + 1 := (Finset.card_erase_add_one hm).symm
  rcases Nat.lt_or_ge X 2 with hX | hX
  · have house_zero_eq_zero_house_function_and_theta_polynomials : (s.erase (s.max' kernel_nonzero)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have := hsub x hx
      omega
    omega
  · have ih' := ih (X / 2) (Nat.div_lt_self (by omega) (by norm_num)) (s.erase (s.max' kernel_nonzero)) hsub
      (fun x hx y hy hxy =>
        sieve_nonzero_cond x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
    have nonvanishing_log_representation : Nat.log 2 (X / 2) = Nat.log 2 X - 1 := Nat.log_div_base 2 X
    have hpos : 1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) (by rw [pow_one]; exact hX)
    omega

end gap_implies_log_count

theorem gap_implies_log_count_theorem : gap_implies_log_count := by
  classical
  intro sieve_nonzero_cond b d X hb hd
  have h_set_eq_singleton : {a : ℕ | 1 ≤ a ∧ a ≤ X ∧ ∃ c : ℕ, d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1} =
      ↑((Finset.Icc 1 X).filter (fun a => ∃ c : ℕ, d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1)) := by
    ext a
    simp [and_assoc]
  rw [h_set_eq_singleton, Set.ncard_coe_finset]
  apply gap_implies_log_count.separated_set_card_bound_separated_set_cardinality
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    exact hx.1
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx hy
    obtain ⟨⟨hx1, -⟩, c, hc⟩ := hx
    obtain ⟨-, c', hc'⟩ := hy
    exact sieve_nonzero_cond x b c d y c' hx1 hb hd hc hc' hxy

end bounded_height_framework.squarefree_gap_density
