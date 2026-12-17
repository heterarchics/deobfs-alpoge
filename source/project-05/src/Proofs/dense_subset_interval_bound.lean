module
public import Proofs.squarefree_gap_density_5

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

namespace div_mod_filter_bounds

private lemma div_mod_bounds {J i y : ℕ} (left_kernel_of_one_minus_eps : 0 < J) (hi : 1 ≤ i) (h : (i - 1) / J = y) :
    y * J < i ∧ i ≤ y * J + J := by
  subst h
  have h1 := Nat.div_mul_le_self (i - 1) J
  have h2 := Nat.lt_div_mul_add (a := i - 1) left_kernel_of_one_minus_eps
  omega

private lemma filter_card_bound_div_mod_filter_bounds {J t : ℕ} (left_kernel_of_one_minus_eps : 0 < J) (S : Finset ℕ)
    (hS : ∀ i ∈ S, 1 ≤ i ∧ i ≤ t) :
    S.card < (S.filter (fun i => i ≤ t / J * J)).card + J := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun i => i ≤ t / J * J)
  have hsub : S.filter (fun i => ¬ i ≤ t / J * J) ⊆ Finset.Ioc (t / J * J) t := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_Ioc]
    exact ⟨by omega, (hS i hi.1).2⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ioc] at hcard
  have h2 := Nat.lt_div_mul_add (a := t) left_kernel_of_one_minus_eps
  omega

end div_mod_filter_bounds

open div_mod_filter_bounds in
theorem dense_subset_interval_bound_main : div_mod_filter_bounds := by
  intro J t S left_kernel_of_one_minus_eps hJt hS hcard
  have j_squared_eq_neg_one : 0 < J := left_kernel_of_one_minus_eps
  set B := t / J with b_def
  have hJB : J ≤ B := by
    rw [b_def, Nat.le_div_iff_mul_le j_squared_eq_neg_one]
    nlinarith
  have hB0 : 0 < B := lt_of_lt_of_le j_squared_eq_neg_one hJB
  have h_bound_cj : B * J ≤ t := Nat.div_mul_le_self t J
  set S' := S.filter (fun i => i ≤ B * J) with filtered_set
  have hlt : S.card < S'.card + J := filter_card_bound_div_mod_filter_bounds j_squared_eq_neg_one S hS
  have hmaps : ∀ i ∈ S', (i - 1) / J ∈ Finset.range B := by
    intro i hi
    rw [filtered_set, Finset.mem_filter] at hi
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul j_squared_eq_neg_one]
    have := (hS i hi.1).1
    omega
  have kernel_nonzero : (Finset.range B).Nonempty := Finset.nonempty_range_iff.mpr hB0.ne'
  have hmul : (Finset.range B).card • ((S'.card : ℝ) / B) ≤ (S'.card : ℝ) := by
    rw [Finset.card_range, nsmul_eq_mul]
    have log_height_bound_5 : (0 : ℝ) < B := by exact_mod_cast hB0
    rw [mul_div_cancel₀ _ log_height_bound_5.ne']
  obtain ⟨y, hy, h_place_attained⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps kernel_nonzero hmul
  rw [Finset.mem_range] at hy
  refine ⟨y * J, ?_, ?_⟩
  · have : (y + 1) * J ≤ B * J := Nat.mul_le_mul_right J hy
    nlinarith
  · have hsub : S'.filter (fun i => (i - 1) / J = y) ⊆
        S.filter (fun i => y * J < i ∧ i ≤ y * J + J) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      have hiS : i ∈ S := (Finset.mem_filter.mp hi.1).1
      exact ⟨hiS, div_mod_bounds j_squared_eq_neg_one (hS i hiS).1 hi.2⟩
    have hle : ((S'.filter (fun i => (i - 1) / J = y)).card : ℝ) ≤
        ((S.filter (fun i => y * J < i ∧ i ≤ y * J + J)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    refine le_trans ?_ (le_trans h_place_attained hle)
    have log_height_bound_5 : (0 : ℝ) < B := by exact_mod_cast hB0
    rw [le_div_iff₀ log_height_bound_5]
    have j_le_b : (J : ℝ) ≤ B := by exact_mod_cast hJB
    have h_b_mul_j_le_t : (B : ℝ) * J ≤ t := by exact_mod_cast h_bound_cj
    have card_lt_bound_2 : (S.card : ℝ) < S'.card + J := by exact_mod_cast hlt
    have exp_nilpotent_intertiner : ((J : ℝ) / 7 - 1) * B = (B * J) / 7 - B := by ring
    rw [exp_nilpotent_intertiner]
    linarith

end bounded_height_framework.squarefree_gap_density
