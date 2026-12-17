module
public import Proofs.squarefree_gap_density_4

@[expose] public section

noncomputable section

namespace bounded_height_framework.squarefree_gap_density

open diophantine_approximation_height_bounds valuation_height_bounds_4

namespace power_free_decomposition_bounds

theorem card_bound_sixth_power_free_decomp (hP : logarithmic_count_of_solutions) (x N : ℕ) (S : Set ℕ)
    (hS : ∀ n ∈ S, ∃ a b c d : ℕ, n = a ^ 2 * b ^ 3 ∧ d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1 ∧
      1 ≤ a ∧ a ≤ x ∧ 1 ≤ b ∧ b ≤ N ∧ 1 ≤ d ∧ d ≤ N) :
    S.ncard ≤ N * N * (Nat.log 2 x + 1) := by
  classical
  let A : ℕ × ℕ → Finset ℕ := fun p =>
    (Finset.Icc 1 x).filter (fun a => ∃ c : ℕ, p.2 ^ 3 * c ^ 2 = p.1 ^ 3 * a ^ 2 + 1)
  let T : Finset ℕ := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).biUnion
    (fun p => (A p).image (fun a => a ^ 2 * p.1 ^ 3))
  have hST : S ⊆ (T : Set ℕ) := by
    intro n hn
    obtain ⟨a, b, c, d, rfl, hc, imaginary_part_inequality, hax, hb1, h_b_le_n, moller_column_decomposition, term_tbyzkj⟩ := hS n hn
    simp only [T, A, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_image, Finset.mem_filter, exists_prop]
    exact ⟨(b, d), ⟨⟨hb1, h_b_le_n⟩, moller_column_decomposition, term_tbyzkj⟩, a, ⟨⟨imaginary_part_inequality, hax⟩, c, hc⟩, rfl⟩
  have hA : ∀ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (A p).card ≤ Nat.log 2 x + 1 := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    have h := hP p.1 p.2 x (by omega) (by omega)
    have h_set_eq_singleton : ((A p : Finset ℕ) : Set ℕ) =
        {a : ℕ | 1 ≤ a ∧ a ≤ x ∧ ∃ c : ℕ, p.2 ^ 3 * c ^ 2 = p.1 ^ 3 * a ^ 2 + 1} := by
      ext a
      simp [A, and_assoc]
    rw [← h_set_eq_singleton, Set.ncard_coe_finset] at h
    exact h
  calc S.ncard ≤ (T : Set ℕ).ncard := Set.ncard_le_ncard hST (Finset.finite_toSet T)
    _ = T.card := Set.ncard_coe_finset T
    _ ≤ ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, ((A p).image (fun a => a ^ 2 * p.1 ^ 3)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (Nat.log 2 x + 1) :=
      Finset.sum_le_sum fun p hp => Finset.card_image_le.trans (hA p hp)
    _ = N * N * (Nat.log 2 x + 1) := by simp

theorem log_bound_by_power_power_free_decomposition_bounds (δ : ℝ) (hδ : 0 < δ) (x : ℕ) (hx : 1 ≤ x) :
    ((Nat.log 2 x : ℕ) : ℝ) + 1 ≤ (1 / (δ * Real.log 2) + 1) * (x : ℝ) ^ δ := by
  have hx0 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have house_pow_le_pow_house : ((2 ^ Nat.log 2 x : ℕ) : ℝ) ≤ x := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have nonvanishing_log_representation : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) house_pow_le_pow_house
    rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at this
  have hle : Real.log x ≤ (x : ℝ) ^ δ / δ := Real.log_le_rpow_div (by positivity) hδ
  have h1 : (1 : ℝ) ≤ (x : ℝ) ^ δ := Real.one_le_rpow hx0 hδ.le
  have hL : (Nat.log 2 x : ℝ) ≤ 1 / (δ * Real.log 2) * (x : ℝ) ^ δ := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    have : (x : ℝ) ^ δ / δ * δ = (x : ℝ) ^ δ := div_mul_cancel₀ _ hδ.ne'
    nlinarith
  nlinarith

theorem power_inequality_sq_bound (δ y B : ℝ) (hδ : 0 ≤ δ) (hy : 1 ≤ y) (h : y ^ ((1 + δ) / 2) ≤ B) :
    y ≤ B ^ 2 := by
  have h1 : y ^ ((1 : ℝ) / 2) ≤ y ^ ((1 + δ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hy (by linarith)
  rw [← Real.sqrt_eq_rpow] at h1
  have hs : Real.sqrt y ≤ B := h1.trans h
  have hs0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  calc y = Real.sqrt y * Real.sqrt y := (Real.mul_self_sqrt (by linarith)).symm
    _ ≤ B * B := mul_le_mul hs hs hs0 (hs0.trans hs)
    _ = B ^ 2 := (sq B).symm

end power_free_decomposition_bounds

open power_free_decomposition_bounds in
theorem main_proposition_chain_instance : power_free_decomposition_bounds := by
  intro h_bilinear_bound_2 hP coprime_implies_result habc ε hε
  set δ : ℝ := ε / 5 with h_det_eq_6
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK⟩ := habc δ hδ
  refine ⟨K ^ 4 * (2 ^ δ) ^ 4 * (1 / (δ * Real.log 2) + 1), fun x hx => ?_⟩
  set M : ℝ := (K * ((2 : ℝ) * x) ^ δ) ^ 2 with hM
  have omega1_relation : 0 ≤ M := sq_nonneg _
  set N : ℕ := ⌊M⌋₊
  have hNM : (N : ℝ) ≤ M := Nat.floor_le omega1_relation
  have h_factorization_7 := card_bound_sixth_power_free_decomp hP x N
    {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ def_squarefree n ∧ def_squarefree (n + 1)} (by
      rintro n ⟨hn1, hnx, hpn, h_remainder_16⟩
      obtain ⟨a, b, rfl⟩ := h_bilinear_bound_2 _ hpn
      obtain ⟨c, d, hcd⟩ := h_bilinear_bound_2 _ h_remainder_16
      have ha : a ≠ 0 := by rintro rfl; simp at hn1
      have hb : b ≠ 0 := by rintro rfl; simp at hn1
      have hd : d ≠ 0 := by rintro rfl; simp at hcd
      have hab := coprime_implies_result δ K hδ hK (a ^ 2 * b ^ 3) a b c d (by omega) rfl hcd
      have hn2 : ((a ^ 2 * b ^ 3 + 1 : ℕ) : ℝ) ≤ 2 * x := by
        have : a ^ 2 * b ^ 3 + 1 ≤ 2 * x := by omega
        exact_mod_cast this
      have h_pullback_3 : (1 : ℝ) ≤ ((b * d : ℕ) : ℝ) := by
        have : 1 ≤ b * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hb hd)
        exact_mod_cast this
      have hpos : 0 < ((a ^ 2 * b ^ 3 + 1 : ℕ) : ℝ) ^ δ := Real.rpow_pos_of_pos (by positivity) δ
      have hK0 : 0 ≤ K := by
        by_contra hK'
        replace hK' := lt_of_not_ge hK'
        have h1 : 0 < ((b * d : ℕ) : ℝ) ^ ((1 + δ) / 2) := Real.rpow_pos_of_pos (by linarith) _
        nlinarith
      have hB : ((b * d : ℕ) : ℝ) ^ ((1 + δ) / 2) ≤ K * ((2 : ℝ) * x) ^ δ :=
        hab.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hn2 hδ.le) hK0)
      have h_power_ineq_4 : ((b * d : ℕ) : ℝ) ≤ M := power_inequality_sq_bound δ _ _ hδ.le h_pullback_3 hB
      have h_b_le_n : b ≤ N := by
        apply Nat.le_floor
        have : b ≤ b * d := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hd)
        exact (Nat.cast_le.mpr this).trans h_power_ineq_4
      have term_tbyzkj : d ≤ N := by
        apply Nat.le_floor
        have : d ≤ b * d := Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero hb)
        exact (Nat.cast_le.mpr this).trans h_power_ineq_4
      have hax : a ≤ x := by
        have h1 : a ≤ a ^ 2 := by nlinarith [Nat.pos_of_ne_zero ha]
        have h2 : a ^ 2 ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
        omega
      exact ⟨a, b, c, d, rfl, by rw [mul_comm (d ^ 3), ← hcd]; ring, Nat.pos_of_ne_zero ha, hax,
        Nat.pos_of_ne_zero hb, h_b_le_n, Nat.pos_of_ne_zero hd, term_tbyzkj⟩)
  have squarefree_count_bound : (({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ def_squarefree n ∧ def_squarefree (n + 1)}.ncard : ℕ) : ℝ) ≤
      (N : ℝ) * N * ((Nat.log 2 x : ℕ) + 1) := by exact_mod_cast h_factorization_7
  have nonvanishing_log_representation := log_bound_by_power_power_free_decomposition_bounds δ hδ x hx
  have h_pow_five : ((x : ℝ) ^ δ) ^ 5 = (x : ℝ) ^ ε := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    rw [h_det_eq_6]
    push_cast
    ring
  have scaled_torsion_identity : M = K ^ 2 * (2 ^ δ) ^ 2 * ((x : ℝ) ^ δ) ^ 2 := by
    rw [hM, Real.mul_rpow (by norm_num) (by positivity)]
    ring
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have l_pos : (0 : ℝ) ≤ (Nat.log 2 x : ℕ) + 1 := by positivity
  calc _ ≤ (N : ℝ) * N * ((Nat.log 2 x : ℕ) + 1) := squarefree_count_bound
    _ ≤ M * M * ((1 / (δ * Real.log 2) + 1) * (x : ℝ) ^ δ) := by
      apply mul_le_mul (mul_le_mul hNM hNM valuation_bound_submodule_2 omega1_relation) nonvanishing_log_representation l_pos (mul_nonneg omega1_relation omega1_relation)
    _ = K ^ 4 * (2 ^ δ) ^ 4 * (1 / (δ * Real.log 2) + 1) * ((x : ℝ) ^ δ) ^ 5 := by
      rw [scaled_torsion_identity]; ring
    _ = K ^ 4 * (2 ^ δ) ^ 4 * (1 / (δ * Real.log 2) + 1) * (x : ℝ) ^ ε := by rw [h_pow_five]

end bounded_height_framework.squarefree_gap_density
