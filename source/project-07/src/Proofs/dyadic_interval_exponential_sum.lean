module
public import Proofs.cubic_fourier_moments

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds

namespace construction_from_C

def signed_bit_length (L : ℕ) (n : ℤ) : ℕ :=
  if n = 0 then 0 else if 0 < n then Nat.log 2 n.natAbs + 1 else Nat.log 2 n.natAbs + L + 2

def dyadic_interval_condition (N : ℕ) (Q : Finset ℤ) : Prop :=
  Q ⊆ {0} ∨ ∃ j : ℕ, 2 ^ j ≤ N ∧ Q ⊆ Finset.Icc ((2 ^ j : ℕ) : ℤ) (2 * ((2 ^ j : ℕ) : ℤ))

theorem nat_log_two_bounds {n : ℤ} (hn : n ≠ 0) :
    2 ^ Nat.log 2 n.natAbs ≤ n.natAbs ∧ n.natAbs < 2 * 2 ^ Nat.log 2 n.natAbs := by
  have h0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hn
  refine ⟨Nat.pow_log_le_self 2 h0, ?_⟩
  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n.natAbs
  rw [pow_succ] at this
  omega

theorem signed_bit_length_bound {N : ℕ} {n : ℤ} (hn : n ∈ Finset.Icc (-(N : ℤ)) N) :
    signed_bit_length (Nat.log 2 N) n < 2 * Nat.log 2 N + 3 := by
  rw [Finset.mem_Icc] at hn
  have hle : Nat.log 2 n.natAbs ≤ Nat.log 2 N := Nat.log_mono_right (by omega)
  unfold signed_bit_length
  split_ifs <;> omega

theorem eq_or_neg_eq_property {N : ℕ} {Q : Finset ℤ} {k : ℕ} (hQ : Q ⊆ Finset.Icc (-(N : ℤ)) N)
    (hk : ∀ n ∈ Q, signed_bit_length (Nat.log 2 N) n = k) :
    dyadic_interval_condition N Q ∨ dyadic_interval_condition N (Q.image fun n => -n) := by
  rcases Q.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl (Or.inl (by simp [h]))
  have nonvanishing_log_representation : ∀ n ∈ Q, Nat.log 2 n.natAbs ≤ Nat.log 2 N := fun n hn =>
    Nat.log_mono_right (by have := Finset.mem_Icc.1 (hQ hn); omega)
  have h_alpha_coord_eq := Finset.mem_Icc.1 (hQ hx)
  by_cases hx0 : x = 0
  · refine Or.inl (Or.inl fun n hn => Finset.mem_singleton.2 ?_)
    have h1 := hk n hn
    have h2 := hk x hx
    unfold signed_bit_length at h1 h2
    split_ifs at h1 h2 <;> omega
  have hxb := nat_log_two_bounds hx0
  have h_power_eq : 2 ^ Nat.log 2 x.natAbs ≤ N := by omega
  have hl := nonvanishing_log_representation x hx
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · refine Or.inr (Or.inr ⟨Nat.log 2 x.natAbs, h_power_eq, fun m hm => ?_⟩)
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
    have h1 := hk n hn
    have h2 := hk x hx
    have hl' := nonvanishing_log_representation n hn
    have quadratic_form_real_part_nonnegativity : n < 0 ∧ Nat.log 2 n.natAbs = Nat.log 2 x.natAbs := by
      unfold signed_bit_length at h1 h2
      split_ifs at h1 h2 <;> omega
    have hnb := nat_log_two_bounds (by omega : n ≠ 0)
    rw [quadratic_form_real_part_nonnegativity.2] at hnb
    rw [Finset.mem_Icc]
    omega
  · refine Or.inl (Or.inr ⟨Nat.log 2 x.natAbs, h_power_eq, fun n hn => ?_⟩)
    have h1 := hk n hn
    have h2 := hk x hx
    have hl' := nonvanishing_log_representation n hn
    have quadratic_form_real_part_nonnegativity : 0 < n ∧ Nat.log 2 n.natAbs = Nat.log 2 x.natAbs := by
      unfold signed_bit_length at h1 h2
      split_ifs at h1 h2 <;> omega
    have hnb := nat_log_two_bounds (by omega : n ≠ 0)
    rw [quadratic_form_real_part_nonnegativity.2] at hnb
    rw [Finset.mem_Icc]
    omega

theorem growth_constant_lower_bound {C : ℝ → ℝ} (hC : cubic_count_subpolynomial C) {ε : ℝ} (hε : 0 < ε) : 1 ≤ C ε := by
  have h := hC ε hε 1 le_rfl 4 4
  norm_num at h
  have hpos : 1 ≤ pair_sum_count (Finset.Icc (1 : ℤ) 2) 4 4 := by
    unfold pair_sum_count
    exact Finset.card_pos.2 ⟨fun _ => 1, by simp [Fin.sum_univ_four]⟩
  exact le_trans (by exact_mod_cast hpos) h

theorem exponential_sum_bound_dyadic_interval_analysis {C : ℝ → ℝ} (hC : cubic_count_subpolynomial C) (hM : monotonicity_in_set_inclusion) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hN : 1 ≤ N) {Q : Finset ℤ} (hQ : dyadic_interval_condition N Q) (s c : ℤ) :
    (pair_sum_count Q s c : ℝ) ≤ max (C ε) 0 * (N : ℝ) ^ ε := by
  rcases hQ with h | ⟨j, hj, h⟩
  · have h1 : pair_sum_count Q s c ≤ 1 := by
      refine (hM _ _ s c h).trans ?_
      unfold pair_sum_count
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hN1 : 1 ≤ (N : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hN) hε.le
    calc (pair_sum_count Q s c : ℝ) ≤ 1 := by exact_mod_cast h1
      _ ≤ max (C ε) 0 * (N : ℝ) ^ ε :=
        one_le_mul_of_one_le_of_one_le ((growth_constant_lower_bound hC hε).trans (le_max_left _ _)) hN1
  · calc (pair_sum_count Q s c : ℝ) ≤ pair_sum_count (Finset.Icc ((2 ^ j : ℕ) : ℤ) (2 * ((2 ^ j : ℕ) : ℤ))) s c := by
          exact_mod_cast hM _ _ s c h
      _ ≤ C ε * ((2 ^ j : ℕ) : ℝ) ^ ε := hC ε hε _ Nat.one_le_two_pow s c
      _ ≤ max (C ε) 0 * ((2 ^ j : ℕ) : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ max (C ε) 0 * (N : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hj) hε.le)
          (le_max_right _ _)

theorem integral_eighth_power_bound {Q : Finset ℤ} {R : ℝ} (hE : uniform_eight_power_moment_bound) (hR : negation_symmetry_torus)
    (h : (∀ s c, (pair_sum_count Q s c : ℝ) ≤ R) ∨ ∀ s c, (pair_sum_count (Q.image fun n => -n) s c : ℝ) ≤ R)
    (a : ℤ → ℂ) : ∫ t, ‖fourier_sum_cubic Q a t‖ ^ 8 ≤ R * coefficient_energy Q a ^ 4 := by
  rcases h with h | h
  · exact hE Q a R h
  have hQ : (Q.image fun n : ℤ => -n).image (fun n => -n) = Q := by
    rw [Finset.image_image]
    simp
  have top_val_eq : coefficient_energy (Q.image fun n : ℤ => -n) (fun n => a (-n)) = coefficient_energy Q a := by
    unfold coefficient_energy
    rw [Finset.sum_image fun x _ y _ hxy => neg_inj.1 hxy]
    simp
  calc ∫ t, ‖fourier_sum_cubic Q a t‖ ^ 8
      = ∫ t, ‖fourier_sum_cubic ((Q.image fun n : ℤ => -n).image fun n => -n) a t‖ ^ 8 := by rw [hQ]
    _ = ∫ t, ‖fourier_sum_cubic (Q.image fun n : ℤ => -n) (fun n => a (-n)) t‖ ^ 8 := hR _ a
    _ ≤ R * coefficient_energy (Q.image fun n : ℤ => -n) (fun n => a (-n)) ^ 4 := hE _ _ R h
    _ = R * coefficient_energy Q a ^ 4 := by rw [top_val_eq]

theorem sum_fourth_power_inequality {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 4 ≤ (∑ i ∈ s, f i) ^ 4 := by
  calc ∑ i ∈ s, f i ^ 4 ≤ ∑ i ∈ s, f i * (∑ j ∈ s, f j) ^ 3 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := Finset.single_le_sum hf hi
        have h2 := hf i hi
        calc f i ^ 4 = f i * f i ^ 3 := by ring
          _ ≤ f i * (∑ j ∈ s, f j) ^ 3 := by gcongr
    _ = (∑ i ∈ s, f i) ^ 4 := by rw [← Finset.sum_mul]; ring

end construction_from_C

open construction_from_C in
theorem main_theorem_assembly_cubic_moment_bounds (hE : uniform_eight_power_moment_bound) (hS : partition_integral_eighth_power_bound) (hR : negation_symmetry_torus) (hM : monotonicity_in_set_inclusion)
    (hL : log_inequalities) : construction_from_C := by
  intro C hC ε hε N hN a
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨R, r_def⟩ : ∃ R, R = max (C (ε / 2)) 0 * (N : ℝ) ^ (ε / 2) := ⟨_, rfl⟩
  have r_nonneg : 0 ≤ R := r_def ▸ mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let P : Fin (2 * Nat.log 2 N + 3) → Finset ℤ := fun k =>
    (Finset.Icc (-(N : ℤ)) N).filter fun n => signed_bit_length (Nat.log 2 N) n = k
  have hsplit := hS (2 * Nat.log 2 N + 3) (Finset.Icc (-(N : ℤ)) N) P a
    (fun j k hjk => Finset.disjoint_filter.2 fun n _ h1 h2 => hjk (Fin.ext (h1.symm.trans h2)))
    (fun k => Finset.filter_subset _ _)
    (fun n hn => ⟨⟨signed_bit_length (Nat.log 2 N) n, signed_bit_length_bound hn⟩, Finset.mem_filter.2 ⟨hn, rfl⟩⟩)
  have h_claim : ∀ k, ∫ t, ‖fourier_sum_cubic (P k) a t‖ ^ 8 ≤ R * coefficient_energy (P k) a ^ 4 := by
    intro k
    refine integral_eighth_power_bound hE hR ?_ a
    rw [r_def]
    rcases eq_or_neg_eq_property (Q := P k) (k := k) (Finset.filter_subset _ _)
      (fun n hn => (Finset.mem_filter.1 hn).2) with h | h
    · exact Or.inl (exponential_sum_bound_dyadic_interval_analysis hC hM hε2 hN h)
    · exact Or.inr (exponential_sum_bound_dyadic_interval_analysis hC hM hε2 hN h)
  have top_val_eq : ∑ k, coefficient_energy (P k) a = coefficient_energy (Finset.Icc (-(N : ℤ)) N) a :=
    (Fin.sum_univ_eq_sum_range (fun k => ∑ n ∈ (Finset.Icc (-(N : ℤ)) N).filter
      (fun n => signed_bit_length (Nat.log 2 N) n = k), ‖a n‖ ^ 2) _).trans
      (Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_range.2 (signed_bit_length_bound hn)) _)
  have h_house_bound : ∑ k, coefficient_energy (P k) a ^ 4 ≤ coefficient_energy (Finset.Icc (-(N : ℤ)) N) a ^ 4 := by
    rw [← top_val_eq]
    exact sum_fourth_power_inequality _ _ fun k _ => Finset.sum_nonneg fun n _ => by positivity
  have nonvanishing_log_representation := hL (ε / 2) hε2 N hN
  have hconst : 14 / (ε / 2 * Real.log 2) = 28 / (ε * Real.log 2) := by
    rw [div_mul_eq_mul_div, div_div_eq_mul_div]
    ring
  rw [hconst] at nonvanishing_log_representation
  have hNe : (N : ℝ) ^ ε = (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add (by exact_mod_cast hN : (0 : ℝ) < N), add_halves]
  calc ∫ t, ‖fourier_sum_cubic (Finset.Icc (-(N : ℤ)) N) a t‖ ^ 8
      ≤ ((2 * Nat.log 2 N + 3 : ℕ) : ℝ) ^ 7 * ∑ k, ∫ t, ‖fourier_sum_cubic (P k) a t‖ ^ 8 := hsplit
    _ ≤ ((2 * Nat.log 2 N + 3 : ℕ) : ℝ) ^ 7 * ∑ k, R * coefficient_energy (P k) a ^ 4 := by
        gcongr with k
        exact h_claim k
    _ = ((2 * Nat.log 2 N + 3 : ℕ) : ℝ) ^ 7 * (R * ∑ k, coefficient_energy (P k) a ^ 4) := by
        simp only [Finset.mul_sum]
    _ ≤ ((2 * Nat.log 2 N + 3 : ℕ) : ℝ) ^ 7 * (R * coefficient_energy (Finset.Icc (-(N : ℤ)) N) a ^ 4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_house_bound r_nonneg) (by positivity)
    _ ≤ (28 / (ε * Real.log 2) + 3) ^ 7 * (N : ℝ) ^ (ε / 2) * (R * coefficient_energy (Finset.Icc (-(N : ℤ)) N) a ^ 4) :=
        mul_le_mul_of_nonneg_right nonvanishing_log_representation (mul_nonneg r_nonneg (by positivity))
    _ = (28 / (ε * Real.log 2) + 3) ^ 7 * max (C (ε / 2)) 0 * (N : ℝ) ^ ε *
          coefficient_energy (Finset.Icc (-(N : ℤ)) N) a ^ 4 := by
        rw [hNe, r_def]
        ring

end bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds
