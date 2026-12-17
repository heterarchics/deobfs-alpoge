module
public import Proofs.height_valuation_conjectures
public import Proofs.valuation_log_multiplicativity
public import Proofs.valuation_inverse_negation
public import Proofs.ultrametric_valuation_ineq

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_bound_conjectures

open NumberField IsDedekindDomain bounded_height_framework.height_valuation_decomposition

private theorem height_one_valuation_of_one_is_zero {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L)) :
    valuation_log_at v (1 : L) = 0 := by
  simp [valuation_log_at]

private theorem height_one_valuation_of_product {L ι : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L))
    (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ≠ 0) :
    valuation_log_at v (∏ i ∈ s, f i) = ∑ i ∈ s, valuation_log_at v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [height_one_valuation_of_one_is_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      valuation_log_index_multiplicative_height_valuation_decomposition L v _ _ (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem height_one_spectrum_power_mul {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L)) {z : L}
    (hz : z ≠ 0) (n : ℕ) : valuation_log_at v (z ^ n) = n * valuation_log_at v z := by
  induction n with
  | zero => simp [height_one_valuation_of_one_is_zero]
  | succ n ih =>
    rw [pow_succ, valuation_log_index_multiplicative_height_valuation_decomposition L v _ _ (pow_ne_zero n hz) hz, ih]
    push_cast
    ring

private theorem sum_pairwise_adds_twice_total {k : ℕ} (g : Fin (k + 2) → ℤ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2), (g p.1 + g p.2) =
      ((k : ℤ) + 1) * ∑ a, g a := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hsplit : ∀ a b : Fin (k + 2), (if a < b then g a + g b else 0) =
      (if a < b then g a else 0) + (if a < b then g b else 0) := by
    intro a b
    split_ifs <;> simp
  simp only [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => if a < b then g b else 0), ← Finset.sum_add_distrib]
  have existence_special_eigenvector : ∀ a : Fin (k + 2), ∑ b, ((if a < b then g a else 0) + (if b < a then g a else 0)) =
      ((k : ℤ) + 1) * g a := by
    intro a
    have h1 : ∀ b : Fin (k + 2), (if a < b then g a else 0) + (if b < a then g a else 0) =
        if b ≠ a then g a else 0 := by
      intro b
      rcases lt_trichotomy a b with h | h | h
      · simp [h, ne_of_gt h, not_lt_of_gt h]
      · simp [h]
      · simp [h, ne_of_lt h, not_lt_of_gt h]
    simp only [h1]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    simp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, existence_special_eigenvector]

private theorem div_gcd_dvd_of_dvd_mul {N r n : ℕ} (hr : 0 < r) (h : N ∣ r * n) : N / Nat.gcd N r ∣ n := by
  have hg : 0 < Nat.gcd N r := Nat.gcd_pos_of_pos_right N hr
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  refine hcop.dvd_of_dvd_mul_left ?_
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right N r), ← mul_assoc, mul_comm (Nat.gcd N r),
    Nat.div_mul_cancel (Nat.gcd_dvd_left N r), hc]

private theorem binomial_two_identities (k : ℕ) :
    2 * ((k + 2).choose 2 : ℤ) = (k + 2) * (k + 1) ∧
      ((k + 3).choose 2 : ℤ) = (k + 2).choose 2 + (k + 2) := by
  have h1 : ∀ n : ℕ, 2 * (n + 1).choose 2 = (n + 1) * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right, mul_add, ih]
      ring
  have h2 : (k + 3).choose 2 = (k + 2).choose 1 + (k + 2).choose 2 := Nat.choose_succ_succ' (k + 2) 1
  rw [Nat.choose_one_right] at h2
  constructor
  · have := h1 (k + 1)
    have h3 : ((2 * (k + 2).choose 2 : ℕ) : ℤ) = ((k + 2) * (k + 1) : ℕ) := by exact_mod_cast this
    push_cast at h3
    exact h3
  · rw [h2]
    push_cast
    ring

theorem main_result_11 : local_valuation_inequality_conjecture := by
  intro L _ _ N k ρ x x₀ z v hnorm hx hx₀ hz ht_result h_extra_45 third_component_3 m hm
  have hinj : Function.Injective (cons_zero_extend ρ) := hnorm.2
  have hd : ∀ a, x - cons_zero_extend ρ a ≠ 0 := fun a => Finset.prod_ne_zero_iff.mp hx a (Finset.mem_univ a)
  have hd₀ : ∀ a, x₀ - cons_zero_extend ρ a ≠ 0 := fun a => Finset.prod_ne_zero_iff.mp hx₀ a (Finset.mem_univ a)
  have h_finrank_bound : ∀ a b, a ≠ b → valuation_log_at v (cons_zero_extend ρ a - cons_zero_extend ρ b) = 0 := by
    intro a b hab
    by_contra h
    exact ht_result ⟨a, b, hab, h⟩
  have local_deficiency_zero : ∀ a, valuation_log_at v (x₀ - cons_zero_extend ρ a) = 0 := by
    intro a
    by_contra h
    exact h_extra_45 ⟨a, h⟩
  obtain ⟨a₁, ha₁⟩ := third_component_3
  set o : Fin (k + 2) → ℤ := fun a => valuation_log_at v (x - cons_zero_extend ρ a) with ho
  have exists_orthogonal_nilpotent_element : ∀ a b, a ≠ b → min (o a) (o b) ≤ 0 ∧ (o a ≠ o b → min (o a) (o b) = 0) := by
    intro a b hab
    have hsub : (x - cons_zero_extend ρ a) - (x - cons_zero_extend ρ b) = cons_zero_extend ρ b - cons_zero_extend ρ a := by ring
    have kernel_nonzero : x - cons_zero_extend ρ a ≠ x - cons_zero_extend ρ b := fun h => hab (hinj (by linear_combination -h))
    have h := valuation_satisfies_ultrametric_inequality L v _ _ (hd a) (hd b) kernel_nonzero
    rw [hsub, h_finrank_bound b a hab.symm] at h
    exact ⟨h.1, fun h' => (h.2 h').symm⟩
  have h_lift_preserves_pair : ∀ a b, a ≠ b → (x - cons_zero_extend ρ a)⁻¹ - (x - cons_zero_extend ρ b)⁻¹ ≠ 0 ∧
      valuation_log_at v ((x - cons_zero_extend ρ a)⁻¹ - (x - cons_zero_extend ρ b)⁻¹) = -(o a + o b) := by
    intro a b hab
    have hab' : cons_zero_extend ρ a - cons_zero_extend ρ b ≠ 0 := sub_ne_zero.mpr (hinj.ne hab)
    have heq : (x - cons_zero_extend ρ a)⁻¹ - (x - cons_zero_extend ρ b)⁻¹ =
        (cons_zero_extend ρ a - cons_zero_extend ρ b) * ((x - cons_zero_extend ρ a)⁻¹ * (x - cons_zero_extend ρ b)⁻¹) := by
      field_simp [hd a, hd b]
      ring
    have hi : (x - cons_zero_extend ρ a)⁻¹ * (x - cons_zero_extend ρ b)⁻¹ ≠ 0 :=
      mul_ne_zero (inv_ne_zero (hd a)) (inv_ne_zero (hd b))
    rw [heq]
    refine ⟨mul_ne_zero hab' hi, ?_⟩
    rw [valuation_log_index_multiplicative_height_valuation_decomposition L v _ _ hab' hi, valuation_log_index_multiplicative_height_valuation_decomposition L v _ _ (inv_ne_zero (hd a)) (inv_ne_zero (hd b)),
      valuation_of_inverse_is_negation L v, valuation_of_inverse_is_negation L v, h_finrank_bound a b hab]
    ring
  have hQ : valuation_log_at v (vandermonde_like_product ρ x) = -((k + 2 : ℤ) * ∑ a, o a) := by
    have h1 : ∀ a ∈ (Finset.univ : Finset (Fin (k + 2))), (x - cons_zero_extend ρ a)⁻¹ ≠ 0 :=
      fun a _ => inv_ne_zero (hd a)
    have h2 : ∀ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2),
        (x - cons_zero_extend ρ p.1)⁻¹ - (x - cons_zero_extend ρ p.2)⁻¹ ≠ 0 :=
      fun p hp => (h_lift_preserves_pair p.1 p.2 (Finset.mem_filter.mp hp).2.ne).1
    have h3 : ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2),
        valuation_log_at v ((x - cons_zero_extend ρ p.1)⁻¹ - (x - cons_zero_extend ρ p.2)⁻¹) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2), -(o p.1 + o p.2) :=
      Finset.sum_congr rfl fun p hp => (h_lift_preserves_pair p.1 p.2 (Finset.mem_filter.mp hp).2.ne).2
    unfold vandermonde_like_product
    rw [valuation_log_index_multiplicative_height_valuation_decomposition L v _ _ (Finset.prod_ne_zero_iff.mpr h1) (Finset.prod_ne_zero_iff.mpr h2),
      height_one_valuation_of_product v _ _ h1, height_one_valuation_of_product v _ _ h2, h3]
    simp only [valuation_of_inverse_is_negation L v, Finset.sum_neg_distrib]
    rw [sum_pairwise_adds_twice_total o]
    ring
  have hS : (N : ℤ) ∣ ∑ a, o a := by
    have hf₀ : valuation_log_at v (prod_x_minus_elements ρ x₀) = 0 := by
      unfold prod_x_minus_elements
      rw [height_one_valuation_of_product v _ _ fun a _ => hd₀ a]
      simp [local_deficiency_zero]
    have hf : valuation_log_at v (prod_x_minus_elements ρ x) = ∑ a, o a := by
      unfold prod_x_minus_elements
      rw [height_one_valuation_of_product v _ _ fun a _ => hd a]
    have h_kappa_in_set : z ^ N ≠ 0 := left_ne_zero_of_mul (hz ▸ hx)
    rw [← hf, ← hz, valuation_log_index_multiplicative_height_valuation_decomposition L v _ _ h_kappa_in_set hx₀, hf₀, add_zero]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp [height_one_valuation_of_one_is_zero]
    · rw [height_one_spectrum_power_mul v (fun h => h_kappa_in_set (by rw [h, zero_pow hN.ne'])) N]
      exact Dvd.intro _ rfl
  obtain ⟨norm_inv_two_complex_le_one, hE⟩ := binomial_two_identities k
  have hc0 : (0 : ℤ) ≤ ((k + 2).choose 2 : ℕ) := by positivity
  have hm' : ∀ a, m ≤ -o a := fun a => (hm a).trans_eq (valuation_of_inverse_is_negation L v _)
  rw [hQ, Nat.cast_mul, hE]
  set μ := N / Nat.gcd N (k + 2) with hμ
  set c : ℤ := (((k + 2).choose 2 : ℕ) : ℤ)
  by_cases hneg : ∃ a₂, o a₂ < 0
  ·
    obtain ⟨a₂, ha₂⟩ := hneg
    have cubic_diophantine_bound_for_helper_fn : ∀ b, o b = o a₂ := by
      intro b
      by_cases hb : b = a₂
      · rw [hb]
      · by_contra kernel_nonzero
        have h := (exists_orthogonal_nilpotent_element b a₂ hb).2 kernel_nonzero
        have : min (o b) (o a₂) ≤ o a₂ := min_le_right _ _
        omega
    have hsum : ∑ a, o a = (k + 2) * o a₂ := by
      rw [Finset.sum_congr rfl fun b _ => cubic_diophantine_bound_for_helper_fn b, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [hsum] at hS ⊢
    have hdvd : N ∣ (k + 2) * (o a₂).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hS
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    have hμt : μ ≤ (o a₂).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr ha₂.ne) (div_gcd_dvd_of_dvd_mul (by omega) hdvd)
    have h_mu_neg : (μ : ℤ) ≤ -o a₂ := by omega
    have h1 : (μ : ℤ) * c ≤ -o a₂ * c := mul_le_mul_of_nonneg_right h_mu_neg hc0
    have h2 : (c + (k + 2)) * m ≤ (c + (k + 2)) * -o a₂ :=
      mul_le_mul_of_nonneg_left (hm' a₂) (by positivity)
    nlinarith
  ·
    push Not at hneg
    have hu : 0 < o a₁ := lt_of_le_of_ne (hneg a₁) (Ne.symm ha₁)
    have term_rxamkb : ∀ b, b ≠ a₁ → o b = 0 := by
      intro b hb
      have h := (exists_orthogonal_nilpotent_element b a₁ hb).1
      have := hneg b
      omega
    have hsum : ∑ a, o a = o a₁ :=
      Finset.sum_eq_single a₁ (fun b _ hb => term_rxamkb b hb) (fun h => absurd (Finset.mem_univ a₁) h)
    rw [hsum] at hS ⊢
    have h_measure_univ_ne_zero : (μ : ℤ) ≤ o a₁ := by
      rcases Nat.eq_zero_or_pos N with hN | hN
      · simp [hμ, hN]
        omega
      · have h_nu_in_lattice : (N : ℤ) ≤ o a₁ := Int.le_of_dvd hu hS
        have : μ ≤ N := Nat.div_le_self _ _
        omega
    have h1 : (μ : ℤ) * c ≤ o a₁ * c := mul_le_mul_of_nonneg_right h_measure_univ_ne_zero hc0
    have h2 : (c + (k + 2)) * m ≤ (c + (k + 2)) * -o a₁ :=
      mul_le_mul_of_nonneg_left (hm' a₁) (by positivity)
    nlinarith

end bounded_height_framework.height_bound_conjectures
