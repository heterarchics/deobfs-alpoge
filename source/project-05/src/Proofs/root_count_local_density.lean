module

public import Proofs.squarefree_bezout_resultant

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open Polynomial Finset Real

private theorem root_count_bound_local_density_root_counting (f : ℤ[X]) (hf : f ≠ 0) (r J : ℕ)
    (hr : f.natDegree ≤ r) (E : Finset ℤ)
    (hE : ∀ m ∈ E, ∃ i < J, f.eval (m + (i : ℤ)) = 0) : #E ≤ r * J := by
  classical
  calc #E ≤ #((f.roots.toFinset ×ˢ range J).image (fun q => q.1 - (q.2 : ℤ))) := by
        apply card_le_card
        intro m hm
        obtain ⟨i, hi, h0⟩ := hE m hm
        rw [mem_image]
        refine ⟨(m + i, i), ?_, by ring⟩
        rw [mem_product, Multiset.mem_toFinset, mem_roots hf, mem_range]
        exact ⟨h0, hi⟩
    _ ≤ #(f.roots.toFinset ×ˢ range J) := card_image_le
    _ = #f.roots.toFinset * J := by rw [card_product, card_range]
    _ ≤ r * J := by
        gcongr
        exact (Multiset.toFinset_card_le _).trans ((card_roots' f).trans hr)

private theorem power_inequality_real {N X e : ℝ} (hN : 0 ≤ N) (k : ℕ) (hk : k ≠ 0)
    (he : e = 1 / (k : ℝ)) (h : N ^ k ≤ X) : N ≤ X ^ e := by
  calc N = (N ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hN hk).symm
    _ ≤ X ^ e := by
        rw [he, one_div]
        exact Real.rpow_le_rpow (pow_nonneg hN k) h (by positivity)

theorem interval_squarefree_consequence_local_density_root_counting_2 : interval_squarefree_consequence_local_density_root_counting_3 := by
  classical
  intro C h_card_bound_6 h_approximation_3 h_intro_vars r A a b z hz X hX f u v D t₀ H hf total_coeff_degree h_deg h_bezout ht₀ w_height_bound hH
  have hT := hX
  simp only [composite_exponential_bound] at hT
  push_cast at hT
  set j₀ : ℕ := cubic_r_A_a_bound r A a with j_bound
  set J : ℕ := scaled_cubic_bound r A a b with def_j_eq
  set η : ℝ := 1 / ((a : ℝ) + 1) with eta_def_2
  set B : ℝ := (b : ℝ) + 1 with b_def
  have hB : 0 < B := by positivity
  have h_pos_2 : (0 : ℝ) < J := by
    have : 0 < J := by rw [def_j_eq, scaled_cubic_bound]; omega
    exact_mod_cast this
  have h_exponential_bound_nonneg : (0 : ℝ) ≤ (exponential_C_bound C r a J : ℝ) := Nat.cast_nonneg _
  have z_nonneg : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg _
  have h_weight_nonneg : (0 : ℝ) ≤ 6 * B * ((j₀ : ℝ) + r * J) := by positivity
  have h_phi_pow : (0 : ℝ) ≤ (z : ℝ) ^ (2 * (a + 1)) := pow_nonneg z_nonneg _
  have h_poly_eval_3 : (0 : ℝ) ≤ (6 * B * ((j₀ : ℝ) + r * J)) ^ (a + 1) := pow_nonneg h_weight_nonneg _
  have quadratic_form_bound_by_rank : (exponential_C_bound C r a J : ℝ) ≤ X := by linarith
  have hJX : (J : ℝ) ≤ X := by linarith
  have h_z_pow_le_x : (z : ℝ) ^ (2 * (a + 1)) ≤ X := by linarith
  have as_ideal_in_x : (6 * B * ((j₀ : ℝ) + r * J)) ^ (a + 1) ≤ X := by linarith
  have h_log_height_nonneg_4 : 0 < X := by linarith
  have h_nonneg_h : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have h_weight_eq_2 : (z : ℝ) ≤ X ^ (η / 2) :=
    power_inequality_real z_nonneg (2 * (a + 1)) (by omega)
      (by rw [eta_def_2, div_div]; push_cast; congr 1; ring) h_z_pow_le_x
  have h_j_single : 6 * B * ((j₀ : ℝ) + r * J) ≤ X ^ η :=
    power_inequality_real h_weight_nonneg (a + 1) (by omega) (by rw [eta_def_2]; push_cast; ring) as_ideal_in_x
  have h_coord : 18 * ((r : ℝ) + 1) * B ≤ z := by
    have : ((linear_r_b_bound r b : ℕ) : ℝ) ≤ z := by exact_mod_cast hz
    simp only [linear_r_b_bound] at this
    push_cast at this
    linarith
  have coordinate_satisfies_H : 1 ≤ z := by
    have : 0 < linear_r_b_bound r b := by rw [linear_r_b_bound]; positivity
    omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos coordinate_satisfies_H
  have h3 : 6 * B * (j₀ : ℝ) ≤ J := by
    have : ((scaled_cubic_bound r A a b : ℕ) : ℝ) = 6 * j₀ * B + 1 := by
      rw [scaled_cubic_bound, b_def]; push_cast; ring
    rw [def_j_eq, this]
    linarith
  have h_pow_bound_7 : ∀ p : ℕ, H < p * z → X ^ (η / 2) < p := by
    intro p hp
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← rpow_add h_log_height_nonneg_4]; ring_nf
    have hpz : (H : ℝ) < p * z := by exact_mod_cast hp
    by_contra hle
    push Not at hle
    have : (p : ℝ) * z ≤ X ^ (η / 2) * X ^ (η / 2) :=
      mul_le_mul hle h_weight_eq_2 (by positivity) (by positivity)
    linarith
  set S : Finset ℤ := {m ∈ Ioc t₀ (t₀ + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ H < p * z ∧
    ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} with h_s_def_3
  have h1 := h_card_bound_6 f u v D h_bezout t₀ H z coordinate_satisfies_H
  have term_njraxz : #{m ∈ Ioc (t₀ - ((J * 1 : ℕ) : ℤ)) (t₀ + (H : ℤ)) |
      j₀ < #{i ∈ range J | m + ((i * 1 : ℕ) : ℤ) ∈ S}} ≤ r * J := by
    apply root_count_bound_local_density_root_counting f hf r J total_coeff_degree
    intro m hm
    rw [mem_filter] at hm
    by_contra hno
    push Not at hno
    obtain ⟨hlo, hhi⟩ := mem_Ioc.1 hm.1
    have h_log_ratio : (((t₀ - ((J * 1 : ℕ) : ℤ) : ℤ)) : ℝ) < m := by exact_mod_cast hlo
    have log_ratio_bound_snd : (m : ℝ) ≤ ((t₀ + (H : ℤ) : ℤ) : ℝ) := by exact_mod_cast hhi
    push_cast [mul_one] at h_log_ratio log_ratio_bound_snd
    have habs : |(m : ℝ)| ≤ 2 * X := by rw [abs_le]; constructor <;> linarith
    have h_factorization_7 := h_intro_vars r A a J X quadratic_form_bound_by_rank f u v D m hf total_coeff_degree h_deg h_bezout habs hno
    refine absurd (lt_of_lt_of_le hm.2
      ((card_le_card_of_injOn (fun i : ℕ => (i : ℤ)) ?_ ?_).trans h_factorization_7)) (lt_irrefl _)
    · intro i hi
      simp only [mem_coe, mem_filter, mem_range, mul_one] at hi
      obtain ⟨h_not_mem, hiS⟩ := hi
      rw [h_s_def_3, mem_filter] at hiS
      obtain ⟨-, p, hp, -, hHp, h_dvd_discr, hp2⟩ := hiS
      simp only [mem_coe, mem_filter]
      exact ⟨by simpa using h_not_mem, p, hp, h_pow_bound_7 p hHp, h_dvd_discr, hp2⟩
    · intro i _ j _ hij
      exact Nat.cast_injective hij
  have h_reindex := h_approximation_3 S t₀ H 1 J j₀ Nat.one_pos (filter_subset _ _)
  have hS' : J * #S ≤ j₀ * (H + J * 1) + J * (r * J) :=
    h_reindex.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ term_njraxz) _)
  have hSR : (J : ℝ) * #S ≤ j₀ * (H + J) + J * (r * J) := by
    have := (Nat.cast_le (α := ℝ)).2 hS'
    push_cast [mul_one] at this
    linarith
  have h_s_le_bound : (#S : ℝ) * (3 * B) ≤ H := by
    have hk : (J : ℝ) * (#S * (3 * B)) ≤ J * H := by
      linarith [mul_le_mul_of_nonneg_right h3 h_nonneg_h, mul_le_mul_of_nonneg_left (h_j_single.trans hH)
        h_pos_2.le, mul_le_mul_of_nonneg_left hSR (by positivity : (0 : ℝ) ≤ 6 * B)]
    exact le_of_mul_le_mul_left hk h_pos_2
  set M : Finset ℤ := {m ∈ Ioc t₀ (t₀ + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧
    ¬ (p : ℤ) ∣ D ∧ (p : ℤ) ^ 2 ∣ f.eval m} with matrix_def_proof
  have hmid : (#M : ℝ) * (6 * B) ≤ H := by
    have h_convolution_2 : (#M : ℝ) * z ≤ 3 * f.natDegree * H := (le_div_iff₀ hzpos).1 h1
    have hd : (f.natDegree : ℝ) ≤ r + 1 := by
      have : (f.natDegree : ℝ) ≤ r := by exact_mod_cast total_coeff_degree
      linarith
    have hk : ((r : ℝ) + 1) * (#M * (6 * B)) ≤ ((r : ℝ) + 1) * H := by
      linarith [mul_le_mul_of_nonneg_left h_coord (Nat.cast_nonneg (α := ℝ) #M),
        mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 3 * H)]
    exact le_of_mul_le_mul_left hk (by positivity)
  have hsub : {m ∈ Ioc t₀ (t₀ + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧
      ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} ⊆ M ∪ S := by
    intro m hm
    rw [mem_filter] at hm
    obtain ⟨h_def_4, p, hp, h_z_pow_eq, h_dvd_discr, hp2⟩ := hm
    rw [mem_union]
    by_cases hpz : p * z ≤ H
    · left
      rw [matrix_def_proof, mem_filter]
      exact ⟨h_def_4, p, hp, h_z_pow_eq, hpz, fun h => h_dvd_discr (dvd_mul_of_dvd_left h _), hp2⟩
    · right
      rw [h_s_def_3, mem_filter]
      exact ⟨h_def_4, p, hp, h_z_pow_eq, not_le.1 hpz, h_dvd_discr, hp2⟩
  have hc := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub).trans (card_union_le _ _))
  push_cast at hc
  rw [le_div_iff₀ hB]
  linarith [mul_le_mul_of_nonneg_right hc hB.le]

end valuation_height_bounds_4.residue_field_derivations
