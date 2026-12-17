module
public import Proofs.density_bound_content_one

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open Polynomial Finset Filter Real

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

theorem univariate_density_main_result : main_theorem_univariate_density := by
  classical
  intro h_card_bound_6 h_approximation_3 h_intro_vars r A η δ hη hδ
  obtain ⟨j₀, sieve_bound⟩ := h_intro_vars r A η hη
  set J : ℕ := ⌈3 * (j₀ : ℝ) / δ⌉₊ + 1 with def_j_eq
  refine ⟨⌈9 * (r : ℝ) / δ⌉₊ + 1, fun z hz => ?_⟩
  obtain ⟨X₁, hX₁⟩ := sieve_bound J
  have coordinate_satisfies_H : 1 ≤ z := le_trans (Nat.le_add_left _ _) hz
  have hzpos : (0 : ℝ) < z := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos coordinate_satisfies_H
  have h_pos_2 : (0 : ℝ) < J := by rw [def_j_eq]; positivity
  have hJ1 : (1 : ℝ) ≤ J := by
    rw [def_j_eq]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈3 * (j₀ : ℝ) / δ⌉₊]
  have h_sub_ne_zero : 9 * (r : ℝ) ≤ z * δ := by
    have hc : ⌈9 * (r : ℝ) / δ⌉₊ ≤ z := by omega
    exact (div_le_iff₀ hδ).1 ((Nat.le_ceil _).trans (by exact_mod_cast hc))
  have h3 : 3 * (j₀ : ℝ) ≤ J * δ := by
    refine (div_le_iff₀ hδ).1 ((Nat.le_ceil _).trans ?_)
    rw [def_j_eq]; push_cast; linarith
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ X in atTop, X₁ ≤ X ∧ (J : ℝ) ≤ X ∧ (z : ℝ) ≤ X ^ (η / 2) ∧
      (j₀ : ℝ) + r * J ≤ δ * X ^ η / 3 := by
    refine (eventually_ge_atTop X₁).and ((eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _).and ?_))
    filter_upwards [(tendsto_rpow_atTop hη).eventually_ge_atTop (3 * ((j₀ : ℝ) + r * J) / δ)]
      with X hX
    rw [div_le_iff₀ hδ] at hX
    linarith
  obtain ⟨X₀, h_x_nonneg⟩ := eventually_atTop.1 homogeneous_form_eval_diophantine_approximation_main_2
  refine ⟨X₀, fun X hX f u v D a H hf total_coeff_degree h_deg h_bezout ha hom_component_ne_zero hH => ?_⟩
  obtain ⟨witness_exists_4, term_paqerl, h_weight_eq_2, h_j_single⟩ := h_x_nonneg X hX
  have h_log_height_nonneg_4 : 0 < X := by linarith
  have h_nonneg_h : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have h_pow_bound_7 : ∀ p : ℕ, H < p * z → X ^ (η / 2) < p := by
    intro p hp
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← rpow_add h_log_height_nonneg_4]; ring_nf
    have hpz : (H : ℝ) < p * z := by exact_mod_cast hp
    by_contra hle
    push Not at hle
    have : (p : ℝ) * z ≤ X ^ (η / 2) * X ^ (η / 2) :=
      mul_le_mul hle h_weight_eq_2 (by positivity) (by positivity)
    linarith
  set S : Finset ℤ := {m ∈ Ioc a (a + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ H < p * z ∧
    ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} with h_s_def_3
  have h1 := h_card_bound_6 f u v D h_bezout a H z coordinate_satisfies_H
  have term_njraxz : #{m ∈ Ioc (a - ((J * 1 : ℕ) : ℤ)) (a + (H : ℤ)) |
      j₀ < #{i ∈ range J | m + ((i * 1 : ℕ) : ℤ) ∈ S}} ≤ r * J := by
    apply root_count_bound_local_density_root_counting f hf r J total_coeff_degree
    intro m hm
    rw [mem_filter] at hm
    by_contra hno
    push Not at hno
    obtain ⟨hlo, hhi⟩ := mem_Ioc.1 hm.1
    have h_log_ratio : (((a - ((J * 1 : ℕ) : ℤ) : ℤ)) : ℝ) < m := by exact_mod_cast hlo
    have log_ratio_bound_snd : (m : ℝ) ≤ ((a + (H : ℤ) : ℤ) : ℝ) := by exact_mod_cast hhi
    push_cast [mul_one] at h_log_ratio log_ratio_bound_snd
    have habs : |(m : ℝ)| ≤ 2 * X := by rw [abs_le]; constructor <;> linarith
    have h_factorization_7 := hX₁ X witness_exists_4 f u v D m hf total_coeff_degree h_deg h_bezout habs hno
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
  have h_reindex := h_approximation_3 S a H 1 J j₀ Nat.one_pos (filter_subset _ _)
  have hS' : J * #S ≤ j₀ * (H + J * 1) + J * (r * J) :=
    h_reindex.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ term_njraxz) _)
  have hSR : (J : ℝ) * #S ≤ j₀ * (H + J) + J * (r * J) := by
    have := (Nat.cast_le (α := ℝ)).2 hS'
    push_cast [mul_one] at this
    linarith
  have h_s_le_bound : (#S : ℝ) ≤ 2 * δ * H / 3 := by
    have hk : (J : ℝ) * #S ≤ J * (2 * δ * H / 3) := by
      nlinarith [mul_le_mul_of_nonneg_right h3 h_nonneg_h, mul_le_mul_of_nonneg_left h_j_single h_pos_2.le,
        mul_le_mul_of_nonneg_left hH (mul_nonneg hδ.le h_pos_2.le)]
    exact le_of_mul_le_mul_left hk h_pos_2
  have hmid : 3 * (f.natDegree : ℝ) * H / z ≤ δ * H / 3 := by
    rw [div_le_div_iff₀ hzpos (by norm_num)]
    have hd : (f.natDegree : ℝ) ≤ r := by exact_mod_cast total_coeff_degree
    nlinarith [mul_le_mul_of_nonneg_right hd h_nonneg_h, mul_le_mul_of_nonneg_right h_sub_ne_zero h_nonneg_h]
  have hsub : {m ∈ Ioc a (a + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧
      ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} ⊆
      {m ∈ Ioc a (a + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧ ¬ (p : ℤ) ∣ D ∧
        (p : ℤ) ^ 2 ∣ f.eval m} ∪ S := by
    intro m hm
    rw [mem_filter] at hm
    obtain ⟨h_def_4, p, hp, h_z_pow_eq, h_dvd_discr, hp2⟩ := hm
    rw [mem_union]
    by_cases hpz : p * z ≤ H
    · left
      rw [mem_filter]
      exact ⟨h_def_4, p, hp, h_z_pow_eq, hpz, fun h => h_dvd_discr (dvd_mul_of_dvd_left h _), hp2⟩
    · right
      rw [h_s_def_3, mem_filter]
      exact ⟨h_def_4, p, hp, h_z_pow_eq, not_le.1 hpz, h_dvd_discr, hp2⟩
  have hc := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub).trans (card_union_le _ _))
  push_cast at hc
  exact hc.trans (by linarith)

end valuation_height_bounds_4
