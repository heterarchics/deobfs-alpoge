module

public import Proofs.finite_probability_entropy

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.holomorphic_function
variable {Ω α β : Type*} [Fintype Ω]

private theorem prob_positive_if_holds {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < probability_x p := by
  classical
  exact div_pos (by exact_mod_cast Finset.card_pos.2 ⟨ω, by simp [h]⟩)
    (by exact_mod_cast Fintype.card_pos_iff.2 ⟨ω⟩)

private theorem comp_integral_value (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, probability_x (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := s) (fun ω _ => hs ω), Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.1 hω).2]]
  simp [probability_x, div_mul_eq_mul_div]

private theorem prob_sums_to_one [Nonempty Ω] (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, probability_x (fun ω => Y ω = a) = 1 := by
  simpa [Fintype.card_ne_zero] using (comp_integral_value Y (fun _ => (1 : ℝ)) hs).symm

private theorem a_log_X_bound {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p → 0 < q) :
    p * (Real.log q - Real.log p) ≤ q - p ∧ (p * (Real.log q - Real.log p) = q - p → p = q) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [hq]
  have hq := h hp
  have e : p * (q / p - 1) = q - p := by field_simp
  rw [← Real.log_div hq.ne' hp.ne']
  refine ⟨(mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hp.le).trans_eq e,
    fun he => by_contra fun hpq => ?_⟩
  have := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (by positivity)
    fun h1 => hpq ((div_eq_one_iff_eq hp.ne').1 h1).symm) hp
  linarith

theorem entropy_minimization_uniqueness [Nonempty Ω] (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω))
    (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a = 1)
    (e : H Y = (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω) :
    ∀ a ∈ s, probability_x (fun ω => Y ω = a) = q a := by
  rw [entropy_as_expected_log_probability, comp_integral_value Y (fun a => -Real.log (probability_x fun ω => Y ω = a)) hs,
    comp_integral_value Y (fun a => -Real.log (q a)) hs] at e
  have hpos : ∀ a, 0 < probability_x (fun ω => Y ω = a) → 0 < q a := fun a ha => by
    obtain ⟨ω, rfl⟩ : ∃ ω, Y ω = a := by
      by_contra! kernel_nonzero
      exact ha.ne' (by simp [probability_x, kernel_nonzero])
    exact hq ω
  have hm := fun a ha => a_log_X_bound (density_nonneg_equidistribution_zeta_properties_3 fun ω => Y ω = a) (h0 a ha) (hpos a)
  by_contra! ⟨a, ha, kernel_nonzero⟩
  have := Finset.sum_lt_sum (fun a ha => (hm a ha).1)
    ⟨a, ha, (hm a ha).1.lt_of_ne (mt (hm a ha).2 kernel_nonzero)⟩
  simp only [Finset.sum_sub_distrib, mul_sub, h1, prob_sums_to_one Y hs] at this
  simp only [mul_neg, Finset.sum_neg_distrib] at e
  linarith

theorem entropy_additivity_independence {Y : Ω → α} {Z : Ω → β} (h : H (fun ω => (Y ω, Z ω)) = H Y + H Z)
    (a : α) (b : β) :
    probability_x (fun ω => Y ω = a ∧ Z ω = b) = probability_x (fun ω => Y ω = a) * probability_x fun ω => Z ω = b := by
  classical
  rcases isEmpty_or_nonempty Ω with sym_implies | sym_implies
  · simp [probability_x, Fintype.card_eq_zero]
  have indexed_family_pullback_along_sigma : ∀ ω, 0 < probability_x fun ω' => Y ω' = Y ω := fun ω => prob_positive_if_holds (ω := ω) rfl
  have h_orthogonal_family_z : ∀ ω, 0 < probability_x fun ω' => Z ω' = Z ω := fun ω => prob_positive_if_holds (ω := ω) rfl
  have def_height_bounds_and_constructions_5 : ∀ ω, Y ω ∈ Finset.univ.image Y := by simp
  have mZ : ∀ ω, Z ω ∈ Finset.univ.image Z := by simp
  have key := entropy_minimization_uniqueness (fun ω => (Y ω, Z ω))
    (fun x => probability_x (fun ω => Y ω = x.1) * probability_x (fun ω => Z ω = x.2)) (fun ω => mul_pos (indexed_family_pullback_along_sigma ω) (h_orthogonal_family_z ω))
    (Finset.univ.image Y ×ˢ Finset.univ.image Z) (fun ω => Finset.mem_product.2 ⟨def_height_bounds_and_constructions_5 ω, mZ ω⟩)
    (fun x _ => mul_nonneg (density_nonneg_equidistribution_zeta_properties_3 _) (density_nonneg_equidistribution_zeta_properties_3 _)) ?_ ?_
  · by_cases hab : a ∈ Finset.univ.image Y ∧ b ∈ Finset.univ.image Z
    · rw [← key (a, b) (Finset.mem_product.2 hab)]
      simp
    rcases not_and_or.1 hab with h | h <;> simp_all [probability_x]
  · rw [Finset.sum_product]
    simp only [← Finset.mul_sum, prob_sums_to_one Z mZ, mul_one, prob_sums_to_one Y def_height_bounds_and_constructions_5]
  · rw [h, entropy_as_expected_log_probability Y, entropy_as_expected_log_probability Z, ← add_div, ← Finset.sum_add_distrib]
    exact congrArg (· / _) (Finset.sum_congr rfl fun ω _ => by
      rw [Real.log_mul (indexed_family_pullback_along_sigma ω).ne' (h_orthogonal_family_z ω).ne']
      ring)

end entropy_decomposition_determinant.holomorphic_function
