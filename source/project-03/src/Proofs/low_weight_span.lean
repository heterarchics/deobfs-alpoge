module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open MvPolynomial

variable {k : Type*} [Field k] {a b : ℕ}

private theorem weight_of_wt_eq_linear (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, bounded_height_framework.diophantine_approximation_bounds_2.wt]

def low_weight_span_condition (a b : ℕ) (f g : MvPolynomial (Fin 2) k) (wf specialized_vector : ℕ) : Prop :=
  ∀ (n : ℕ) (h : MvPolynomial (Fin 2) k), h.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) n →
    wf + specialized_vector < n + a + b → h ∈ Ideal.span {f, g}

theorem low_weight_span_condition.symm {f g : MvPolynomial (Fin 2) k} {wf specialized_vector : ℕ}
    (H : low_weight_span_condition a b f g wf specialized_vector) : low_weight_span_condition a b g f specialized_vector wf := by
  intro n h hh hn
  have := H n h hh (by omega)
  rwa [Set.pair_comm] at this

theorem low_weight_span_condition_unit {f g : MvPolynomial (Fin 2) k} {wf specialized_vector : ℕ} (hu : IsUnit f) :
    low_weight_span_condition a b f g wf specialized_vector := by
  intro n h _ _
  obtain ⟨u, rfl⟩ := hu
  exact Ideal.mem_span_pair.2 ⟨h * ↑u⁻¹, 0, by simp [mul_assoc]⟩

theorem low_weight_span_condition.mono {f g g' : MvPolynomial (Fin 2) k} {wf specialized_vector : ℕ}
    (H : low_weight_span_condition a b f g' wf specialized_vector) (hg' : g' ∈ Ideal.span {f, g}) : low_weight_span_condition a b f g wf specialized_vector := by
  intro n h hh hn
  refine (Ideal.span_le.2 ?_) (H n h hh hn)
  exact Set.insert_subset_iff.2 ⟨Ideal.subset_span (Set.mem_insert _ _), Set.singleton_subset_iff.2 hg'⟩

private theorem weighted_hom_component_id {h : MvPolynomial (Fin 2) k} {n : ℕ}
    (hh : h.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) n) :
    weightedHomogeneousComponent (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) n h = h := by
  ext d
  rw [coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · rfl
  · by_contra kernel_nonzero
    exact hd (hh (Ne.symm kernel_nonzero))

private theorem weighted_hom_component_mul_low {f A : MvPolynomial (Fin 2) k} {w n : ℕ}
    (hf : f.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) w) (hn : n < w) :
    weightedHomogeneousComponent (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) n (A * f) = 0 := by
  ext d
  rw [coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · rw [coeff_mul]
    refine (Finset.sum_eq_zero fun x hx => ?_).trans (by simp)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h0 : f.coeff x.2 = 0
    · rw [h0, mul_zero]
    · exfalso
      have h1 := hf h0
      have h2 : Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) d =
          Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) x.1 + Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) x.2 := by
        rw [← hx, map_add]
      omega
  · rfl

private theorem weighted_hom_component_mul_high {f A : MvPolynomial (Fin 2) k} {w n : ℕ}
    (hf : f.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) w) (hn : w ≤ n) :
    weightedHomogeneousComponent (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) n (A * f) =
      weightedHomogeneousComponent (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (n - w) A * f := by
  ext d
  rw [coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [coeff_weightedHomogeneousComponent]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h0 : f.coeff x.2 = 0
    · rw [h0, mul_zero, mul_zero]
    · have h1 := hf h0
      have h2 : Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) d =
          Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) x.1 + Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) x.2 := by
        rw [← hx, map_add]
      rw [if_pos (by omega)]
  · symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [coeff_weightedHomogeneousComponent]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h0 : f.coeff x.2 = 0
    · rw [h0, mul_zero]
    · have h1 := hf h0
      have h2 : Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) d =
          Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) x.1 + Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) x.2 := by
        rw [← hx, map_add]
      rw [if_neg (by omega), zero_mul]

private theorem weighted_hom_component_mul_in_ideal {f A : MvPolynomial (Fin 2) k} {w n : ℕ} (I : Ideal (MvPolynomial (Fin 2) k))
    (hf : f.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) w) (hfI : f ∈ I) :
    weightedHomogeneousComponent (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) n (A * f) ∈ I := by
  by_cases hn : w ≤ n
  · rw [weighted_hom_component_mul_high hf hn]
    exact I.mul_mem_left _ hfI
  · rw [weighted_hom_component_mul_low hf (by omega)]
    exact I.zero_mem

theorem low_weight_span_condition.le_mul_right_mono {f g₁ g₂ : MvPolynomial (Fin 2) k} {wf w₁ w₂ : ℕ}
    (hf : f.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) wf)
    (hg₁ : g₁.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) w₁)
    (H₁ : low_weight_span_condition a b f g₁ wf w₁) (H₂ : low_weight_span_condition a b f g₂ wf w₂) :
    low_weight_span_condition a b f (g₁ * g₂) wf (w₁ + w₂) := by
  intro n h hh hn
  obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.1 (H₁ n h hh (by omega))
  have hsplit : h = weightedHomogeneousComponent (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) n (A * f) +
      weightedHomogeneousComponent (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) n (B * g₁) := by
    rw [← map_add, hAB, weighted_hom_component_id hh]
  rw [hsplit]
  refine add_mem (weighted_hom_component_mul_in_ideal _ hf (Ideal.subset_span (Set.mem_insert _ _))) ?_
  by_cases hle : w₁ ≤ n
  · rw [weighted_hom_component_mul_high hg₁ hle]
    obtain ⟨C, D, hCD⟩ := Ideal.mem_span_pair.1
      (H₂ (n - w₁) _ (weightedHomogeneousComponent_isWeightedHomogeneous _ _) (by omega))
    rw [← hCD]
    exact Ideal.mem_span_pair.2 ⟨C * g₁, D, by ring⟩
  · rw [weighted_hom_component_mul_low hg₁ (by omega)]
    exact Ideal.zero_mem _

private theorem x0_dvd_iff_support {φ : MvPolynomial (Fin 2) k} : X 0 ∣ φ ↔ ∀ e ∈ φ.support, e 0 ≠ 0 := by
  have hs : ({X 0} : Set (MvPolynomial (Fin 2) k)) = X '' {0} := Set.image_singleton.symm
  rw [← Ideal.mem_span_singleton, hs, mem_ideal_span_X_image]
  simp

private theorem x0_not_unit : ¬ IsUnit (X 0 : MvPolynomial (Fin 2) k) := by
  intro hu
  have := x0_dvd_iff_support.1 (isUnit_iff_dvd_one.1 hu) 0
    (by simp)
  simp at this

private theorem x0_dvd_diff_monomial (hb : 0 < b) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) n) :
    X 0 ∣ φ - monomial (Finsupp.single (1 : Fin 2) (n / b)) (φ.coeff (Finsupp.single (1 : Fin 2) (n / b))) := by
  rw [x0_dvd_iff_support]
  intro e he h0
  rw [mem_support_iff, coeff_sub, coeff_monomial] at he
  have he1 : e = Finsupp.single (1 : Fin 2) (e 1) := by
    ext i
    fin_cases i <;> simp [h0]
  by_cases hed : Finsupp.single (1 : Fin 2) (n / b) = e
  · rw [if_pos hed, hed, sub_self] at he
    exact he rfl
  · rw [if_neg hed, sub_zero] at he
    have hw := hφ he
    rw [weight_of_wt_eq_linear, h0, zero_mul, zero_add] at hw
    have h1 : e 1 = n / b := by rw [← hw, Nat.mul_div_cancel _ hb]
    apply hed
    rw [he1, h1]

private theorem coeff_nonzero_if_not_x0_dvd (hb : 0 < b) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) n) (h : ¬ X 0 ∣ φ) :
    φ.coeff (Finsupp.single (1 : Fin 2) (n / b)) ≠ 0 := by
  intro h0
  apply h
  have := x0_dvd_diff_monomial hb hφ
  rwa [h0, monomial_zero, sub_zero] at this

private theorem div_mul_cancel_when_coeff_nonzero {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) n) (hc : φ.coeff (Finsupp.single (1 : Fin 2) (n / b)) ≠ 0) :
    n / b * b = n := by
  have := hφ hc
  rw [weight_of_wt_eq_linear] at this
  simpa using this

private theorem x0_is_weighted_homogeneous :
    (X 0 : MvPolynomial (Fin 2) k).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) a :=
  isWeightedHomogeneous_monomial _ _ _ (by rw [weight_of_wt_eq_linear]; simp)

private theorem mul_x0_weighted_homogeneous_div {g₁ : MvPolynomial (Fin 2) k} {w : ℕ}
    (h : (X 0 * g₁).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) w) :
    g₁.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (w - a) ∧ (g₁ ≠ 0 → a ≤ w) := by
  have key : ∀ d, g₁.coeff d ≠ 0 → Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) d + a = w := by
    intro d hd
    have kernel_nonzero : (X 0 * g₁).coeff (d + Finsupp.single (0 : Fin 2) 1) ≠ (0 : k) := by rwa [mul_comm, coeff_mul_X]
    have hw := h kernel_nonzero
    rw [map_add, weight_of_wt_eq_linear (d := Finsupp.single (0 : Fin 2) 1)] at hw
    simpa using hw
  refine ⟨?_, fun kernel_nonzero => ?_⟩
  · intro d hd
    have := key d hd
    omega
  · obtain ⟨d, hd⟩ := ne_zero_iff.1 kernel_nonzero
    have := key d hd
    omega

private theorem weighted_homogeneous_sub_root_height_bounds_3 {φ ψ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h₁ : φ.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) n) (h₂ : ψ.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) n) :
    (φ - ψ).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) n := by
  intro d hd
  rw [coeff_sub] at hd
  by_cases h : φ.coeff d = 0
  · rw [h, zero_sub, neg_ne_zero] at hd
    exact h₂ hd
  · exact h₁ h

theorem relprime_x0_base_case (hb : 0 < b) {f : MvPolynomial (Fin 2) k} {wf : ℕ}
    (hf : f.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) wf) (h_last_mul_zero : ¬ X 0 ∣ f) :
    low_weight_span_condition a b f (X 0) wf a := by
  intro n h hh hn
  obtain ⟨q, hq⟩ := x0_dvd_diff_monomial hb hh
  obtain ⟨r, hr⟩ := x0_dvd_diff_monomial hb hf
  have hc := coeff_nonzero_if_not_x0_dvd hb hf h_last_mul_zero
  have hmf := div_mul_cancel_when_coeff_nonzero hf hc
  have hmem : monomial (Finsupp.single (1 : Fin 2) (n / b)) (h.coeff (Finsupp.single (1 : Fin 2) (n / b))) ∈
      Ideal.span {f, X 0} := by
    by_cases h0 : h.coeff (Finsupp.single (1 : Fin 2) (n / b)) = 0
    · rw [h0, monomial_zero]
      exact Ideal.zero_mem _
    · have hnb := div_mul_cancel_when_coeff_nonzero hh h0
      have hle : wf / b ≤ n / b := by
        by_contra hlt
        push_neg at hlt
        have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hlt)
        rw [Nat.succ_mul, hnb, hmf] at this
        omega
      have hM : monomial (Finsupp.single (1 : Fin 2) (wf / b)) (f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) = f - X 0 * r := by
        rw [← hr]
        ring
      have hsplit : monomial (Finsupp.single (1 : Fin 2) (n / b)) (h.coeff (Finsupp.single (1 : Fin 2) (n / b))) =
          monomial (Finsupp.single (1 : Fin 2) (n / b - wf / b))
              (h.coeff (Finsupp.single (1 : Fin 2) (n / b)) / f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) *
            monomial (Finsupp.single (1 : Fin 2) (wf / b)) (f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) := by
        rw [monomial_mul, ← Finsupp.single_add, Nat.sub_add_cancel hle, div_mul_cancel₀ _ hc]
      have key : monomial (Finsupp.single (1 : Fin 2) (n / b - wf / b))
            (h.coeff (Finsupp.single (1 : Fin 2) (n / b)) / f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) * f +
          -(monomial (Finsupp.single (1 : Fin 2) (n / b - wf / b))
            (h.coeff (Finsupp.single (1 : Fin 2) (n / b)) / f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) * r) * X 0 ∈
          Ideal.span {f, X 0} := Ideal.mem_span_pair.2 ⟨_, _, rfl⟩
      convert key using 1
      rw [hsplit, hM]
      ring
  rw [sub_eq_iff_eq_add.1 hq]
  refine add_mem ?_ hmem
  rw [mul_comm]
  exact Ideal.mul_mem_left _ q (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

theorem relprime_x0_multiple_inductive_step (hb : 0 < b) {f g g₁ : MvPolynomial (Fin 2) k} {wf specialized_vector : ℕ}
    (hf : f.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) wf) (hg : g.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) specialized_vector)
    (hfg : IsRelPrime f g) (h_last_mul_zero : ¬ X 0 ∣ f) (hg₁ : g = X 0 * g₁)
    (IH : a ≤ specialized_vector → ∀ g₂ : MvPolynomial (Fin 2) k, g₂.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (specialized_vector - a) →
      IsRelPrime f g₂ → low_weight_span_condition a b f g₂ wf (specialized_vector - a)) :
    low_weight_span_condition a b f g wf specialized_vector := by
  subst hg₁
  obtain ⟨h₁, h₂⟩ := mul_x0_weighted_homogeneous_div hg
  by_cases h0 : g₁ = 0
  · subst h0
    exact low_weight_span_condition_unit (hfg dvd_rfl (by rw [mul_zero]; exact dvd_zero f))
  have hle := h₂ h0
  have H := low_weight_span_condition.le_mul_right_mono hf x0_is_weighted_homogeneous (relprime_x0_base_case hb hf h_last_mul_zero)
    (IH hle g₁ h₁ fun d hd₁ hd₂ => hfg hd₁ (dvd_mul_of_dvd_right hd₂ _))
  rwa [Nat.add_sub_cancel' hle] at H

theorem relprime_x0_not_divisible_case (hb : 0 < b) {f g : MvPolynomial (Fin 2) k} {wf specialized_vector : ℕ}
    (hf : f.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) wf) (hg : g.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) specialized_vector)
    (hfg : IsRelPrime f g) (h_last_mul_zero : ¬ X 0 ∣ f) (indep_transfer_2 : ¬ X 0 ∣ g) (hle : wf ≤ specialized_vector)
    (IH : a ≤ specialized_vector → ∀ g₂ : MvPolynomial (Fin 2) k, g₂.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (specialized_vector - a) →
      IsRelPrime f g₂ → low_weight_span_condition a b f g₂ wf (specialized_vector - a)) :
    low_weight_span_condition a b f g wf specialized_vector := by
  have hc := coeff_nonzero_if_not_x0_dvd hb hf h_last_mul_zero
  have he := coeff_nonzero_if_not_x0_dvd hb hg indep_transfer_2
  have hmf := div_mul_cancel_when_coeff_nonzero hf hc
  have hng := div_mul_cancel_when_coeff_nonzero hg he
  have hmn : wf / b ≤ specialized_vector / b := Nat.div_le_div_right hle
  obtain ⟨t, ht⟩ : ∃ t : MvPolynomial (Fin 2) k, t = monomial (Finsupp.single (1 : Fin 2) (specialized_vector / b - wf / b))
      (g.coeff (Finsupp.single (1 : Fin 2) (specialized_vector / b)) / f.coeff (Finsupp.single (1 : Fin 2) (wf / b))) := ⟨_, rfl⟩
  have h_const_apply : t.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (specialized_vector - wf) := by
    have hw : (specialized_vector / b - wf / b) * b = specialized_vector - wf := by rw [Nat.sub_mul, hng, hmf]
    rw [ht]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [weight_of_wt_eq_linear]; simpa using hw)
  have htf : (t * f).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) specialized_vector := by
    have := h_const_apply.mul hf
    rwa [Nat.sub_add_cancel hle] at this
  obtain ⟨g', hg'⟩ : ∃ g' : MvPolynomial (Fin 2) k, g' = g - t * f := ⟨_, rfl⟩
  have h_deriv_aeval_eq_one : g'.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) specialized_vector := hg' ▸ weighted_homogeneous_sub_root_height_bounds_3 hg htf
  have h_deg : g'.coeff (Finsupp.single (1 : Fin 2) (specialized_vector / b)) = 0 := by
    have hs : Finsupp.single (1 : Fin 2) (specialized_vector / b) =
        Finsupp.single (1 : Fin 2) (specialized_vector / b - wf / b) + Finsupp.single (1 : Fin 2) (wf / b) := by
      rw [← Finsupp.single_add, Nat.sub_add_cancel hmn]
    have key : (t * f).coeff (Finsupp.single (1 : Fin 2) (specialized_vector / b)) = g.coeff (Finsupp.single (1 : Fin 2) (specialized_vector / b)) := by
      rw [ht, hs, coeff_monomial_mul, ← hs, div_mul_cancel₀ _ hc]
    rw [hg', coeff_sub, key, sub_self]
  have hgt : g = g' + t * f := by rw [hg']; ring
  by_cases hg0 : g' = 0
  · exact low_weight_span_condition_unit (hfg dvd_rfl ⟨t, by rw [hgt, hg0, zero_add, mul_comm]⟩)
  obtain ⟨q, hq⟩ : X 0 ∣ g' := by
    have := x0_dvd_diff_monomial hb h_deriv_aeval_eq_one
    rwa [h_deg, monomial_zero, sub_zero] at this
  have hrel : IsRelPrime f g' := fun d hd₁ hd₂ =>
    hfg hd₁ (by rw [hgt]; exact dvd_add hd₂ (dvd_mul_of_dvd_right hd₁ t))
  refine (relprime_x0_multiple_inductive_step hb hf h_deriv_aeval_eq_one hrel h_last_mul_zero hq IH).mono ?_
  rw [hg']
  exact Ideal.mem_span_pair.2 ⟨-t, 1, by ring⟩

theorem relprime_weighted_homogeneous_main (ha : 0 < a) (hb : 0 < b) :
    ∀ (N : ℕ) (f g : MvPolynomial (Fin 2) k) (wf specialized_vector : ℕ), wf + specialized_vector = N →
      f.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) wf → g.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) specialized_vector →
      IsRelPrime f g → low_weight_span_condition a b f g wf specialized_vector := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro f g wf specialized_vector hN hf hg hfg
  have IH' : ∀ (f' g' : MvPolynomial (Fin 2) k) (wf' w_deg : ℕ), wf' + w_deg < N →
      f'.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) wf' → g'.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) w_deg →
      IsRelPrime f' g' → low_weight_span_condition a b f' g' wf' w_deg :=
    fun f' g' wf' w_deg hlt => IH _ hlt f' g' wf' w_deg rfl
  by_cases h_last_mul_zero : X 0 ∣ f
  · obtain ⟨f₁, hf₁⟩ := h_last_mul_zero
    have indep_transfer_2 : ¬ X 0 ∣ g := fun hd => x0_not_unit (hfg ⟨f₁, hf₁⟩ hd)
    exact (relprime_x0_multiple_inductive_step hb hg hf hfg.symm indep_transfer_2 hf₁
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hg h₁ h₂).symm
  by_cases indep_transfer_2 : X 0 ∣ g
  · obtain ⟨g₁, hg₁⟩ := indep_transfer_2
    exact relprime_x0_multiple_inductive_step hb hf hg hfg h_last_mul_zero hg₁
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hf h₁ h₂
  rcases le_total wf specialized_vector with hle | hle
  · exact relprime_x0_not_divisible_case hb hf hg hfg h_last_mul_zero indep_transfer_2 hle
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hf h₁ h₂
  · exact (relprime_x0_not_divisible_case hb hg hf hfg.symm indep_transfer_2 h_last_mul_zero hle
      fun _ g₂ h₁ h₂ => IH' _ _ _ _ (by omega) hg h₁ h₂).symm

theorem bezout_ideal_power_membership_weighted_homogeneity_frobenius_approximation_2 : bezout_ideal_power_membership_weighted_homogeneity_frobenius_approximation_3 := by
  intro p _ a b wf specialized_vector K f g i ha hb _ hf hg hfg hK
  have hX : (X i ^ K : mv_poly_ring_weighted_homogeneity_frobenius_approximation p).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (bounded_height_framework.diophantine_approximation_bounds_2.wt a b i * K) := by
    rw [X_pow_eq_monomial]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [weight_of_wt_eq_linear]; fin_cases i <;> simp [bounded_height_framework.diophantine_approximation_bounds_2.wt, mul_comm])
  obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.1
    (relprime_weighted_homogeneous_main ha hb _ f g wf specialized_vector rfl hf hg hfg _ _ hX hK)
  exact ⟨A, B, hAB.symm⟩

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
