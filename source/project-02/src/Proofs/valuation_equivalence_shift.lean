import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace prop_implication_main

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem stab_mul_eq_self {N : finite_intermediate_fields L t} {b b' : ring_hom_data L t} (h : ring_hom_data.equivalent_characters N b b') :
    b.stdBasis_x N = b'.stdBasis_x N := by
  unfold ring_hom_data.stdBasis_x
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact e⟩
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact e⟩

theorem punctured_nhdb_image_power {m : ℕ} (hm : 0 < m) (hc : IsAlgClosed Ω) (ψ : ring_hom_data L t → ℝ) (a₀ : Ω)
    (ha₀ : a₀ ≠ 0) (h : ∀ b : ring_hom_data L t, 0 ≤ m * ψ b + neg_log (b.1 a₀)) :
    ∃ a : Ω, a ≠ 0 ∧ ∀ b : ring_hom_data L t, 0 ≤ ψ b + neg_log (b.1 a) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq a₀ hm
  refine ⟨a, ?_, fun b => ?_⟩
  · rintro rfl
    exact ha₀ (by rw [← ha, zero_pow hm.ne'])
  · have h1 := h b
    rw [← ha, map_pow, log_pow_nonneg] at h1
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h2 : 0 ≤ (m : ℝ) * (ψ b + neg_log (b.1 a)) := by rw [mul_add]; exact h1
    by_contra hneg
    have := mul_neg_of_pos_of_neg hm' (not_le.1 hneg)
    linarith

end prop_implication_main

theorem prop_implication_main : cubic_substitution_nonvanishing := by
  intro k L Ω _ _ _ t h ψ hψ h_sieve_weight
  classical
  have hM := k.local_existence_main h
  obtain ⟨⟨N, hN⟩, bilinear_form_add_left_pointwise_product_bilinear_shift⟩ := hψ
  obtain ⟨h_hom_bound, π, h_norm_le_add, pi_ring_hom_eq, h_card_option_le, cardinality_bound_3, -⟩ := hM.nonempty_extension_existence_valuation_ideal_multiplicative_properties N
  obtain ⟨s, hs⟩ := hM.finite N _ bilinear_form_add_left_pointwise_product_bilinear_shift
  set S := s.image π with hS
  let conditional_selector : valuation_subring_data_reduced_basis_valuation L N.1 → ring_hom_data L t := fun P => (h_norm_le_add P).choose
  have h_poly_eval : ∀ P, π (conditional_selector P) = P := fun P => (h_norm_le_add P).choose_spec
  let c : valuation_subring_data_reduced_basis_valuation L N.1 → ℝ := fun P => ψ (conditional_selector P) / (conditional_selector P).stdBasis_x N
  have h_compact_support_2 : ∀ b, ψ b = c (π b) * b.stdBasis_x N := by
    intro b
    have hs' : ring_hom_data.equivalent_characters N (conditional_selector (π b)) b := (pi_ring_hom_eq _ _).1 (h_poly_eval _)
    have hu : (conditional_selector (π b)).stdBasis_x N = b.stdBasis_x N := prop_implication_main.stab_mul_eq_self hs'
    have hpos := (hM.pair_AD_satisfies N b).1
    have h_psi_alg_map : ψ (conditional_selector (π b)) = ψ b := hN _ _ hs'
    simp only [c, hu, h_psi_alg_map]
    field_simp
  have imag_lower_bound : ∀ P, c P ≠ 0 → P ∈ S := by
    intro P hP
    rcases hs (conditional_selector P) with h0 | ⟨b', hb', h_c_prime_3⟩
    · exact absurd (by simp [c, h0]) hP
    · rw [hS, Finset.mem_image]
      refine ⟨b', hb', ?_⟩
      rw [← h_poly_eval P]
      exact (pi_ring_hom_eq _ _).2 fun a ha => (h_c_prime_3 a ha).symm
  let cf : valuation_subring_data_reduced_basis_valuation L N.1 →₀ ℝ := Finsupp.onFinset S c imag_lower_bound
  have step_mean_eq_sum : step_mean ψ = (∑ P ∈ S, c P) / finrank L⟮t⟯ N.1 := by
    have e : ψ = fun b => cf (π b) * b.stdBasis_x N := funext fun b => by
      rw [h_compact_support_2 b]
      rfl
    rw [e, (cardinality_bound_3 cf).2, Finsupp.onFinset_sum imag_lower_bound (fun _ => rfl)]
  have hsum : 0 < ∑ P ∈ S, c P := by
    have h0 : (0 : ℝ) ≤ (finrank L⟮t⟯ N.1 : ℝ) := Nat.cast_nonneg _
    refine lt_of_not_ge fun hle => ?_
    have h1 := div_nonpos_of_nonpos_of_nonneg hle h0
    rw [← step_mean_eq_sum] at h1
    exact absurd h_sieve_weight (not_lt.2 h1)
  have : alg_closed_char_zero_with_transcendental_ext L N.1 := h_hom_bound
  obtain ⟨X⟩ := k.nonempty_frame (Ω := L) (F := N.1)
  obtain ⟨m, hm⟩ := exists_nat_gt (((genus_2 L N.1 : ℝ) + S.card) / ∑ P ∈ S, c P)
  have h_log_sum_bound_2 : (genus_2 L N.1 : ℝ) + S.card < m * ∑ P ∈ S, c P := (div_lt_iff₀ hsum).1 hm
  have hg0 : (0 : ℝ) ≤ (genus_2 L N.1 : ℝ) + S.card :=
    add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hm0 : 0 < m := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    rw [Nat.cast_zero, zero_mul] at h_log_sum_bound_2
    linarith
  let D : divisor_data L N.1 := Finsupp.onFinset S
    (fun P => if P ∈ S then ⌊(m : ℝ) * c P⌋ else 0)
    (by intro P hP; by_contra h'; exact hP (by simp [h']))
  have total_coeff_degree : (genus_2 L N.1 : ℤ) < D.degree_2 := by
    have e : D.degree_2 = ∑ P ∈ S, ⌊(m : ℝ) * c P⌋ := by
      unfold divisor_data.degree_2
      rw [Finsupp.onFinset_sum _ (fun _ => rfl)]
      exact Finset.sum_congr rfl fun P hP => by simp [hP]
    have h1 : ∑ P ∈ S, ((m : ℝ) * c P - 1) ≤ ∑ P ∈ S, (⌊(m : ℝ) * c P⌋ : ℝ) :=
      Finset.sum_le_sum fun P _ => (Int.sub_one_lt_floor _).le
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have h2 : ((genus_2 L N.1 : ℤ) : ℝ) < (D.degree_2 : ℝ) := by
      rw [e]
      push_cast
      linarith
    exact_mod_cast h2
  have h_matrix_eq := k.def_X.linear_dim_growth L N.1 X D
  have hpos : 0 < finrank L (bounded_element_submodule L D) := by
    have h0 : (0 : ℤ) ≤ finrank L (bounded_element_submodule L (X.K - D)) := Nat.cast_nonneg _
    have h1 : (1 : ℤ) ≤ finrank L (bounded_element_submodule L D) := by linarith
    exact_mod_cast h1
  have kernel_nonzero : bounded_element_submodule L D ≠ ⊥ := fun hb => by
    rw [hb, finrank_bot] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨f, hf, rational_in_zmultiples_implies_zero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kernel_nonzero
  have h_reg_cond := (k.def_X.valuation_ring_membership L N.1 D f).1 hf
  have h_kappa_exists : (f : Ω) ≠ 0 := by exact_mod_cast rational_in_zmultiples_implies_zero
  refine prop_implication_main.punctured_nhdb_image_power hm0 h.closed ψ (f : Ω) h_kappa_exists fun b => ?_
  rw [h_card_option_le b f, h_compact_support_2 b]
  have hu := (hM.pair_AD_satisfies N b).1
  rcases h_reg_cond (π b) with h0 | hle
  · exact absurd h0 rational_in_zmultiples_implies_zero
  · have hD : D (π b) = if π b ∈ S then ⌊(m : ℝ) * c (π b)⌋ else 0 := rfl
    rw [hD] at hle
    have e : (m : ℝ) * (c (π b) * b.stdBasis_x N) + ((π b).to_fin_conversion f : ℝ) * b.stdBasis_x N =
        ((m : ℝ) * c (π b) + (π b).to_fin_conversion f) * b.stdBasis_x N := by ring
    rw [e]
    refine mul_nonneg ?_ hu.le
    split_ifs at hle with hb
    · have h3 := Int.floor_le ((m : ℝ) * c (π b))
      have h4 : -((⌊(m : ℝ) * c (π b)⌋ : ℤ) : ℝ) ≤ ((π b).to_fin_conversion f : ℝ) := by
        exact_mod_cast hle
      linarith
    · have hc0 : c (π b) = 0 := by
        by_contra h'
        exact hb (imag_lower_bound _ h')
      have h4 : (0 : ℝ) ≤ ((π b).to_fin_conversion f : ℝ) := by exact_mod_cast (by simpa using hle)
      rw [hc0, mul_zero, zero_add]
      exact h4

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
