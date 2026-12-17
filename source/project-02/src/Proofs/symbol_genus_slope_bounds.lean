import Proofs.scheme_height_counting
import Proofs.kappa_component_bounds
import Proofs.diophantine_valuation_frame
import Proofs.valuation_log_equiv

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures main_approximation_theorem
open scoped Classical

def bounded_symbol_existence_property : Prop := frame_invariant_predicate fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : integral_data F K n) (X : Frame dual_algebraic_closure_Q K)
  (l : FinitePlace F) (s : ℝ), 2 ≤ genus_2 dual_algebraic_closure_Q K → (∀ y, P.is_fixed F y ↔ y ∈ Set.range j) → P.is_fixed F X.x →
    scheme_height_bound_property C (l.maximalIdeal.valuation F).valuationSubring s → ∃ (ν : ℕ) (m : ℕ → ℕ),
      ν ≤ dim (genus_2 dual_algebraic_closure_Q K) 2 ∧ (∀ i, 0 < m i) ∧ ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧
        good_generators_with_m_condition P X (genus_2 dual_algebraic_closure_Q K) l ν m

section

variable {F : Type} [Field F] {C : smooth_proper_integral_curve F} {O : ValuationSubring F} {g : ℕ} {s : ℝ}

theorem implies_realizable {ν : ℕ} (h : exists_bounded_formally_smooth_model C O ν) : scheme_height_bound_property C O ν := by
  obtain ⟨𝒳, _, t, i, h⟩ := h
  refine ⟨ν, 𝒳, _, t, i, 1, h, fun _ => one_pos, fun y => ?_, fun k _ o T hT => ?_⟩
  · obtain ⟨U, θ, h1, h2⟩ := h.2.2.2.1 y
    exact ⟨U, θ, h1, h2, fun _ _ => .inl rfl⟩
  · have := (Set.encard_le_encard (s := T) fun p hp => hT p hp).trans (h.2.2.2.2 k o)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    simpa using this

theorem realizable_value_nonneg (h : scheme_height_bound_property C O s) : 0 ≤ s := by
  obtain ⟨_, _, _, _, _, _, -, -, -, h⟩ := h
  simpa using h F (AlgebraicGeometry.Spec.map (CommRingCat.ofHom O.subtype)) ∅ (by simp)

theorem symbol_decomposition (hg : 2 ≤ g) (s : ℝ) : ∃ α, 0 ≤ α ∧ α ≤ 1 ∧ genus_slope_function g s = (2 * g - 2) * (1 - α) + 3 * (α ^ 2 * s) := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  unfold genus_slope_function
  split_ifs with h
  · exact ⟨1, zero_le_one, le_rfl, by ring⟩
  · have hs : 0 < s := by linarith
    exact ⟨(2 * g - 2) / (6 * s), div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).2 (by linarith),
      by field_simp; ring⟩

theorem symbol_nonneg (hg : 2 ≤ g) (hs : 0 ≤ s) : 0 ≤ genus_slope_function g s := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨α, -, h, e⟩ := symbol_decomposition hg s
  exact e ▸ add_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)

theorem symbol_upper_bound (hg : 2 ≤ g) (s : ℝ) : genus_slope_function g s ≤ 3 * s := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  unfold genus_slope_function
  split_ifs with h
  · rfl
  · rw [sub_le_comm, le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (2 * g - 2 - 6 * s)]

theorem is_unit_modulation (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) : ∃ J, ∀ (ν : ℕ) (m : ℕ → ℕ) (s : ℝ), ν ≤ dim g 2 → (∀ i, 0 < m i) →
    ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s → ∃ κ : has_int_sieve_bilinear_intersection_axioms_2 g J, κ.ν = ν ∧ (∀ j < ν, κ.m j ≤ m j) ∧
      κ.genus_slope_function ≤ genus_slope_function g s + ε := by
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := exists_nat_ge ((2 * g - 2 + 3 * dim g 2) / ε)
  refine ⟨J, fun ν m s hν hm hs => ?_⟩
  obtain ⟨α, a0, a1, e⟩ := symbol_decomposition hg s
  have eisenstein_lambert_series : (0 : ℝ) < J + 1 := by positivity
  have f1 := Nat.floor_le (mul_nonneg a0 eisenstein_lambert_series.le)
  have f2 := Nat.lt_floor_add_one (α * (J + 1))
  obtain ⟨κ, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ : ∃ κ : has_int_sieve_bilinear_intersection_axioms_2 g J, κ.ν = ν ∧ (∀ j < ν, κ.m j = min (m j) (J + 1)) ∧
      κ.α * (J + 1) = ⌊α * (J + 1)⌋₊ := by
    refine ⟨(⟨ν, by omega⟩, fun j => ⟨min (m j - 1) J, by omega⟩, ⟨⌊α * (J + 1)⌋₊, ?_⟩), rfl, fun j hj => ?_,
      div_mul_cancel₀ _ eisenstein_lambert_series.ne'⟩
    · have : (⌊α * (J + 1)⌋₊ : ℝ) < J + 2 := by nlinarith
      exact_mod_cast this
    · have := hm j
      simp only [has_int_sieve_bilinear_intersection_axioms_2.m, dif_pos (hj.trans_le hν)]
      omega
  refine ⟨κ, ceiling_quotient_formula, fun j hj => degree_formula_local_embedding_approximation j hj ▸ min_le_left _ _, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (J + 1) := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ one_div_pos.2 eisenstein_lambert_series
  have exponential_size_bound : κ.α ≤ α := le_of_mul_le_mul_right (unit_shift_lemma ▸ f1) eisenstein_lambert_series
  have product_le_exponential : α - κ.α ≤ δ := by rw [hδ, le_div_iff₀ eisenstein_lambert_series]; linarith
  have card_le_two_pow_threshold : ∑ i ∈ Finset.range ν, (1 / κ.m i : ℝ) ≤ s + dim g 2 * δ := by
    refine (Finset.sum_le_sum (g := fun i => 1 / (m i : ℝ) + δ) fun i hi => ?_).trans ?_
    · rw [degree_formula_local_embedding_approximation i (Finset.mem_range.1 hi)]
      rcases min_choice (m i) (J + 1) with h | h <;> rw [h]
      · linarith
      · rw [hδ, Nat.cast_succ]
        exact le_add_of_nonneg_left (by positivity)
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact add_le_add hs (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hν) d0.le)
  have complex_expression_le_bound : κ.z ≤ α ^ 2 * (s + dim g 2 * δ) :=
    mul_le_mul (pow_le_pow_left₀ κ.kappa_alpha_nonneg exponential_size_bound 2) (ceiling_quotient_formula ▸ card_le_two_pow_threshold) (by positivity) (by positivity)
  have bound_le_two_pow_threshold : α ^ 2 * (dim g 2 * δ) ≤ dim g 2 * δ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ a0 a1)
  have poly_struct_invariance : (2 * g - 2 + 3 * dim g 2) * δ ≤ ε := by
    rw [hδ, mul_one_div, div_le_iff₀' eisenstein_lambert_series]
    rw [div_le_iff₀ hε] at left_kernel_of_one_minus_eps
    linarith
  have p_adic_quotient_comp := mul_le_mul_of_nonneg_left product_le_exponential (by linarith : (0 : ℝ) ≤ 2 * g - 2)
  rw [e, has_int_sieve_bilinear_intersection_axioms_2.genus_slope_function]
  linarith

end

section

variable {F K : Type} [Field F] [NumberField F] [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] {n g ν : ℕ} {P : integral_data F K n}
  {X : Frame dual_algebraic_closure_Q K} {l : FinitePlace F} {m m' : ℕ → ℕ}

theorem symbol_monotone_in_m (h : good_generators_with_m_condition P X g l ν m) (hm : ∀ j < ν, m' j ≤ m j) : good_generators_with_m_condition P X g l ν m' :=
  h.imp fun _ h => ⟨h.1, fun n₀ n₁ h₀ h₁ h₂ q v frame_derivative_formula hq hq' => ⟨fun i i' k =>
    ((h.2 n₀ n₁ h₀ h₁ h₂ q v frame_derivative_formula hq hq').wr i i' k).imp fun c hc => ⟨hc.1, fun j hj => (hc.2 j hj).trans (by
      by_cases e : j < ν <;> simp only [e, if_true, if_false, le_refl]
      exact pow_le_pow_of_le_one (v.nonneg _) ((frame_derivative_formula.uniformizer_valuation_lt_one q).2 hq).le (hm j e))⟩,
    (h.2 n₀ n₁ h₀ h₁ h₂ q v frame_derivative_formula hq hq').sq⟩⟩

theorem sum_reciprocal_nonpos_implies_trivial (J : ℕ) (h : good_generators_with_m_condition P X g l ν m) (hm : ∀ i, 0 < m i)
    (hs : ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ 0) : integral_approximation_valuation_approximation_2 P X g l J 0 := by
  obtain rfl : ν = 0 := by_contra fun h0 => hs.not_gt (Finset.sum_pos
    (fun i _ => one_div_pos.2 (Nat.cast_pos.2 (hm i))) (Finset.nonempty_range_iff.2 h0))
  have : (J : ℝ) + 1 ≠ 0 := by positivity
  exact .inr ⟨(0, 0, .last _), symbol_monotone_in_m (ν := 0) h (by simp), by simp [has_int_sieve_bilinear_intersection_axioms_2.genus_slope_function, has_int_sieve_bilinear_intersection_axioms_2.z, has_int_sieve_bilinear_intersection_axioms_2.α, has_int_sieve_bilinear_intersection_axioms_2.ν, this]⟩

end

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
