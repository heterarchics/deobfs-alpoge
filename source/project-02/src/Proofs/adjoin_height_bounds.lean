import Proofs.nonarch_valuation_classes

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.binary_tree.nonarchimedean_sup_bound

open Filter Module Polynomial special_subvariety_dynamical_conjectures

theorem limit_preserves_adjoin_membership {I : Type} {U : Filter I} {K : Type} [Field K] [CharZero K] {φ : I → K → dual_algebraic_closure_Q}
    (h : almost_everywhere_ring_hom_scheme_height_bounds U (B := fun _ => dual_algebraic_closure_Q) φ) {κ : Type} (a : κ → K) {x : K}
    (hx : x ∈ IntermediateField.adjoin ℚ (Set.range a)) :
    ∀ᶠ i in U, φ i x ∈ Subfield.closure (Set.range fun t => φ i (a t)) := by
  have hle : (IntermediateField.adjoin ℚ (Set.range a)).toSubfield ≤
      h.ultraproduct_subfield fun i => Subfield.closure (Set.range fun t => φ i (a t)) := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨q, rfl⟩ | ⟨t, rfl⟩)
    · rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ q
    · exact (h.ultraproduct_subfield_mem_iff _ _).2 (.of_forall fun i => Subfield.subset_closure ⟨t, rfl⟩)
  exact (h.ultraproduct_subfield_mem_iff _ x).1 (hle hx)

theorem algebraic_independence_of_subfield_closure {F : Type} [Field F] [Algebra F dual_algebraic_closure_Q] {κ : Type} {b : κ → dual_algebraic_closure_Q} (hb : ∀ t, is_rational_over F (b t))
    {y : dual_algebraic_closure_Q} (hy : y ∈ Subfield.closure (Set.range b)) : is_rational_over F y := by
  have hle : Subfield.closure (Set.range b) ≤ (algebraMap F dual_algebraic_closure_Q).fieldRange := by
    rw [Subfield.closure_le]
    rintro _ ⟨t, rfl⟩
    obtain ⟨c, hc⟩ := hb t
    exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := hle hy
  exact ⟨c, hc⟩

theorem bounded_height_for_integral_elements {I : Type} {U : Filter I} {K : Type} [Field K] [CharZero K] {φ : I → K → dual_algebraic_closure_Q}
    (h : almost_everywhere_ring_hom_scheme_height_bounds U (B := fun _ => dual_algebraic_closure_Q) φ) {κ : Type} (a : κ → K) (c : K)
    (hc : IsIntegral (IntermediateField.adjoin ℚ (Set.range a)) c) (hD : bounded_height_root_condition_valuation_norm_height_bounds)
    (hpos : ∀ y : dual_algebraic_closure_Q, 0 ≤ ht ![y]) :
    ∃ n : ℕ, ∀ᶠ i in U, main_approximation_theorem.universally_over_number_fields fun F _ _ _ => (∀ t, is_rational_over F (φ i (a t))) → ∃ M : ℕ, M ≠ 0 ∧
      Real.log M ≤ n * finrank ℚ F * ht ![φ i c] ∧
        ∀ v : AbsoluteValue dual_algebraic_closure_Q ℝ, IsNonarchimedean v → v M * v (φ i c) ≤ 1 := by
  set p := minpoly (IntermediateField.adjoin ℚ (Set.range a)) c with hp
  have h_nat_degree_bound_3 : p.Monic := minpoly.monic hc
  refine ⟨p.natDegree, ?_⟩
  have complex_sign_to_zmod2 : ∑ k ∈ Finset.range (p.natDegree + 1), ((p.coeff k : K) * c ^ k) = 0 := by
    have h0 := minpoly.aeval (IntermediateField.adjoin ℚ (Set.range a)) c
    rw [← hp, aeval_eq_sum_range] at h0
    simpa [Algebra.smul_def] using h0
  have cubic_diophantine_bound_for_helper_fn : ∀ᶠ i in U, ∀ k ∈ Finset.range (p.natDegree + 1),
      φ i (p.coeff k : K) ∈ Subfield.closure (Set.range fun t => φ i (a t)) :=
    (eventually_all_finset _).2 fun k _ => limit_preserves_adjoin_membership h a (p.coeff k).2
  have house_pow_le_pow_house : ∀ᶠ i in U, ∀ k ∈ Finset.range (p.natDegree + 1), φ i (c ^ k) = φ i c ^ k :=
    (eventually_all_finset _).2 fun k _ => h.pow c k
  filter_upwards [cubic_diophantine_bound_for_helper_fn, house_pow_le_pow_house, h.map_finset_sum_mul (Finset.range (p.natDegree + 1)) (fun k => (p.coeff k : K))
    (fun k => c ^ k), h.zero_2, h.one] with i h1 h2 h3 h4 h5
  intro F _ _ _ hF
  have opaque_X_property_from_group_data : ∀ k ∈ Finset.range (p.natDegree + 1), is_rational_over F (φ i (p.coeff k : K)) :=
    fun k hk => algebraic_independence_of_subfield_closure hF (h1 k hk)
  choose! g hg using opaque_X_property_from_group_data
  set q : F[X] := ∑ k ∈ Finset.range (p.natDegree + 1), C (g k) * X ^ k with hq
  have hqc : q.coeff p.natDegree = g p.natDegree := by
    rw [hq, finsetSum_coeff]
    simp
  have hgn : g p.natDegree ≠ 0 := by
    intro h0
    have reduction_coordinate_height_dichotomy := hg p.natDegree (by simp)
    rw [h0, h_nat_degree_bound_3.coeff_natDegree] at reduction_coordinate_height_dichotomy
    simp only [up, map_zero, OneMemClass.coe_one, h5] at reduction_coordinate_height_dichotomy
    exact zero_ne_one reduction_coordinate_height_dichotomy
  have zero_character_bounded_denominator : q ≠ 0 := fun h0 => hgn (by rw [← hqc, h0, coeff_zero])
  have bounded_integral_power_and_root : aeval (φ i c) q = 0 := by
    have e : ∀ k ∈ Finset.range (p.natDegree + 1),
        algebraMap F dual_algebraic_closure_Q (g k) * φ i c ^ k = φ i (p.coeff k : K) * φ i (c ^ k) := fun k hk => by
      rw [h2 k hk]
      exact congrArg (· * φ i c ^ k) (hg k hk)
    rw [hq, map_sum]
    simp only [map_mul, aeval_C, map_pow, aeval_X]
    rw [Finset.sum_congr rfl e, ← h3, complex_sign_to_zmod2, h4]
  have total_coeff_degree : q.natDegree ≤ p.natDegree := by
    rw [hq]
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans ?_
    rw [Finset.mem_range] at hk
    omega
  obtain ⟨M, omega1_relation, nonvanishing_log_representation, frame_derivative_formula⟩ := hD F (φ i c) q zero_character_bounded_denominator bounded_integral_power_and_root
  refine ⟨M, omega1_relation, nonvanishing_log_representation.trans ?_, frame_derivative_formula⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 total_coeff_degree) (Nat.cast_nonneg _)) (hpos _)

end bounded_height_framework.scheme_height_bounds.binary_tree.nonarchimedean_sup_bound

namespace bounded_height_framework.scheme_height_bounds.binary_tree

open Filter Module Polynomial special_subvariety_dynamical_conjectures nonarchimedean_sup_bound

theorem implies_main_structure_to_generic_point : cone_lift_transfer_2 := by
  classical
  intro hP hS hA hD I U K _ _ _ φ κ _ a h halg A f hf
  obtain ⟨S, T, -, -, ⟨t₀, h_t_zero, ht₀⟩, hfeq⟩ := hf
  have hpos : ∀ y : dual_algebraic_closure_Q, 0 ≤ ht ![y] := fun y => (hP.part.1 (Fin 1) (Fin 1) ![y] ![y] fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  let c : S → K := fun s => (s : K) / t₀
  have hden : ∀ s : S, ∃ n : ℕ, ∀ᶠ i in U, main_approximation_theorem.universally_over_number_fields fun F _ _ _ => (∀ t, is_rational_over F (φ i (a t))) →
      ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ n * finrank ℚ F * ht ![φ i (c s)] ∧
        ∀ v : AbsoluteValue dual_algebraic_closure_Q ℝ, IsNonarchimedean v → v M * v (φ i (c s)) ≤ 1 :=
    fun s => bounded_height_for_integral_elements h a (c s) (halg.isAlgebraic (c s)).isIntegral hD hpos
  choose n hn using hden
  obtain ⟨C, hC⟩ := hA I U K φ κ a h halg S c
  refine ⟨(∑ s, (n s : ℝ)) * C, ?_⟩
  filter_upwards [generic_property_lifts_to_family h hfeq, eventually_all.2 hn, hC, h.map_ne_zero_2 ht₀,
    eventually_all.2 fun s : S => h.mul (c s) t₀] with i hf' hn' hC' t_ne_zero_3 hmul
  intro F _ _ _ hF
  choose M omega1_relation nonvanishing_log_representation frame_derivative_formula using fun s => hn' s F hF
  have hle : ∀ s, ht ![φ i (c s)] ≤ C * (ht (fun t => φ i (a t)) + 1) := fun s =>
    ((hP.part.1 S (Fin 1) (fun j => φ i (c j)) ![φ i (c s)] fun j => Or.inr (Or.inr ⟨s, by simp⟩)).2).trans hC'
  refine ⟨∏ s, M s, Finset.prod_ne_zero_iff.2 fun s _ => omega1_relation s, ?_, ?_⟩
  · rw [Nat.cast_prod, Real.log_prod fun s _ => Nat.cast_ne_zero.2 (omega1_relation s)]
    calc ∑ s, Real.log (M s : ℝ)
        ≤ ∑ s, (n s : ℝ) * finrank ℚ F * (C * (ht (fun t => φ i (a t)) + 1)) :=
          Finset.sum_le_sum fun s _ => (nonvanishing_log_representation s).trans
            (mul_le_mul_of_nonneg_left (hle s) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      _ = finrank ℚ F * ((∑ s, (n s : ℝ)) * C * (ht (fun t => φ i (a t)) + 1)) := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
  · intro v hna
    have logHeight_nat_bound : ∀ m : ℕ, v (m : dual_algebraic_closure_Q) ≤ 1 := fun m =>
      hna.apply_natCast_le_one (by simp) (by simp)
    rw [hf' v]
    set τ : valuation_data_valuation_norm_height_bounds K := ⟨dual_algebraic_closure_Q, φ i, v⟩
    have hT := (hS K T T).1 τ
    have norm_bound_4 : 0 < v ((∏ s, M s : ℕ) : dual_algebraic_closure_Q) :=
      v.pos (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun s _ => omega1_relation s))
    have hMs : ∀ s, v ((∏ s, M s : ℕ) : dual_algebraic_closure_Q) ≤ v (M s : dual_algebraic_closure_Q) := fun s => by
      rw [Nat.cast_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
      exact mul_le_of_le_one_right (v.nonneg _) (Finset.prod_le_one₀ (fun _ _ => v.nonneg _) fun _ _ => logHeight_nat_bound _)
    rcases eq_or_lt_of_le hT.1 with h0 | h_cd_positive
    · rw [← h0, div_zero, mul_zero]
      exact zero_le_one
    rw [← mul_div_assoc, div_le_one h_cd_positive]
    have h_s_le_bound : τ.sup_2 S ≤ τ.sup_2 T / v ((∏ s, M s : ℕ) : dual_algebraic_closure_Q) := by
      refine Real.iSup_le (fun s => ?_) (div_nonneg h_cd_positive.le norm_bound_4.le)
      rw [le_div_iff₀ norm_bound_4]
      have hs : φ i s = φ i (c s) * φ i t₀ := by
        rw [← hmul s]
        congr 1
        exact (div_mul_cancel₀ _ ht₀).symm
      show v (φ i s) * _ ≤ _
      rw [hs, map_mul]
      calc v (φ i (c s)) * v (φ i t₀) * v ((∏ s, M s : ℕ) : dual_algebraic_closure_Q)
          = v ((∏ s, M s : ℕ) : dual_algebraic_closure_Q) * v (φ i (c s)) * v (φ i t₀) := by ring
        _ ≤ v (M s : dual_algebraic_closure_Q) * v (φ i (c s)) * v (φ i t₀) := by gcongr; exact hMs s
        _ ≤ 1 * v (φ i t₀) := by gcongr; exact frame_derivative_formula s v hna
        _ = τ.v (τ.φ t₀) := one_mul _
        _ ≤ τ.sup_2 T := hT.2.2.1 t₀ h_t_zero
    calc v ((∏ s, M s : ℕ) : dual_algebraic_closure_Q) * τ.sup_2 S ≤ v ((∏ s, M s : ℕ) : dual_algebraic_closure_Q) * (τ.sup_2 T / v ((∏ s, M s : ℕ) : dual_algebraic_closure_Q)) :=
          mul_le_mul_of_nonneg_left h_s_le_bound norm_bound_4.le
      _ = τ.sup_2 T := mul_div_cancel₀ _ norm_bound_4.ne'

end bounded_height_framework.scheme_height_bounds.binary_tree
