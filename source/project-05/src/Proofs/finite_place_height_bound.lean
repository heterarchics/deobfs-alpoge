module
public import Proofs.perturbed_ratio_frames
public import Proofs.archimedean_height_bounds_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.schanuel_main_existence_2
open NumberField MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding Height

private theorem finite_place_rational_bound {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (k : ℕ) :
    w (k : F) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    exact (w.add_le _ _).trans (max_le ih (by simp))

private theorem product_of_max_norms_lower_bound {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) :
    1 ≤ product_of_max_norms f g t :=
  Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (le_max_left _ _)

private theorem log_formula_schanuel_main_existence {F κ : Type} [Fintype κ] (f : F → ℝ) (hf : ∀ x, 0 ≤ f x) (g : ℕ) (t : κ → F) :
    Real.log (product_of_max_norms f g t) = g * ∑ q, Real.posLog (f (t q)) := by
  unfold product_of_max_norms
  rw [Real.log_prod fun q _ => (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne', Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Real.log_pow, Real.posLog_eq_log_max_one (hf _)]

private theorem finite_exceptional_places_for_nonvanishing {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra kernel_nonzero
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi kernel_nonzero))

theorem sum_log_weighted_monotone {G : ℕ → ℕ} (hL : size_bound_class.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) {F : Type} [Field F] [NumberField F] {κ : Type}
    [Fintype κ] (t : κ → F) (g m d N A : ℕ) (n : Fin N → ℕ)
    (ht : ∀ q, ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ bounded_height_number_field_structure g μ ∧ aeval (fun _ => t q) μ = 0)
    (hm : 2 ≤ m) (hκ : Fintype.card κ ≤ m) (hg : g ≤ m) (hd : d ≤ m) (hN : N ≤ m) (hn : ∀ j, 0 < n j ∧ n j ≤ m)
    (hA : 1 ≤ A ∧ A ≤ (2 ^ (m + 2) * m ^ 2) ^ m) :
    (∀ v : InfinitePlace F, 1 ≤ (A : ℝ) * product_of_max_norms (fun x => v x) g t ^ d) ∧
    (∀ w : FinitePlace F, 1 ≤ ((∏ j, (w (n j : F))⁻¹) * product_of_max_norms (fun x => w x) g t) ^ d) ∧
    (Function.mulSupport fun w : FinitePlace F =>
      ((∏ j, (w (n j : F))⁻¹) * product_of_max_norms (fun x => w x) g t) ^ d).Finite ∧
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((A : ℝ) * product_of_max_norms (fun x => v x) g t ^ d) +
      ∑ᶠ w : FinitePlace F, Real.log (((∏ j, (w (n j : F))⁻¹) * product_of_max_norms (fun x => w x) g t) ^ d) ≤
      G^[20] (m + finrank ℚ F) := by
  classical
  have hw0 : ∀ (w : FinitePlace F) (x : F), 0 ≤ w x := fun w x => w.1.nonneg x
  have cons_le_sum_pairs : ∀ (v : InfinitePlace F) (x : F), 0 ≤ v x := fun v x => v.1.nonneg x
  have quadratic_form_real_part_nonnegativity : ∀ j, (n j : F) ≠ 0 := fun j => Nat.cast_ne_zero.2 (hn j).1.ne'
  obtain ⟨T, hT⟩ := finite_exceptional_places_for_nonvanishing (Sum.elim (fun j => (n j : F)) t)
  have hwn : ∀ w ∉ T, ∀ j, w (n j : F) = 1 := fun w hw j => hT w hw (Sum.inl j) (quadratic_form_real_part_nonnegativity j)
  have hwt : ∀ w ∉ T, ∀ q, max 1 (w (t q)) = 1 := by
    intro w hw q
    by_cases h : t q = 0
    · simp [h]
    · rw [show w (t q) = 1 from hT w hw (Sum.inr q) h, max_self]
  have hinv : ∀ (w : FinitePlace F) j, 1 ≤ (w (n j : F))⁻¹ := fun w j =>
    (one_le_inv₀ (FinitePlace.pos_iff.2 (quadratic_form_real_part_nonnegativity j))).2 (finite_place_rational_bound w _)
  have hK1 : ∀ w : FinitePlace F, 1 ≤ (∏ j, (w (n j : F))⁻¹) * product_of_max_norms (fun x => w x) g t := fun w =>
    one_le_mul_of_one_le_of_one_le (Finset.one_le_prod₀ fun j _ => hinv w j) (product_of_max_norms_lower_bound _ _ _)
  have opaque_proposition_trivial_proof : ∀ w ∉ T, (∏ j, (w (n j : F))⁻¹) * product_of_max_norms (fun x => w x) g t = 1 := fun w hw => by
    simp [product_of_max_norms, hwn w hw, hwt w hw]
  refine ⟨fun v => one_le_mul_of_one_le_of_one_le (by exact_mod_cast hA.1) (one_le_pow₀ (product_of_max_norms_lower_bound _ _ _)),
    fun w => one_le_pow₀ (hK1 w), ?_, ?_⟩
  · refine T.finite_toSet.subset fun w hw => ?_
    by_contra h_w_mem_t
    exact hw (by simp only [opaque_proposition_trivial_proof w h_w_mem_t, one_pow])
  have toT : ∀ φ : FinitePlace F → ℝ, (∀ w ∉ T, φ w = 0) → ∑ᶠ w, φ w = ∑ w ∈ T, φ w := fun φ h =>
    finsum_eq_sum_of_support_subset φ fun w hw => by
      by_contra h_w_mem_t
      exact hw (h w h_w_mem_t)
  have theta_in_nonunits : ∀ f : F → ℝ, 0 < product_of_max_norms f g t := fun f => lt_of_lt_of_le one_pos (product_of_max_norms_lower_bound _ _ _)
  have intertwining_structured_decomposition_partition_3 : ∀ w ∉ T, ∀ q, Real.posLog (w (t q)) = 0 := fun w hw q => by
    rw [Real.posLog_eq_log_max_one (hw0 w _), hwt w hw q, Real.log_one]
  have h_infinite_place_prop_2 : ∀ v : InfinitePlace F, Real.log ((A : ℝ) * product_of_max_norms (fun x => v x) g t ^ d) =
      Real.log A + d * (g * ∑ q, Real.posLog (v (t q))) := fun v => by
    rw [Real.log_mul (Nat.cast_pos.2 (by omega)).ne' (pow_pos (theta_in_nonunits _) _).ne', Real.log_pow,
      log_formula_schanuel_main_existence (fun x => v x) (fun x => cons_le_sum_pairs v x)]
  have h_forall_finite_place : ∀ w : FinitePlace F, Real.log (((∏ j, (w (n j : F))⁻¹) * product_of_max_norms (fun x => w x) g t) ^ d) =
      d * (∑ j, Real.log (w (n j : F))⁻¹ + g * ∑ q, Real.posLog (w (t q))) := fun w => by
    rw [Real.log_pow, Real.log_mul (lt_of_lt_of_le one_pos (Finset.one_le_prod₀ fun j _ => hinv w j)).ne'
      (theta_in_nonunits _).ne', Real.log_prod fun j _ => (inv_pos.2 (FinitePlace.pos_iff.2 (quadratic_form_real_part_nonnegativity j))).ne',
      log_formula_schanuel_main_existence (fun x => w x) (fun x => hw0 w x)]
  rw [finsum_congr h_forall_finite_place, Finset.sum_congr rfl fun v _ => by rw [h_infinite_place_prop_2 v]]
  rw [toT _ fun w hw => by simp [hwn w hw, intertwining_structured_decomposition_partition_3 w hw]]
  have hq : ∀ q, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v (t q)) + ∑ w ∈ T, Real.posLog (w (t q)) ≤
      2 * (g + 1) * finrank ℚ F := fun q => by
    obtain ⟨μ, hμ, hb, hr⟩ := ht q
    have h := valuation_height_bounds_4.derivations_and_power_series_independence.schmidt_bunnell_jacobian.algebraic_element_log_height_bound μ hμ hb (t q) hr
    rwa [NumberField.logHeight₁_eq, toT _ fun w hw => intertwining_structured_decomposition_partition_3 w hw q] at h
  have hj : ∀ j, ∑ w ∈ T, Real.log (w (n j : F))⁻¹ = finrank ℚ F * Real.log (n j) := fun j => by
    have one_mem_n : (1 : ℝ) ≤ n j := by exact_mod_cast (hn j).1
    have h1 := NumberField.logHeight₁_eq ((n j : F)⁻¹)
    rw [Height.logHeight₁_inv, NumberField.logHeight₁_eq] at h1
    have e1 : ∀ v : InfinitePlace F, Real.posLog (v (n j : F)) = Real.log (n j) := fun v => by
      rw [InfinitePlace.map_natCast, Real.posLog_eq_log_max_one (by positivity), max_eq_right one_mem_n]
    have e2 : ∀ v : InfinitePlace F, Real.posLog (v (n j : F)⁻¹) = 0 := fun v => by
      rw [map_inv₀, InfinitePlace.map_natCast, Real.posLog_eq_log_max_one (by positivity),
        max_eq_left (inv_le_one_of_one_le₀ one_mem_n), Real.log_one]
    have eval_rename_sum_inr_eq_aeval_map : ∀ w : FinitePlace F, Real.posLog (w (n j : F)) = 0 := fun w => by
      rw [Real.posLog_eq_log_max_one (hw0 w _), max_eq_left (finite_place_rational_bound w _), Real.log_one]
    have bounded_rational_projection_from_linear_map : ∀ w : FinitePlace F, Real.posLog (w (n j : F)⁻¹) = Real.log (w (n j : F))⁻¹ := fun w => by
      rw [map_inv₀, Real.posLog_eq_log_max_one (inv_nonneg.2 (hw0 w _)), max_eq_right (hinv w j)]
    simp only [e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, mul_zero, Finset.sum_const_zero, finsum_zero, add_zero, zero_add] at h1
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at h1
    rw [← toT _ fun w hw => by rw [hwn w hw j, inv_one, Real.log_one]]
    exact h1.symm
  have s1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log A + d * (g * ∑ q, Real.posLog (v (t q)))) =
      finrank ℚ F * Real.log A + d * g * ∑ q, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v (t q)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun v _ => by ring
  have s2 : ∑ w ∈ T, (d : ℝ) * (∑ j, Real.log (w (n j : F))⁻¹ + g * ∑ q, Real.posLog (w (t q))) =
      d * ∑ j, ∑ w ∈ T, Real.log (w (n j : F))⁻¹ + d * g * ∑ q, ∑ w ∈ T, Real.posLog (w (t q)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun w _ => by ring
  rw [s1, s2, Finset.sum_congr rfl fun j _ => hj j]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have exponential_inverse_for_level_two : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hD0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hgm : (g : ℝ) ≤ m := by exact_mod_cast hg
  have hdm : (d : ℝ) ≤ m := by exact_mod_cast hd
  have h_card_le_m_2 : (Fintype.card κ : ℝ) ≤ m := by exact_mod_cast hκ
  have mem_adjoin_inverse_eval : (N : ℝ) ≤ m := by exact_mod_cast hN
  have hsq : ∑ q, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v (t q)) +
      ∑ q, ∑ w ∈ T, Real.posLog (w (t q)) ≤ m * (2 * (m + 1) * finrank ℚ F) := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun q _ => hq q).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    gcongr
  have h_log_decomposition : Real.log m ≤ m := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hsn : ∑ j, (finrank ℚ F : ℝ) * Real.log (n j) ≤ m * (finrank ℚ F * m) := by
    refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (?_ : Real.log (n j) ≤ m) hD0).trans ?_
    · have h1 : (0 : ℝ) < n j := Nat.cast_pos.2 (hn j).1
      have h2 : (n j : ℝ) ≤ m := by exact_mod_cast (hn j).2
      exact (Real.log_le_log h1 h2).trans h_log_decomposition
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      gcongr
  have height_log_bound_2 : Real.log A ≤ m * (3 * m + 2) := by
    have h1 : (0 : ℝ) < A := Nat.cast_pos.2 (by omega)
    have h2 : (A : ℝ) ≤ ((2 : ℝ) ^ (m + 2) * (m : ℝ) ^ 2) ^ m := by exact_mod_cast hA.2
    have hm1 : (0 : ℝ) < m := by linarith
    refine (Real.log_le_log h1 h2).trans ?_
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have linear_le_tower : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left linear_le_tower (by linarith : (0 : ℝ) ≤ m + 2)]
  have main_theorem_assembly_3 : (0 : ℝ) ≤ d * g := by positivity
  have hbound : (finrank ℚ F : ℝ) * Real.log A + d * g * ∑ q, ∑ v : InfinitePlace F, (v.mult : ℝ) *
      Real.posLog (v (t q)) + (d * ∑ j, (finrank ℚ F : ℝ) * Real.log (n j) +
      d * g * ∑ q, ∑ w ∈ T, Real.posLog (w (t q))) ≤ finrank ℚ F * (5 * (m + 2) ^ 4) := by
    have a1 := mul_le_mul_of_nonneg_left height_log_bound_2 hD0
    have a2 : (d : ℝ) * g * (∑ q, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v (t q)) +
        ∑ q, ∑ w ∈ T, Real.posLog (w (t q))) ≤ m * m * (m * (2 * (m + 1) * finrank ℚ F)) :=
      (mul_le_mul_of_nonneg_left hsq main_theorem_assembly_3).trans (by gcongr)
    have a3 : (d : ℝ) * ∑ j, (finrank ℚ F : ℝ) * Real.log (n j) ≤ m * (m * (finrank ℚ F * m)) :=
      (mul_le_mul_of_nonneg_left hsn (Nat.cast_nonneg _)).trans (by gcongr)
    have a_le_t_minus_invR_times_J_with_Q : m * (3 * m + 2) + m * m * (m * (2 * (m + 1))) + m * (m * m) ≤ 5 * ((m : ℝ) + 2) ^ 4 := by
      nlinarith [pow_nonneg hm0 2, pow_nonneg hm0 3, pow_nonneg hm0 4]
    have ackermann_bound_by_A := mul_le_mul_of_nonneg_left a_le_t_minus_invR_times_J_with_Q hD0
    nlinarith [a1, a2, a3, ackermann_bound_by_A]
  refine hbound.trans ?_
  have hD : 1 ≤ finrank ℚ F := Module.finrank_pos
  have logHeight_nat_bound : finrank ℚ F * (5 * (m + 2) ^ 4) ≤ G^[20] (m + finrank ℚ F) := by
    set D := finrank ℚ F
    have e : (D + (m + 2)) ^ 5 = 5 * D * (m + 2) ^ 4 + (D ^ 5 + 5 * D ^ 4 * (m + 2) + 10 * D ^ 3 * (m + 2) ^ 2 +
        10 * D ^ 2 * (m + 2) ^ 3 + (m + 2) ^ 5) := by ring
    have fiber_product_construction : id ≤ G := fun b => (show b ≤ (b + 2) ^ (b + 2) from
      (Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)
    calc D * (5 * (m + 2) ^ 4) = 5 * D * (m + 2) ^ 4 := by ring
      _ ≤ (D + (m + 2)) ^ 5 := by rw [e]; exact Nat.le_add_right _ _
      _ = (m + D + 2) ^ 5 := by ring
      _ ≤ (m + D + 2) ^ (m + D + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (m + D) := hG.2 (m + D)
      _ ≤ G^[20] (m + D) := by
        rw [show 20 = 19 + 1 from rfl, Function.iterate_succ_apply]
        exact Function.id_le_iterate_of_id_le fiber_product_construction 19 (G (m + D))
  exact_mod_cast logHeight_nat_bound

end valuation_height_bounds_4.derivation_height_main.schanuel_main_existence_2
