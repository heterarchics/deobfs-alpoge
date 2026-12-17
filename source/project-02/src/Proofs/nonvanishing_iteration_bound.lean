module
public import Proofs.growth_function_iterates
public import Proofs.abc_height_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness
open bounded_height_framework.height_bound_counting_lift bounded_height_framework.height_bound_valuation_framework Real

namespace iterate_bound_nonvanishing

variable {a : ℕ} {G G' : ℕ → ℕ}

theorem tower_inequalities (hS : matrix_reduction_step a G G') {g j s : ℕ} (hs : G'^[(j + 1) * G' g] g ≤ s) :
    G^[2 * (j + 1) * G g] g ≤ s ∧ G (G g) ≤ s ∧ 2 * (j + 1) * g ≤ s ∧ 1 ≤ G g := by
  have hG := hS.1
  have h1 : G g ≤ G' g := by simpa using hS.le (i := 1) (by norm_num) (le_refl g)
  have h2 : g ≤ G g := by have := hG.c_plus_8_le_C g; omega
  have hpos : 1 ≤ G g := by have := hG.c_plus_8_le_C g; omega
  have h3 : 2 * (j + 1) * G g ≤ 99 * ((j + 1) * G' g) :=
    calc 2 * (j + 1) * G g = 2 * ((j + 1) * G g) := by ring
      _ ≤ 99 * ((j + 1) * G' g) := Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_left _ h1)
  have h_pos_zero_two : G^[2 * (j + 1) * G g] g ≤ s := (hS.lift_iterate_monotone h3 g).trans hs
  refine ⟨h_pos_zero_two, ?_, ?_, hpos⟩
  · have h4 : G^[2] g ≤ G^[2 * (j + 1) * G g] g :=
      hG.iterate_monotone_teichmuller_lift_construction_3 (Nat.le_mul_of_pos_right _ hpos |>.trans' (by omega)) le_rfl
    exact h4.trans h_pos_zero_two
  · exact (Nat.mul_le_mul_left (2 * (j + 1)) h2).trans
      ((Nat.le_add_left _ _).trans ((hG.iterate_growth_bound_growing_function_iteration_bounds _ g).trans h_pos_zero_two))

theorem exists_nonvanishing_aeval (hG : admissible_growth a G) {g s : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hT : pair_transcendence_condition a P T) (hP : pair_good_condition g P T) (hs : G (G g) ≤ s) {F : Type} [Field F] {z : pointed_stalk_hom P.K F}
    (hz : exponent_bound_membership s (P.x ∘ T) z) : ∃ j, aeval (z.val ∘ P.x) (P.g j) ≠ 0 := by
  obtain ⟨j, hj⟩ := P.proper
  refine ⟨j, ?_⟩
  have hg : g ≤ s := le_trans (by have := hG.c_plus_8_le_C g; have := hG.c_plus_8_le_C (G g); omega) hs
  have hx : ∀ b, P.x b ∈ z.A := fun b =>
    hz _ (distance_completeness.schwarz_lemma_height_bounds.evaluation_divisibility_monotone hg (hP.2.2.1 b))
  have hq : bounded_rational_expression g P.x (aeval P.x (P.g j)) :=
    ⟨P.g j, 1, hP.2.2.2 j, ⟨by simp, by simp [MvPolynomial.support_one, Nat.one_le_two_pow]⟩, by simp, by simp⟩
  have hcard : Fintype.card (Fin (P.M + 1)) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    have := hT.2.2
    nlinarith
  have ha : bounded_dependence_with_constant (G g) (P.x ∘ T) (aeval P.x (P.g j)) :=
    (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot g (Fin (P.M + 1)) P.x _ hcard hP.2.2.1 hq
  have h0 : z.val (aeval P.x (P.g j)) ≠ 0 := left_ne_zero_of_mul_eq_one (hG.ring_hom_invertible_nonzero hT.1.1 hs hz ha hj)
  rwa [(error_bound_with_log_factor.val_respects_aeval z P.x hx (P.g j)).2] at h0

end iterate_bound_nonvanishing

open iterate_bound_nonvanishing in
theorem conditional_transfer_with_extra_hypothesis_transcendence_degree_height_bounds_2 : iterate_bound_nonvanishing := by
  intro hPL hC a G G' hS h_weighted_homog_sum h_analytic_6 g j s N E P T m k r f hT h_witness_117 hD hf rational_in_zmultiples_implies_zero hs F _ _ z hz
  have hG := hS.1
  obtain ⟨h_pos_zero_two, h_good_seq, hjs, wronskian_valuation_bounds⟩ := tower_inequalities hS hs
  have h_q_2 : G g ≤ s := le_trans (by have := hG.c_plus_8_le_C (G g); omega) h_good_seq
  obtain ⟨-, hb, -, hN, -⟩ := hPL F
  obtain ⟨j₁, hj₁⟩ : ∃ j₁, j₁ + 1 = 2 * (j + 1) * G g :=
    ⟨_, Nat.sub_add_cancel (Nat.mul_pos (by omega) wronskian_valuation_bounds : 0 < 2 * (j + 1) * G g)⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  set a1 : valuation_subring_data_reduced_basis_valuation F → ℝ := fun w => log (⨆ i, w.norm (z.val (f i)))
  set a2 : valuation_subring_data_reduced_basis_valuation F → ℝ := fun w => log (⨆ b, w.norm (z.val (P.x b)))
  set c : valuation_subring_data_reduced_basis_valuation F → ℝ := fun w =>
    ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
  set mt : valuation_subring_data_reduced_basis_valuation F → ℝ := fun w => place_weight_height_bound_valuation_framework P (z.val ∘ P.x) w
  set B : valuation_subring_data_reduced_basis_valuation F → ℝ := fun w => log (w.bound N)
  have hloc : ∀ w : valuation_subring_data_reduced_basis_valuation F, ∃ u, base_change_fiber_data s P T u ∧ a1 w - k * a2 w ≤
      m * (log (w.norm (z.val (P.determinant_ratio u))) - cone_relative_height w (z.val ∘ u) + mt w) + (m + 1) * B w +
        c w / ((j₁ : ℝ) + 1) :=
    fun w => h_analytic_6 g j₁ s N E P T m k r f hT h_witness_117 hD hf rational_in_zmultiples_implies_zero (by rw [hj₁]; exact h_pos_zero_two) F z w hz
  obtain ⟨-, h_second_component⟩ := h_weighted_homog_sum g P T m k r f hT h_witness_117 hD
  obtain ⟨hcf, hcs⟩ := h_second_component F z (distance_completeness.schwarz_lemma_height_bounds.condition_antitone_in_exponent h_q_2 hz.lifted_polynomial)
  have hcs' : ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := hcs
  have imaginary_part_inequality : a1.support.Finite ∧ ∑ᶠ w, a1 w = logHeight (z.val ∘ f) := finsupp_height_abc.log_height_as_finsupp_sum hPL (z.val ∘ f)
  have main_implication_one_holds_number_theoretic_transfer : a2.support.Finite ∧ ∑ᶠ w, a2 w = logHeight (z.val ∘ P.x) :=
    finsupp_height_abc.log_height_as_finsupp_sum hPL (z.val ∘ P.x)
  have support_finite_7 : mt.support.Finite :=
    finsupp_height_abc.support_finite hC P _ (exists_nonvanishing_aeval hG hT h_witness_117.1 h_good_seq hz.lifted_polynomial)
  have h_sum_eq_weighted : ∑ᶠ w, mt w = finrank ℚ F * P.height_from_valuations (z.val ∘ P.x) := finsupp_height_abc.finsupp_sum_eq_weighted hC P _
  have hBf : B.support.Finite := finsupp_height_abc.log_bound_support_finite hPL _
  have hX : 0 ≤ logHeight (z.val ∘ P.x) := by
    refine distance_completeness.schwarz_lemma_height_bounds.log_height_nonneg_schwarz_lemma_height_bounds hPL _ 0 ?_
    show z.val (P.x 0) = 1
    rw [P.x_zero, error_bound_with_log_factor.val_agrees_with_phi_height_bound_roth_theorem_2 z (one_mem _)]
    exact map_one z.φ
  have log_bound_4 : 0 ≤ log ((N : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast N.one_le)
  set S := a1.support ∪ a2.support ∪ c.support ∪ mt.support ∪ B.support with hSd
  have h_finite_6 : S.Finite := (((imaginary_part_inequality.1.union main_implication_one_holds_number_theoretic_transfer.1).union hcf).union support_finite_7).union hBf
  have norm_nonneg_z : ∀ w, w ∉ S → a1 w = 0 ∧ a2 w = 0 ∧ c w = 0 ∧ mt w = 0 ∧ B w = 0 := fun w hw => by
    simp only [hSd, Set.mem_union, Function.mem_support, not_or, not_not] at hw
    tauto
  have e1 : ∑ w ∈ h_finite_6.toFinset, a1 w = logHeight (z.val ∘ f) := by
    rw [← finsupp_height_abc.finsupp_sum_eq_finset_sum_finsupp_height_abc h_finite_6 fun w hw => (norm_nonneg_z w hw).1]
    exact imaginary_part_inequality.2
  have e2 : ∑ w ∈ h_finite_6.toFinset, a2 w = logHeight (z.val ∘ P.x) := by
    rw [← finsupp_height_abc.finsupp_sum_eq_finset_sum_finsupp_height_abc h_finite_6 fun w hw => (norm_nonneg_z w hw).2.1]
    exact main_implication_one_holds_number_theoretic_transfer.2
  have eval_one_neg_three_sum_twelve : ∑ w ∈ h_finite_6.toFinset, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := by
    rw [← finsupp_height_abc.finsupp_sum_eq_finset_sum_finsupp_height_abc h_finite_6 fun w hw => (norm_nonneg_z w hw).2.2.1]
    exact hcs'
  have eval_one_plus_three_sum_twelve : ∑ w ∈ h_finite_6.toFinset, mt w = finrank ℚ F * P.height_from_valuations (z.val ∘ P.x) := by
    rw [← finsupp_height_abc.finsupp_sum_eq_finset_sum_finsupp_height_abc h_finite_6 fun w hw => (norm_nonneg_z w hw).2.2.2.1]
    exact h_sum_eq_weighted
  have eval_zero_neg_poly_eq_t_minus_three_sq : ∑ w ∈ h_finite_6.toFinset, B w = 2 * finrank ℚ F * log ((N : ℕ) : ℝ) := by
    rw [← finsupp_height_abc.finsupp_sum_eq_finset_sum_finsupp_height_abc h_finite_6 fun w hw => (norm_nonneg_z w hw).2.2.2.2]
    exact hN N
  set partial_sum_of_derivative_norms := logHeight (z.val ∘ f)
  set X := logHeight (z.val ∘ P.x)
  set matrix_product_identity_implication := P.height_from_valuations (z.val ∘ P.x)
  set d : ℝ := (finrank ℚ F : ℝ)
  have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have left_kernel_of_one_minus_eps : (j₁ : ℝ) + 1 = 2 * ((j : ℝ) + 1) * G g := by exact_mod_cast hj₁
  have norm_pos_x : (0 : ℝ) < G g := by exact_mod_cast wronskian_valuation_bounds
  have degree_bound_eq_2 : (∑ w ∈ h_finite_6.toFinset, c w) / ((j₁ : ℝ) + 1) ≤ (d + X) / (2 * ((j : ℝ) + 1)) := by
    rw [left_kernel_of_one_minus_eps, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (∑ w ∈ h_finite_6.toFinset, c w) * (2 * ((j : ℝ) + 1)) ≤ G g * (d + X) * (2 * ((j : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right eval_one_neg_three_sum_twelve (by positivity)
      _ = (d + X) * (2 * ((j : ℝ) + 1) * G g) := by ring
  have hh : 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) = 1 / ((j : ℝ) + 1) := by
    rw [← add_div, div_eq_div_iff (by positivity) hj0.ne']
    ring
  have submodule_inclusion : 1 / (2 * ((j : ℝ) + 1)) * X + 1 / (2 * ((j : ℝ) + 1)) * X = 1 / ((j : ℝ) + 1) * X := by
    rw [← add_mul, hh]
  have he1 : 1 / (2 * ((j : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    linarith
  have hed : 1 / (2 * ((j : ℝ) + 1)) * d ≤ d := mul_le_of_le_one_left hd.le he1
  have h_div_split : (d + X) / (2 * ((j : ℝ) + 1)) = 1 / (2 * ((j : ℝ) + 1)) * d + 1 / (2 * ((j : ℝ) + 1)) * X := by
    ring
  have term_kwanss : 0 ≤ d * log ((N : ℕ) : ℝ) := mul_nonneg hd.le log_bound_4
  have heX : 0 ≤ 1 / (2 * ((j : ℝ) + 1)) * X := mul_nonneg (by positivity) hX
  have h_deriv_continuous : X / d * d = X := div_mul_cancel₀ X hd.ne'
  rcases Nat.eq_zero_or_pos m with h0 | floor_log_pos
  ·
    have hm0 : (m : ℝ) = 0 := by exact_mod_cast h0
    have hsum : ∑ w ∈ h_finite_6.toFinset, (a1 w - k * a2 w) ≤
        ∑ w ∈ h_finite_6.toFinset, (B w + c w / ((j₁ : ℝ) + 1)) :=
      Finset.sum_le_sum fun w _ => by
        obtain ⟨u, -, hw⟩ := hloc w
        simp only [hm0, zero_mul, zero_add, one_mul] at hw
        exact hw
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, e1, e2, eval_zero_neg_poly_eq_t_minus_three_sq] at hsum
    have key : partial_sum_of_derivative_norms ≤ k * X + 1 / ((j : ℝ) + 1) * X + d + 2 * d * log ((N : ℕ) : ℝ) := by linarith
    rw [div_le_iff₀ hd]
    calc partial_sum_of_derivative_norms ≤ k * X + 1 / ((j : ℝ) + 1) * X + d + 2 * d * log ((N : ℕ) : ℝ) := key
      _ = (k + 1 / ((j : ℝ) + 1)) * (X / d * d) + (2 * log ((N : ℕ) : ℝ) + 1) * d := by rw [h_deriv_continuous]; ring
      _ = _ := by rw [hm0]; ring
  ·
    have hM1 : (1 : ℝ) ≤ m := by exact_mod_cast floor_log_pos
    have hM : (0 : ℝ) < m := by linarith
    set ℓ : valuation_subring_data_reduced_basis_valuation F → ℝ := fun w => (a1 w - k * a2 w - c w / ((j₁ : ℝ) + 1)) / m - mt w with h_has_deriv_at_2
    have nonneg_l : ∀ w, w ∉ S → ℓ w = 0 := fun w hw => by
      obtain ⟨h1, h2, h3, h4, -⟩ := norm_nonneg_z w hw
      simp only [h_has_deriv_at_2, h1, h2, h3, h4]
      ring
    have orthogonality : ℓ.support.Finite := h_finite_6.subset fun w hw => by
      by_contra hn
      exact hw (nonneg_l w hn)
    have hbound : ∀ w : valuation_subring_data_reduced_basis_valuation F, ∃ u, base_change_fiber_data s P T u ∧
        ℓ w ≤ log (w.norm (z.val (P.determinant_ratio u))) - cone_relative_height w (z.val ∘ u) + log (w.bound (N * N)) := by
      intro w
      obtain ⟨u, hu, hw⟩ := hloc w
      refine ⟨u, hu, ?_⟩
      obtain ⟨hB1, b_le_approximation, -⟩ := hb w N N
      have hB0 : 0 ≤ B w := Real.log_nonneg hB1
      have h_lin_form_bound : log (w.bound (N * N)) = 2 * B w := by
        rw [b_le_approximation, Real.log_mul (by linarith) (by linarith)]
        ring
      have bw_one_le_m : B w * 1 ≤ B w * m := mul_le_mul_of_nonneg_left hM1 hB0
      rw [h_lin_form_bound]
      simp only [h_has_deriv_at_2]
      rw [sub_le_iff_le_add, div_le_iff₀ hM]
      linarith
    have hl := hz.frames (N * N) ℓ orthogonality hbound
    rw [finsupp_height_abc.finsupp_sum_eq_finset_sum_finsupp_height_abc h_finite_6 nonneg_l] at hl
    have hsplit : ∑ w ∈ h_finite_6.toFinset, ℓ w =
        (partial_sum_of_derivative_norms - k * X - (∑ w ∈ h_finite_6.toFinset, c w) / ((j₁ : ℝ) + 1)) / m - d * matrix_product_identity_implication := by
      rw [← e1, ← e2, ← eval_one_plus_three_sum_twelve]
      simp only [h_has_deriv_at_2, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    have hNN : log (((N * N : ℕ+) : ℕ) : ℝ) = 2 * log ((N : ℕ) : ℝ) := by
      have valuation_bound_submodule_2 : ((N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
      rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul valuation_bound_submodule_2 valuation_bound_submodule_2]
      ring
    rw [hsplit, hNN] at hl
    have q_bracket_bound : partial_sum_of_derivative_norms - k * X - (∑ w ∈ h_finite_6.toFinset, c w) / ((j₁ : ℝ) + 1) ≤
        (d * matrix_product_identity_implication + 1 / ((s : ℝ) + 1) * X + E + 2 * d * (2 * log ((N : ℕ) : ℝ))) * m := by
      rw [← div_le_iff₀ hM]
      linarith
    have hb' : (m : ℝ) / ((s : ℝ) + 1) ≤ 1 / (2 * ((j : ℝ) + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : ((2 * (j + 1) * g : ℕ) : ℝ) ≤ s := by exact_mod_cast hjs
      have h2 : (m : ℝ) ≤ g := by exact_mod_cast (by have := h_witness_117.2.1; omega : m ≤ g)
      push_cast at h1
      nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * ((j : ℝ) + 1))]
    have b_bound : (m : ℝ) / ((s : ℝ) + 1) * X ≤ 1 / (2 * ((j : ℝ) + 1)) * X := mul_le_mul_of_nonneg_right hb' hX
    have h_dvd_count : 1 / ((s : ℝ) + 1) * X * m = (m : ℝ) / ((s : ℝ) + 1) * X := by ring
    have hmN : 0 ≤ (m : ℝ) * (d * log ((N : ℕ) : ℝ)) := mul_nonneg hM.le term_kwanss
    have key : partial_sum_of_derivative_norms ≤ m * matrix_product_identity_implication * d + (k + 1 / ((j : ℝ) + 1)) * X + m * E +
        (4 * m + 2) * log ((N : ℕ) : ℝ) * d + d := by
      linarith
    have disc_formula : m * E / d * d = m * E := div_mul_cancel₀ _ hd.ne'
    rw [div_le_iff₀ hd]
    calc partial_sum_of_derivative_norms ≤ m * matrix_product_identity_implication * d + (k + 1 / ((j : ℝ) + 1)) * X + m * E + (4 * m + 2) * log ((N : ℕ) : ℝ) * d + d := key
      _ = m * matrix_product_identity_implication * d + (k + 1 / ((j : ℝ) + 1)) * (X / d * d) + m * E / d * d +
          (4 * m + 2) * log ((N : ℕ) : ℝ) * d + d := by rw [h_deriv_continuous, disc_formula]
      _ = _ := by ring

end bounded_height_framework.transcendence_degree_height_bounds
