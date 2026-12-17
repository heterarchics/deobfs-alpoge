import Proofs.adapted_derivation_kernel
import Proofs.valuation_ring_hom_props_3
import Proofs.proposition_implication_holds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results

open Module reduced_basis_valuation

namespace power_condition

theorem quadratic_inequality_coefficient_comparison {s u c : ℝ} (h : ∀ n : ℕ, s * n ^ 2 ≤ u * n ^ 2 + c * (n + 1)) : s ≤ u := by
  by_contra hs
  have hd : 0 < s - u := sub_pos.mpr (not_le.mp hs)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * |c| / (s - u))
  rw [div_lt_iff₀ hd] at hn
  have h1 := h (n + 1)
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h2 : c * (n + 1 + 1) ≤ |c| * (2 * (n + 1)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c))
  have h3 := mul_lt_mul_of_pos_right (show 2 * |c| < (n + 1) * (s - u) by linarith) (show (0 : ℝ) < n + 1 by linarith)
  push_cast at h1
  linarith

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem of_target {ν : ring_hom_data L t → F → NNReal} {V : Submodule Ω F} (h0 : volume_of_submodule ν (⊥ : Submodule Ω F) = 0)
    (hV : 0 < finrank Ω V) {η a₀ : ℝ} (hη : 0 < η) (h : lipschitz_volume_bound ν V a₀) : ∃ a ≤ a₀, lipschitz_volume_bound ν V a ∧ ¬lipschitz_volume_bound ν V (a - η) := by
  by_contra hc
  push Not at hc
  have all : ∀ n : ℕ, lipschitz_volume_bound ν V (a₀ - n * η) := fun n => by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have := hc _ (sub_le_self _ (by positivity)) ih
      convert this using 1
      push_cast
      ring
  have r : (0 : ℝ) < η * finrank Ω V := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((volume_of_submodule ν V + a₀ * finrank Ω V) / (η * finrank Ω V))
  have := all n ⊥ bot_le
  rw [div_lt_iff₀ r] at hn
  rw [h0, finrank_bot] at this
  push_cast at this
  linarith

theorem valuation_property_monotone {ν : ring_hom_data L t → F → NNReal} {V : Submodule Ω F} [FiniteDimensional Ω V] {a a' : ℝ} (h : lipschitz_volume_bound ν V a)
    (ha : a ≤ a') : lipschitz_volume_bound ν V a' := fun W hW => by
  have r : (finrank Ω W : ℝ) ≤ finrank Ω V := by exact_mod_cast Submodule.finrank_mono hW
  have := h W hW
  nlinarith

theorem valuation_submodule_transfer_derivation_kernel_and_adapted_submodules {ν : ring_hom_data L t → F → NNReal} {U V : Submodule Ω F} [FiniteDimensional Ω V] {a η : ℝ} (hη : 0 ≤ η)
    (h : lipschitz_volume_bound ν V a) (hU : U ≤ V) (hd : volume_of_submodule ν V - volume_of_submodule ν U ≤ -((a - η) * (finrank Ω V - finrank Ω U))) :
    lipschitz_volume_bound ν U (a + η * finrank Ω V) := fun W hW => by
  have := Submodule.finiteDimensional_of_le hU
  rcases hW.eq_or_lt with rfl | hW'
  · simp
  have r : (finrank Ω W : ℝ) + 1 ≤ finrank Ω U := by exact_mod_cast Submodule.finrank_lt_finrank_of_lt hW'
  have h1 := h W (hW.trans hU)
  have h2 : 0 ≤ η * finrank Ω U := by positivity
  have h3 := mul_le_mul_of_nonneg_left r (show 0 ≤ η * finrank Ω V by positivity)
  linarith

variable (C : derivation_interpolation_data L F t)

structure valuation_system_axioms : Prop where
  cl : conjecture_bundle_reduced_basis_valuation
  two : 2 ≤ genus_2 Ω F
  dl : height_function_structure_reduced_basis_valuation L t F F F
  ad : ∀ n ≥ (1 : ℤ), admissible_norm (C.ν n) (bounded_element_submodule Ω (n • C.X.K))
  bot : ∀ n ≥ (1 : ℤ), volume_of_submodule (C.ν n) (⊥ : Submodule Ω F) = 0
  mul : ∀ b, ∀ n ≥ (0 : ℤ), ∀ q ∈ bounded_element_submodule Ω C.X.K, ∀ q' ∈ bounded_element_submodule Ω (n • C.X.K),
    C.ν (n + 1) b (q * q') ≤ C.ν 1 b q * C.ν n b q'
  deg : ∀ n ≥ (1 : ℤ), volume_of_submodule (C.ν n) (bounded_element_submodule Ω (n • C.X.K)) = C.la + n * (n - 1) / 2 * C.scaled_la_minus_delta

structure good_function_structure_probabilistic_independence_bounds (m : ℤ) (B : divisor_data Ω F) (c : ℝ) : Prop where
  one : 1 ≤ m
  le : B ≤ m • C.X.K
  deg : 6 * (genus_2 Ω F : ℤ) - 6 ≤ B.degree_2
  effective_hilbert_nullstellensatz_char_zero_reduction_valuation : lipschitz_volume_bound (C.ν m) (bounded_element_submodule Ω B) c

def valuation_step_increment (D : divisor_data Ω F) (a : ℝ) : Prop := ∀ m B c, good_function_structure_probabilistic_independence_bounds C m B c → good_function_structure_probabilistic_independence_bounds C (m + 1) (B + D) (c + a)

def growth_param_conditions (D : divisor_data Ω F) (s : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, s * n ^ 2 ≤ 2 * volume_of_submodule (C.ν (3 + n)) (bounded_element_submodule Ω ((3 : ℤ) • C.X.K + (n : ℤ) • D)) + c * (n + 1)

variable {C}

theorem growth_param_conditions.mono {D : divisor_data Ω F} {s s' : ℝ} (h : growth_param_conditions C D s) (hs : s' ≤ s) : growth_param_conditions C D s' :=
  h.imp fun _ hc n => (mul_le_mul_of_nonneg_right hs (by positivity)).trans (hc n)

theorem valuation_step_increment.ultrafilter_prod {D B : divisor_data Ω F} {a c : ℝ} {m : ℤ} (h : valuation_step_increment C D a) (hB : good_function_structure_probabilistic_independence_bounds C m B c) (n : ℕ) :
    good_function_structure_probabilistic_independence_bounds C (m + n) (B + (n : ℤ) • D) (c + n * a) := by
  induction n with
  | zero => simpa using hB
  | succ n ih =>
    convert h _ _ _ ih using 1
    · push_cast
      ring
    · push_cast
      module
    · push_cast
      ring

variable [alg_closed_char_zero_with_transcendental_ext Ω F] (h : valuation_system_axioms C)
include h

theorem valuation_system_axioms.approximation_from_submodule {V : Submodule Ω F} {D : divisor_data Ω F} {a : ℝ} (hV : V ≠ ⊥) (hF : independent_pair_structure V D) (hD : D ≤ C.X.K)
    (hN : lipschitz_volume_bound (C.ν 1) V a) : valuation_step_increment C D a := fun m B c hB => by
  have d0 := derivation_nonneg h.cl (ne_bot_of_le_ne_bot hV hF.1)
  have d1 := degree_monotone_subspace hD
  have d2 := hB.deg
  have d3 := h.two
  have m1 := hB.one
  rw [h.cl.rank_formula_3] at d1
  have le : B + D ≤ (m + 1) • C.X.K := by
    rw [add_smul, one_smul]
    exact add_le_add hB.le hD
  refine ⟨by omega, le, by rw [divisor_data.add_is_additive]; omega, ?_⟩
  have e : Submodule.map₂ (LinearMap.mul Ω F) V (bounded_element_submodule Ω B) = bounded_element_submodule Ω (B + D) := by
    rw [← Submodule.mul_eq_map₂, hF.mul h.cl C.X (by omega), add_comm]
  have hK := hF.1.trans (frame_rank_monotone h.cl.valuation_ring_membership hD)
  have hm := frame_rank_monotone h.cl.valuation_ring_membership hB.le
  rw [← e, add_comm c]
  exact h.dl.tensor _ _ _ _ _ _ _ _ (h.dl.sub _ _ _ (h.ad 1 le_rfl) (by rwa [one_smul])) (h.dl.sub _ _ _ (h.ad m m1) hm)
    (h.dl.sub _ _ _ (h.ad (m + 1) (by omega)) (e ▸ frame_rank_monotone h.cl.valuation_ring_membership le))
    (fun b v frame_derivative_formula v' hv' => h.mul b m (by omega) v (hK frame_derivative_formula) v' (hm hv')) hN hB.effective_hilbert_nullstellensatz_char_zero_reduction_valuation

theorem valuation_system_axioms.main_comparison : ∃ c, good_function_structure_probabilistic_independence_bounds C 3 ((3 : ℤ) • C.X.K) c :=
  (h.dl.bounded _ _ (h.ad 3 (by norm_num))).imp fun _ hc =>
    ⟨by norm_num, le_rfl, by rw [divisor_data.divisor_smul_coeff, h.cl.rank_formula_3]; omega, hc⟩

theorem valuation_system_axioms.objective_function {B : divisor_data Ω F} (hB : 6 * (genus_2 Ω F : ℤ) - 6 ≤ B.degree_2) :
    (finrank Ω (bounded_element_submodule Ω B) : ℝ) = B.degree_2 + 1 - genus_2 Ω F := by
  have := h.two
  exact_mod_cast h.cl.finrank_degree Ω F B (by omega)

theorem valuation_system_axioms.lift_to_extended_index {D : divisor_data Ω F} {a : ℝ} (hD : valuation_step_increment C D a) : growth_param_conditions C D (-(2 * D.degree_2 * a)) := by
  obtain ⟨c, hc⟩ := h.main_comparison
  refine ⟨2 * (|c * D.degree_2 + a * (5 * genus_2 Ω F - 5)| + |c * (5 * genus_2 Ω F - 5)|), fun n => ?_⟩
  have g := hD.ultrafilter_prod hc n
  have k := g.effective_hilbert_nullstellensatz_char_zero_reduction_valuation ⊥ bot_le
  rw [h.bot _ g.one, finrank_bot, h.objective_function g.deg, divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, divisor_data.divisor_smul_coeff, h.cl.rank_formula_3] at k
  push_cast at k
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (c * D.degree_2 + a * (5 * genus_2 Ω F - 5))) n0,
    le_abs_self (c * (5 * genus_2 Ω F - 5)), abs_nonneg (c * D.degree_2 + a * (5 * genus_2 Ω F - 5)),
    mul_nonneg (abs_nonneg (c * (5 * genus_2 Ω F - 5))) n0]

theorem valuation_system_axioms.borel_step {D D' : divisor_data Ω F} {a a' s : ℝ} (hD : valuation_step_increment C D a) (hD' : valuation_step_increment C D' a') (le : D ≤ D')
    (hs : growth_param_conditions C D s) : growth_param_conditions C D' (s - (D'.degree_2 - D.degree_2) * (a + a')) := by
  obtain ⟨c, hc⟩ := h.main_comparison
  obtain ⟨c', hs⟩ := hs
  have key : ∀ (j i n : ℕ), n = i + j → volume_of_submodule (C.ν (3 + n)) (bounded_element_submodule Ω ((3 : ℤ) • C.X.K + (n : ℤ) • D)) -
      (D'.degree_2 - D.degree_2) * (c * j + a * (i * j + j * (j - 1) / 2) + a' * (j * (j + 1) / 2)) ≤
      volume_of_submodule (C.ν (3 + n)) (bounded_element_submodule Ω ((3 : ℤ) • C.X.K + (i : ℤ) • D + (j : ℤ) • D')) := fun j => by
    induction j with
    | zero =>
      rintro i n rfl
      simp
    | succ j ih =>
      intro i n hn
      have k := ih (i + 1) n (by omega)
      have g := hD'.ultrafilter_prod (hD.ultrafilter_prod hc i) (j + 1)
      have g' := hD'.ultrafilter_prod (hD.ultrafilter_prod hc (i + 1)) j
      have k' := g.effective_hilbert_nullstellensatz_char_zero_reduction_valuation _ (frame_rank_monotone h.cl.valuation_ring_membership (D := (3 : ℤ) • C.X.K + ((i + 1 : ℕ) : ℤ) • D + (j : ℤ) • D') (by
        rw [← sub_nonneg]
        convert sub_nonneg.mpr le using 1
        push_cast
        module))
      rw [h.objective_function g.deg, h.objective_function g'.deg, show (3 : ℤ) + i + (j + 1 : ℕ) = 3 + n by omega] at k'
      simp only [divisor_data.add_is_additive, divisor_data.divisor_smul_coeff] at k'
      generalize volume_of_submodule (C.ν (3 + n)) (bounded_element_submodule Ω ((3 : ℤ) • C.X.K + ((i + 1 : ℕ) : ℤ) • D + (j : ℤ) • D')) = x at k k'
      generalize volume_of_submodule (C.ν (3 + n)) (bounded_element_submodule Ω ((3 : ℤ) • C.X.K + (i : ℤ) • D + ((j + 1 : ℕ) : ℤ) • D')) = y at k' ⊢
      push_cast at k k' ⊢
      linarith
  refine ⟨c' + |(D'.degree_2 - D.degree_2) * (2 * c - a + a')|, fun n => ?_⟩
  have k := key n 0 n (by omega)
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  simp only [Nat.cast_zero, zero_smul, add_zero] at k
  linarith [hs n, mul_le_mul_of_nonneg_right (le_abs_self ((D'.degree_2 - D.degree_2) * (2 * c - a + a'))) n0,
    abs_nonneg ((D'.degree_2 - D.degree_2) * (2 * c - a + a'))]

omit [alg_closed_char_zero_with_transcendental_ext Ω F] in
theorem valuation_system_axioms.top {s : ℝ} (hs : growth_param_conditions C C.X.K s) : s ≤ C.scaled_la_minus_delta := by
  obtain ⟨c, hs⟩ := hs
  refine quadratic_inequality_coefficient_comparison (c := c + |5 * C.scaled_la_minus_delta| + |2 * C.la + 6 * C.scaled_la_minus_delta|) fun n => ?_
  have k := hs n
  rw [← add_smul, h.deg _ (by omega)] at k
  push_cast at k
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (5 * C.scaled_la_minus_delta)) n0, le_abs_self (2 * C.la + 6 * C.scaled_la_minus_delta),
    abs_nonneg (5 * C.scaled_la_minus_delta), mul_nonneg (abs_nonneg (2 * C.la + 6 * C.scaled_la_minus_delta)) n0]

theorem valuation_system_axioms.chain_property (r : ℕ) : ∀ (V : Submodule Ω F) (D : divisor_data Ω F), finrank Ω V = r → V ≠ ⊥ → independent_pair_structure V D → D ≤ C.X.K →
    ∀ η > (0 : ℝ), ∀ a₀, lipschitz_volume_bound (C.ν 1) V a₀ → ∃ a ≤ a₀ + η, lipschitz_volume_bound (C.ν 1) V a ∧ ∃ D₁ ≤ D, ∃ a₁ ≤ a, 0 ≤ D₁.degree_2 ∧
      valuation_step_increment C D₁ a₁ ∧ growth_param_conditions C D (-(2 * D.degree_2 * a) + 4 * (volume_of_submodule (C.ν 1) V + r * a) - 2 * (a - a₁) - η) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro V D hr hV hF hD η hη a₀ h₀
  have := h.cl.h_finite_dim_7 Ω F D
  have := Submodule.finiteDimensional_of_le hF.1
  have poly_f : (0 : ℝ) ≤ r := r.cast_nonneg
  obtain ⟨e, e0, he⟩ : ∃ e > (0 : ℝ), η = e * (4 * r * (r + 2) + r + 1) :=
    ⟨η / (4 * r * (r + 2) + r + 1), by positivity, by field_simp⟩
  have e1 : 0 ≤ e * r := by positivity
  have e2 : 0 ≤ e * r ^ 2 := by positivity
  obtain ⟨a, a0, a1, a2⟩ := of_target (h.bot 1 le_rfl)
    (Nat.pos_of_ne_zero fun e => hV (Submodule.finrank_eq_zero.mp e)) e0 h₀
  unfold lipschitz_volume_bound at a2
  push Not at a2
  obtain ⟨U, u1, primrec_snd_unpair⟩ := a2
  by_cases hU : U = ⊥
  · have m := h.approximation_from_submodule hV hF hD a1
    refine ⟨a, by linarith, a1, D, le_rfl, a, le_rfl, derivation_nonneg h.cl (ne_bot_of_le_ne_bot hV hF.1), m,
      (h.lift_to_extended_index m).mono ?_⟩
    rw [hU, h.bot 1 le_rfl, finrank_bot, hr] at primrec_snd_unpair
    push_cast at primrec_snd_unpair
    linarith
  have lt : finrank Ω U < r :=
    hr ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne u1 (by rintro rfl; simp at primrec_snd_unpair))
  obtain ⟨E, eval_one_neg_three_sum_twelve, eval_one_plus_three_sum_twelve⟩ := exists_adapted_derivation h.cl hU (u1.trans hF.1)
  obtain ⟨b, index_three, exponential_size_bound, D₁, d1, a₁, d2, d3, two_le_W3_two_pow_2, complex_sum_le⟩ :=
    ih _ lt U E rfl hU eval_one_plus_three_sum_twelve (eval_one_neg_three_sum_twelve.trans hD) e e0 _ (valuation_submodule_transfer_derivation_kernel_and_adapted_submodules e0.le a1 u1 primrec_snd_unpair.le)
  rw [hr] at index_three primrec_snd_unpair
  have n := valuation_property_monotone a1 (show a ≤ a + e * r + e by linarith)
  refine ⟨a + e * r + e, by linarith, n, D₁, d1.trans eval_one_neg_three_sum_twelve, a₁, d2.trans index_three, d3, two_le_W3_two_pow_2,
    (h.borel_step (h.approximation_from_submodule hU eval_one_plus_three_sum_twelve (eval_one_neg_three_sum_twelve.trans hD) exponential_size_bound) (h.approximation_from_submodule hV hF hD n) eval_one_neg_three_sum_twelve complex_sum_le).mono ?_⟩
  have c1 := divisor_degree_submodule_bound h.cl C.X hV hF.1 hD
  have c2 := divisor_degree_submodule_bound h.cl C.X hU eval_one_plus_three_sum_twelve.1 (eval_one_neg_three_sum_twelve.trans hD)
  have matrix_divisibility_implies_subspace_preservation : (4 * finrank Ω U - 2 : ℝ) ≤ D.degree_2 + E.degree_2 := by
    have : 4 * (finrank Ω U : ℤ) - 2 ≤ D.degree_2 + E.degree_2 := by omega
    exact_mod_cast this
  have four_element_fin_vector := mul_le_mul_of_nonneg_right matrix_divisibility_implies_subspace_preservation (sub_nonneg.mpr index_three)
  have shifted_cl_index : 0 ≤ e * (r + 2) * finrank Ω U := by positivity
  linarith

theorem valuation_system_axioms.ratio_mod_p : 4 * (genus_2 Ω F - 1) * C.la ≤ genus_2 Ω F * C.scaled_la_minus_delta := by
  have g2 : (2 : ℝ) ≤ genus_2 Ω F := by exact_mod_cast h.two
  have hr := kernel_derivation_finrank_equals_genus h.cl C.X
  have hV : bounded_element_submodule Ω C.X.K ≠ ⊥ := (kernel_nontrivial_iff_pos_finrank h.cl).mpr (by have := h.two; omega)
  obtain ⟨D, hD, hF⟩ := exists_adapted_derivation h.cl hV le_rfl
  obtain rfl : C.X.K = D := by
    by_contra hn
    obtain ⟨P, hP⟩ := not_forall.mp fun hp => hn (le_antisymm (Finsupp.le_def.mpr hp) hD)
    have c1 := divisor_degree_submodule_bound h.cl C.X hV hF.1 hD
    have c2 := degree_monotone_subspace (A := D) (B := C.X.K - Finsupp.single P 1) (Finsupp.le_def.mpr fun Q => by
      classical
      have := Finsupp.le_def.mp hD Q
      rw [Finsupp.sub_apply, Finsupp.single_apply]
      split_ifs with e
      · subst e
        omega
      · omega)
    rw [single_sub_degree, h.cl.rank_formula_3] at c2
    omega
  have ad := h.ad 1 le_rfl
  have dg := h.deg 1 le_rfl
  rw [one_smul] at ad dg
  obtain ⟨a₀, h₀⟩ := h.dl.bounded _ _ ad
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨e, e0, he⟩ : ∃ e > (0 : ℝ), η = e * (genus_2 Ω F - 1) :=
    ⟨η / (genus_2 Ω F - 1), div_pos hη (by linarith), by rw [div_mul_cancel₀ _ (by linarith)]⟩
  obtain ⟨a, -, a1, D₁, d1, a₁, d2, d3, two_le_W3_two_pow_2, complex_sum_le⟩ := h.chain_property _ _ _ hr hV hF le_rfl e e0 a₀ h₀
  have ceiling_quotient_formula := h.top complex_sum_le
  have degree_formula_local_embedding_approximation := h.top (h.borel_step two_le_W3_two_pow_2 (h.approximation_from_submodule hV hF le_rfl a1) d1 (h.lift_to_extended_index two_le_W3_two_pow_2))
  rw [h.cl.rank_formula_3] at ceiling_quotient_formula degree_formula_local_embedding_approximation
  rw [dg] at ceiling_quotient_formula
  push_cast at ceiling_quotient_formula degree_formula_local_embedding_approximation
  have unit_shift_lemma := mul_le_mul_of_nonneg_left ceiling_quotient_formula (show (0 : ℝ) ≤ genus_2 Ω F - 1 by linarith)
  have pair_four_eq_neg_2 := mul_nonneg (show (0 : ℝ) ≤ D₁.degree_2 by exact_mod_cast d3) (sub_nonneg.mpr d2)
  linarith

end power_condition

theorem main_result_main_arithmetic_geometry_results (extended_scheme_structure_instance : main_prop_structure) (hN : coordinate_jacobian_bound) : height_degree_inequality := by
  intro L Ω F _ _ _ _ _ _ t hB hg C
  obtain ⟨n1, shift_two_2, degree_triple⟩ := hN L Ω F t hB hg C
  have R : ∀ n : ℤ, C.X.R n 0 = bounded_element_submodule Ω (n • C.X.K) := fun n => by rw [Frame.R, add_zero]
  have ad : ∀ n ≥ (1 : ℤ), admissible_norm (C.ν n) (bounded_element_submodule Ω (n • C.X.K)) := fun n hn => by
    rw [← R]
    rcases hn.eq_or_lt with rfl | hn
    exacts [n1, (extended_scheme_structure_instance.flatten_triple_indexed_function L Ω F t hB hg C n hn).1]
  refine power_condition.valuation_system_axioms.ratio_mod_p ⟨extended_scheme_structure_instance.def_X, hg, extended_scheme_structure_instance.combined_axioms.degree L Ω t hB F F F, ad,
    fun n hn => (extended_scheme_structure_instance.height_implication L Ω t hB F _ _ 0 (ad n hn)).1, fun b n hn q hq q' hq' => ?_, fun n hn => ?_⟩
  · rw [add_comm]
    exact ((lattice_reduction_dimension_formula.prop_j_implication_holds ⟨extended_scheme_structure_instance.def_X, extended_scheme_structure_instance.combined_axioms, extended_scheme_structure_instance.val_ev_dominated_by_const⟩ extended_scheme_structure_instance.loc extended_scheme_structure_instance.nodal extended_scheme_structure_instance.form.frame_sup_norm_reduced_basis_valuation L Ω F t hB hg C b 1
      zero_le_one).2 n hn q (by rwa [R, one_smul]) q' (by rwa [R])).2
  · rw [← R, degree_triple n hn, shift_two_2, derivation_interpolation_data.scaled_la_minus_delta]
    ring

end bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results
