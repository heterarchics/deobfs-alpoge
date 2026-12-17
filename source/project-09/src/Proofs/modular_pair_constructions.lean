module

public import Proofs.pair_map_hypercontractivity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {η l : ℝ}

theorem small_nats_distinct_in_zmod (h : sieve_parameter_conditions p η l) {a b : ℕ} (ha : a < 7) (hb : b < 7) (hab : a ≠ b) : (a : ZMod p) ≠ b := fun e => by
  have := congrArg ZMod.val e
  rw [ZMod.val_cast_of_lt (ha.trans_le h.prime_bound), ZMod.val_cast_of_lt (hb.trans_le h.prime_bound)] at this
  exact hab this
theorem p_card_eq_three (h : sieve_parameter_conditions p η l) : (small_primes_finset p).card = 3 := by
  have h₁ : (0 : ZMod p) ≠ 2 := by exact_mod_cast small_nats_distinct_in_zmod h (a := 0) (b := 2) (by omega) (by omega) (by omega)
  have h₂ : (0 : ZMod p) ≠ 3 := by exact_mod_cast small_nats_distinct_in_zmod h (a := 0) (b := 3) (by omega) (by omega) (by omega)
  have h₃ : (2 : ZMod p) ≠ 3 := by exact_mod_cast small_nats_distinct_in_zmod h (a := 2) (b := 3) (by omega) (by omega) (by omega)
  rw [small_primes_finset, Finset.card_map, Finset.card_eq_three]
  exact ⟨0, 2, 3, h₁, h₂, h₃, rfl⟩
theorem six_not_in_special_set_modular_pair_constructions_2 (h : sieve_parameter_conditions p η l) : ((6 : ZMod p) : OnePoint (ZMod p)) ∉ small_primes_finset p := by
  have h₁ : (6 : ZMod p) ≠ 0 := by exact_mod_cast small_nats_distinct_in_zmod h (a := 6) (b := 0) (by omega) (by omega) (by omega)
  have h₂ : (6 : ZMod p) ≠ 2 := by exact_mod_cast small_nats_distinct_in_zmod h (a := 6) (b := 2) (by omega) (by omega) (by omega)
  have h₃ : (6 : ZMod p) ≠ 3 := by exact_mod_cast small_nats_distinct_in_zmod h (a := 6) (b := 3) (by omega) (by omega) (by omega)
  simp [small_primes_finset, h₁, h₂, h₃]
theorem four_neq_zero_mod_p (h : sieve_parameter_conditions p η l) : (4 : ZMod p) ≠ 0 := by
  exact_mod_cast small_nats_distinct_in_zmod h (a := 4) (b := 0) (by omega) (by omega) (by omega)
theorem single_linear_independent {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![(Finsupp.single a 1 : finsupp_zmod_p p), Finsupp.single b 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  exact ⟨by simpa [h, h.symm] using DFunLike.congr_fun e a, by simpa [h, h.symm] using DFunLike.congr_fun e b⟩

def main_comparison (p : ℕ) (l : ℝ) : ℝ≥0 := ((small_primes_finset p).card : ℝ≥0) * l.toNNReal
omit [Fact p.Prime] in
theorem equals_formula (h : sieve_parameter_conditions p η l) : (root_element η l : ℝ) = l * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.q_times_H1_times_exp_le_H1_pi]) (by linarith [h.eta_lt_quarter]))
omit [Fact p.Prime] in
theorem eta_l_transform_identity (h : sieve_parameter_conditions p η l) : (upper_endpoint_nnreal η l : ℝ) = l * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.q_times_H1_times_exp_le_H1_pi]) (by linarith [h.eta_pos]))
theorem decomposition_modular_pair_constructions_2 (h : sieve_parameter_conditions p η l) : main_comparison p l = upper_endpoint_nnreal η l + root_element η l := by
  refine NNReal.eq ?_
  rw [main_comparison, p_card_eq_three h, NNReal.coe_add, equals_formula h, eta_l_transform_identity h, NNReal.coe_mul,
    Real.coe_toNNReal _ (by linarith [h.q_times_H1_times_exp_le_H1_pi])]
  push_cast
  ring

structure pair_function_structure (p : ℕ) [Fact p.Prime] (η l : ℝ) (modular_pair_construction h_pair_function : ℝ → ℝ≥0) : Prop where
  hp : measurable_bdd_above_condition p modular_pair_construction
  hm : measurable_bdd_above_condition p h_pair_function
  val : ∀ μ ∈ Set.Ico (1 : ℝ) p, h_pair_function μ ≤ root_element η l ∧ modular_pair_construction μ - root_element η l = teichmuller_product η l μ
  to_multilinear_map : ∀ (M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (B : admissible_data_probabilistic_independence_bounds p M) (d d' : finsupp_zmod_p p), LinearIndependent (ZMod p) ![d, d'] →
    ∀ S : Set ℝ, MeasurableSet S →
      map_fiber_function p (small_primes_finset p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (one_point_linear_evaluation p d d' v)) (6 : ZMod p) =
        B.F (S.indicator modular_pair_construction) (one_point_linear_evaluation p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator h_pair_function) (one_point_linear_evaluation p d d' (2 : ZMod p))
theorem pair_function_existence (h : sieve_parameter_conditions p η l) : ∃ modular_pair_construction h_pair_function, pair_function_structure p η l modular_pair_construction h_pair_function :=
  let ⟨modular_pair_construction, h_pair_function, hp, hm, val, to_multilinear_map⟩ := existence_of_pair_with_integral_decomposition h
  ⟨modular_pair_construction, h_pair_function, hp, hm, fun μ hμ => ⟨(val μ hμ).1, (val μ hμ).2.1⟩, to_multilinear_map⟩

theorem indicator_split_by_set (S : Set ℝ) (γ : ℝ → ℝ≥0) :
    S.indicator γ * interval_indicator_probabilistic_independence_bounds_2 η l = (S ∩ shift_join η l).indicator γ ∧
      S.indicator γ * (1 - interval_indicator_probabilistic_independence_bounds_2 η l) = (S \ shift_join η l).indicator γ := by
  constructor <;> funext μ <;> by_cases h₁ : μ ∈ S <;> by_cases h₂ : μ ∈ shift_join η l <;> simp [interval_indicator_probabilistic_independence_bounds_2, h₁, h₂]

variable {modular_pair_construction h_pair_function : ℝ → ℝ≥0} {S : Set ℝ}
theorem pair_function_structure.to_nat_primrec (hb : pair_function_structure p η l modular_pair_construction h_pair_function) (h : sieve_parameter_conditions p η l) (hA : shift_join η l ⊆ S) {i : ℕ} (hi : i < j + 1) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    piecewise_gamma_weight η l j (main_comparison p l) (S.indicator modular_pair_construction) i μ - root_element η l = piecewise_gamma_weight η l j (upper_endpoint_nnreal η l) (teichmuller_product η l) i μ ∧
      piecewise_gamma_weight η l j (main_comparison p l) (S.indicator h_pair_function) i μ - root_element η l = piecewise_gamma_weight η l j (upper_endpoint_nnreal η l) 0 i μ := by
  obtain ⟨v₁, v₂⟩ := hb.val μ hμ
  have v₃ := tsub_eq_zero_of_le v₁
  rw [decomposition_modular_pair_constructions_2 h]
  by_cases hw : μ ∈ shift_join η l
  · rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | lt
    · simp [piecewise_gamma_weight, interval_indicator_probabilistic_independence_bounds_2, ite_apply, hw, hA hw, v₂, v₃]
    · simp [piecewise_gamma_weight, interval_indicator_probabilistic_independence_bounds_2, ite_apply, hw, lt, lt.ne]
  · have z : teichmuller_product η l μ = 0 := by simpa [hw] using (h.bounds_and_support μ).2
    rw [z] at v₂
    by_cases hS : μ ∈ S <;> by_cases  i₀ : i = 0 <;> simp [piecewise_gamma_weight, interval_indicator_probabilistic_independence_bounds_2, ite_apply, hw, hS, i₀, z, v₂, v₃]

theorem pair_function_structure.indicator_product_identity_modular_pair_constructions (hb : pair_function_structure p η l modular_pair_construction h_pair_function) (h : sieve_parameter_conditions p η l) (hA : shift_join η l ⊆ S) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (S.indicator modular_pair_construction μ * teichmuller_product η l μ : ℝ) = teichmuller_product η l μ * teichmuller_product η l μ + root_element η l * teichmuller_product η l μ := by
  rcases (zero_le (a := teichmuller_product η l μ)).eq_or_lt with z | pos
  · simp [← z]
  · have v := (hb.val μ hμ).2
    have le : root_element η l ≤ modular_pair_construction μ := (tsub_pos_iff_lt.1 (v ▸ pos)).le
    rw [Set.indicator_of_mem (hA ((h.bounds_and_support μ).2.1 pos)), ← add_mul, ← NNReal.coe_add, ← tsub_add_cancel_of_le le, v]

variable [W.IsDense] (D : dense_data_structure W)
theorem pair_function_structure.convolution_identity_D (hb : pair_function_structure p η l modular_pair_construction h_pair_function) (hS : MeasurableSet S) {e e' : product_finite_type → ZMod p} (he : uniform_random_variable (shifted_pair e e')) :
    map_fiber_function p (small_primes_finset p) (fun v => D.convolution_identity_D (S.indicator fun _ => l.toNNReal) (one_point_linear_combination e e' v)) (6 : ZMod p) =
      D.convolution_identity_D (S.indicator modular_pair_construction) (fun ω => 1 * e ω + 6 * e' ω) ⊞₂ D.convolution_identity_D (S.indicator h_pair_function) fun ω => 1 * e ω + 2 * e' ω := by
  obtain ⟨Z, -, i⟩ := exists_independent_surjective Unit (independence_pair_to_vector he).1
  obtain ⟨B, hB, -⟩ := (independence_pair_to_vector he).indep_exists_block i.symm
  obtain ⟨B', -, link, -⟩ := D.exists_b_prime_with_properties (independence_pair_to_vector he) hB
  have line : ∀ γ, measurable_bdd_above_condition p γ → ∀ v,
      B'.F γ (one_point_linear_evaluation p (Finsupp.single 0 1) (Finsupp.single 1 1) v) = D.convolution_identity_D γ (one_point_linear_combination e e' v) := fun γ hγ v => by
    cases v with
    | infty =>
      refine (link γ (Finsupp.single 1 1) hγ (by simp) (Finsupp.support_single_subset.trans (by simp))).trans ?_
      simp [one_point_linear_combination]
    | coe s =>
      refine (link γ (Finsupp.single 0 1 + s • Finsupp.single 1 1) hγ (fun e => by simpa using DFunLike.congr_fun e 0)
        (Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_single_subset.trans (by simp))
          (Finsupp.support_smul.trans (Finsupp.support_single_subset.trans (by simp)))))).trans ?_
      simp [one_point_linear_combination]
  have := hb.to_multilinear_map _ B' _ _ (single_linear_independent zero_ne_one) S hS
  simp only [line _ ((measurable_bdd_above_condition.const _).admissible_indicator hS), line _ (hb.hp.admissible_indicator hS), line _ (hb.hm.admissible_indicator hS)] at this
  simpa [one_point_linear_combination] using this

theorem pair_function_structure.bit_decode (hb : pair_function_structure p η l modular_pair_construction h_pair_function) (h : sieve_parameter_conditions p η l) (hS : MeasurableSet S) (c : ℝ≥0)
    {X Y : product_finite_type → ZMod (p ^ (j + 1))} (hE : uniform_random_variable (shifted_pair X Y)) :
    c • lifted_convolution_mf D η l j X Y ⊞₂ weighted_convolution_mf D η l j (S.indicator fun _ => l.toNNReal) (small_primes_finset p) X Y (6 : ZMod p) =
      sup_value D η l j c (S.indicator modular_pair_construction) (linear_combination_zmod 1 6 X Y) ⊞₂ sup_value D η l j c (S.indicator h_pair_function) (linear_combination_zmod 1 2 X Y) := by
  have hw : MeasurableSet (shift_join η l) := measurableSet_Ioo
  have pi_pow_mem_A := linear_comb_preserves_independence_modular_pair_constructions one_ne_zero 6 hE
  have e : linear_combination_zmod (-4) 1 Y (linear_combination_zmod 1 6 X Y) = linear_combination_zmod 1 2 X Y := funext fun ω => by
    simp only [linear_combination_zmod, Equiv.apply_symm_apply]
    congr 1
    module
  have prob_indep := linear_comb_preserves_independence_modular_pair_constructions (neg_ne_zero.2 (four_neq_zero_mod_p h)) 1 (measurable_swap_pair pi_pow_mem_A)
  rw [e] at prob_indep
  have h_prob_indep_2 := measurable_swap_pair prob_indep
  obtain ⟨u, u', -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h_prob_indep_2
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then interval_indicator_probabilistic_independence_bounds_2 η l else 0
  have hω : ∀ i, measurable_bdd_above_condition p (ω i) := fun i => by
    dsimp only [ω]
    split_ifs
    exacts [satisfies_probabilistic_independence_bounds_3 η l, measurable_bdd_above_condition.const 0]
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, measurable_bdd_above_condition p a → ∀ i, measurable_bdd_above_condition p (if i = m then a else 0) := fun ha i => by
    split_ifs
    exacts [ha, measurable_bdd_above_condition.const 0]
  have invariant_extends_to_all_levels : ∀ a : ℝ → ℝ≥0, piecewise_gamma_weight η l j c a = c • ω +
      ((fun i => if i = 0 then a * (1 - interval_indicator_probabilistic_independence_bounds_2 η l) else 0) + fun i => if i = j then a * interval_indicator_probabilistic_independence_bounds_2 η l else 0) := fun a => by
    funext i
    rw [piecewise_gamma_weight, add_assoc]
    simp [ω]
  have V : lifted_convolution_mf D η l j X Y = digit_weighted_sum D (j + 1) ω (linear_combination_zmod 1 6 X Y) ⊞₂ digit_weighted_sum D (j + 1) ω (linear_combination_zmod 1 2 X Y) := by
    rw [lifted_convolution_mf, constant_gamma_eta, weighted_measure_up_compatibility j.le_succ (fun _ => satisfies_probabilistic_independence_bounds_3 η l) (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).1,
      weighted_measure_up_compatibility j.le_succ (fun _ => satisfies_probabilistic_independence_bounds_3 η l) (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1,
      ← multi_convolution_linear_combination_invariance D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6, add2_comm, add2_comm (digit_weighted_sum D _ ω (linear_combination_zmod 1 6 X Y)),
      ← e, multi_convolution_linear_combination_invariance D hω hω (fun _ _ _ => le_rfl) (measurable_swap_pair pi_pow_mem_A) (neg_ne_zero.2 (four_neq_zero_mod_p h)) 1]
  have p₁ := hb.hp.admissible_indicator (hS.diff hw)
  have p₂ := hb.hm.admissible_indicator (hS.diff hw)
  have p₃ := hb.hp.admissible_indicator (hS.inter hw)
  have p₄ := hb.hm.admissible_indicator (hS.inter hw)
  have hc : ∀ i, measurable_bdd_above_condition p ((c • ω) i) := fun i => (hω i).smul c
  have add : ∀ {γ δ : ℕ → ℝ → ℝ≥0}, (∀ i, measurable_bdd_above_condition p (γ i)) → (∀ i, measurable_bdd_above_condition p (δ i)) → ∀ i, measurable_bdd_above_condition p ((γ + δ) i) :=
    fun hγ hδ i => (hγ i).add (hδ i)
  rw [sup_value, sup_value, invariant_extends_to_all_levels, invariant_extends_to_all_levels]
  simp only [indicator_split_by_set]
  rw [(multi_convolution_additive_decomposition D hc hc (add (one p₁) (one p₃)) (add (one p₂) (one p₄)) h_prob_indep_2).1,
    (multi_convolution_additive_decomposition D (one p₁) (one p₂) (one p₃) (one p₄) h_prob_indep_2).1,
    (weighted_measure_linearity hω hω c u).2.1, (weighted_measure_linearity hω hω c u').2.1, ← smul_sup_x, ← V,
    dft_single_index_factorization D j.succ_pos _ u, dft_single_index_factorization D j.succ_pos _ u', dft_single_index_factorization D j.lt_succ_self _ u,
    dft_single_index_factorization D j.lt_succ_self _ u', weighted_convolution_mf, (indicator_split_by_set _ _).1, (indicator_split_by_set _ _).2,
    hb.convolution_identity_D D (hS.diff hw) (independence_coeff_preserved hE j.succ_pos), hb.convolution_identity_D D (hS.inter hw) (independence_coeff_preserved hE j.lt_succ_self),
    linear_comb_coeff_linearity _ _ _ _ j.succ_pos, linear_comb_coeff_linearity _ _ _ _ j.succ_pos, linear_comb_coeff_linearity _ _ _ _ j.lt_succ_self, linear_comb_coeff_linearity _ _ _ _ j.lt_succ_self]
  rfl

end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
