module

public import Proofs.automorphism_energy
public import Proofs.galois_approximation
public import Proofs.galois_valuation_combining
public import Proofs.convex_sum_pairing_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {c : ℕ} {B : ℝ}
  (R : sieve_data_structure_spectral_character_approximation w sc c B)

namespace sub_4

theorem foldr_distance_triangle_inequality_distance_triangle_fiberwise_injectivity {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type} (u v : ι → X) :
    ∀ l : List ι, dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, List.map_cons, List.sum_cons]
    exact (entropy_decomposition_determinant.normed_smul_metric_space.op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

theorem finset_sum_distance_triangle_inequality {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type} (s : Finset ι)
    (u v : ι → X) : dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  exact foldr_distance_triangle_inequality_distance_triangle_fiberwise_injectivity u v _

theorem property_preserved_under_unit_reindexing {Γ : Type} [Fintype Γ] {E : product_finite_type → Γ} (h : uniform_random_variable E) : uniform_random_variable fun o (_ : Unit) => E o := by
  have h' := independent_family_measure.indep_equiv_map h (Equiv.funUnique Unit Γ).symm
  convert h' using 1
  funext o u
  rfl

theorem finset_sum_unit_smul {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (x : X) :
    (span_of_finset_pairwise Finset.univ fun _ : Unit => (1 : ℝ≥0) • x) = x := by
  rw [sum_single_nonzero Finset.univ _ (Finset.mem_univ ()) fun i _ hi => absurd (Subsingleton.elim i ()) hi]
  exact one_smul _ _

theorem sieving_existence (hc : 1 ≤ c) {m : ℕ} {a : bounded_measurable_function L} (ha : chain_and_tails_property w sc c B m a) :
    w.tendsto_to_zero_transverse_tendsto sc.ω ∧ w.supported_by_K_only ≤ sc.T ∧ 4 * (Fintype.card w.D : ℝ) ≤ sc.τ * sc.lo ∧ 1 ≤ sc.lo := by
  obtain ⟨-, -, g, ⟨⟨⟨-, term_dkpmwk⟩, -⟩, ⟨⟨-, -, h_bound_122, hlo, -, -, -, -⟩, h_height_bound_lin, supported_by_k_3⟩⟩, -, -⟩ := ha
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have hc1 : (1 : ℝ) ≤ w.supported_by_K_only := moller_column_decomposition.trans hdc
  have c1_nonneg : w.supported_by_K_only ≤ w.supported_by_K_only ^ 10 := le_self_pow₀ hc1 (by norm_num)
  have h_case : w.supported_by_K_only ≤ sc.T := c1_nonneg.trans supported_by_k_3
  have h4 : 4 * w.supported_by_K_only ≤ sc.T := by
    rcases le_or_gt w.supported_by_K_only 25 with h | h
    · linarith
    · have h2 : w.supported_by_K_only ^ 2 ≤ w.supported_by_K_only ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)
      nlinarith
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans h_bound_122
  have h_product_ge_one : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta (by linarith)
  have h_beta_t_le_lo : g.β * sc.T ≤ sc.lo :=
    (le_of_eq (pow_one _).symm).trans ((pow_le_pow_right₀ h_product_ge_one hc).trans hlo)
  have beta_ne_zero : 0 < g.β := by linarith
  have t_le_tau_times_lo : sc.T ≤ sc.τ * sc.lo := by
    calc sc.T = g.β⁻¹ * (g.β * sc.T) := by field_simp
      _ ≤ sc.τ * sc.lo := mul_le_mul term_dkpmwk h_beta_t_le_lo (by linarith) sc.tau_positive_2.le
  exact ⟨h_height_bound_lin.2.1, h_case, by linarith, by linarith⟩

end sub_4

theorem dist_agree_approx (hc : 1 ≤ c) {m q q' : ℕ} [NeZero q] [NeZero q'] {a : bounded_measurable_function L}
    (ha : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q) (hq' : is_admissible_packing w sc m q') {X : product_finite_type → vec_mod_q w.D q}
    {X' : product_finite_type → vec_mod_q w.D q'} (hX : uniform_random_variable X) (hX' : uniform_random_variable X')
    (h : probability_x (fun o => w.twisted_module_map 1 X o ≠ w.twisted_module_map 1 X' o) ≤ sc.τ / 2) :
    dist (R.sieve_map_definition a q X) (R.sieve_map_definition a q' X') ≤ 20 * sc.e := by
  classical
  obtain ⟨hIn, h_case, lo_le_bound, h_lo_le_one⟩ := sub_4.sieving_existence hc ha
  have hn : (sieve_parameter_context.depth sc m).n = m := sieve_parameter_context.depth_n_equals_m ha.1 ha.2.1
  have hTν : (Fintype.card Unit : ℝ) ≤ sc.T := by
    simp only [Fintype.card_unit, Nat.cast_one]
    linarith [sc.sc_T_lower_bound]
  have t1 := R.h_main_bound_8 m (fun _ : Unit => a) (fun _ => q) (fun _ => X) (fun _ => 1) hTν (fun _ => ha)
    (fun _ => hq) (fun _ => hX) (fun _ => le_rfl)
  have t2 := R.h_main_bound_8 m (fun _ : Unit => a) (fun _ => q') (fun _ => X') (fun _ => 1) hTν (fun _ => ha)
    (fun _ => hq') (fun _ => hX') (fun _ => le_rfl)
  rw [sub_4.finset_sum_unit_smul] at t1 t2
  have hτ := sc.tau_positive_2
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have exists_good_approximation : ∀ P ∈ (sieve_parameter_context.depth sc m).ω.S, ∃ E : Unit × (L ≃ₐ[ℚ] L) → product_finite_type →
      ZMod ((P : ℕ) ^ (sieve_parameter_context.depth sc m).n),
      w.evasion_condition_field_sieve_construction_2 P (sieve_parameter_context.depth sc m).n ((sieve_parameter_context.depth sc m).τ / 4) E (fun _ => w.twisted_module_map 1 X) := by
    intro P hP
    have hPs : P ∈ w.multiplicative_submultiplicative := hIn hP
    have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    have log_height_nonneg : (0 : ℝ) ≤ sc.Y := (Nat.cast_nonneg _).trans h_diag
    have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have house_pow_le_pow_house : (P : ℝ) ^ (sieve_parameter_context.depth sc m).n ≤ sc.Y ^ m := by
      rw [hn]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_diag m
    have eval_option_bound : (0 : ℝ) ≤ sc.Y ^ m := pow_nonneg log_height_nonneg m
    have frobenius_power_eq : sc.Y ^ m * sc.lo ≤ q := hq.1
    have h_pow_bound_8 : (P : ℝ) ^ (sieve_parameter_context.depth sc m).n ≤ q := by
      have : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := le_mul_of_one_le_right eval_option_bound h_lo_le_one
      linarith
    have hPQ : (P : ℕ) ^ (sieve_parameter_context.depth sc m).n ≤ q := by exact_mod_cast h_pow_bound_8
    obtain ⟨E, trunc_error_bound, h_proper_analytic_38⟩ := w.existence_of_modular_bound hPs (sieve_parameter_context.depth sc m).n q hPQ (fun _ => le_rfl)
      (fun _ : Unit => X) (sub_4.property_preserved_under_unit_reindexing hX)
    refine ⟨E, trunc_error_bound, fun α τ' => (h_proper_analytic_38 α τ').trans ?_⟩
    show (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (sieve_parameter_context.depth sc m).n : ℕ) : ℝ) / q ≤ sc.τ / 4
    push_cast
    rw [div_le_iff₀ zero_character_bounded_denominator]
    have e1 : (Fintype.card w.D : ℝ) * (P : ℝ) ^ (sieve_parameter_context.depth sc m).n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
      mul_le_mul_of_nonneg_left house_pow_le_pow_house moller_character_formula
    have e2 : (Fintype.card w.D : ℝ) * sc.Y ^ m ≤ sc.Y ^ m * (sc.τ * sc.lo) / 4 := by
      nlinarith [mul_le_mul_of_nonneg_left lo_le_bound eval_option_bound]
    have eval_rename_sum_inr_eq_aeval_map : sc.Y ^ m * (sc.τ * sc.lo) / 4 ≤ sc.τ / 4 * q := by
      have := mul_le_mul_of_nonneg_left frobenius_power_eq (by linarith : (0 : ℝ) ≤ sc.τ / 4)
      nlinarith
    linarith
  have h_exp_v_ge_one : ∀ α : Unit, probability_x (fun o => w.twisted_module_map 1 X o ≠ w.twisted_module_map 1 X' o) ≤ (sieve_parameter_context.depth sc m).τ / 2 := by
    intro _
    show _ ≤ sc.τ / 2
    linarith
  exact additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.good_reduction_element.limit_is_lipschitz (w := w) (sc := sieve_parameter_context.depth sc m) t1 t2 hIn h_case h_exp_v_ge_one exists_good_approximation

theorem twenty_e_le_e_T_sq (sc : sieve_parameter_context) : 20 * sc.e ≤ sc.e * sc.T ^ 2 := by
  have hT := sc.sc_T_lower_bound
  have he := sc.chain_edge_lengths_positive
  have h2 : (20 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 he.le]

theorem dist_eT_sq {m q q' : ℕ} [NeZero q] [NeZero q'] {a : bounded_measurable_function L} (hc : 1 ≤ c) (ha : chain_and_tails_property w sc c B m a)
    (hq : is_admissible_packing w sc m q) (hq' : is_admissible_packing w sc m q') {X : product_finite_type → vec_mod_q w.D q} {X' : product_finite_type → vec_mod_q w.D q'} (hX : uniform_random_variable X)
    (hX' : uniform_random_variable X') (h : probability_x (fun o => w.twisted_module_map 1 X o ≠ w.twisted_module_map 1 X' o) ≤ sc.τ / 2) :
    dist (R.sieve_map_definition a q X) (R.sieve_map_definition a q' X') ≤ sc.e * sc.T ^ 2 :=
  (R.dist_agree_approx hc ha hq hq' hX hX' h).trans (twenty_e_le_e_T_sq sc)

theorem dist_finset_sum {ν : Type} [Fintype ν] {m : ℕ} {q q' : ν → ℕ} [∀ i, NeZero (q i)]
    [∀ i, NeZero (q' i)] {a : ν → bounded_measurable_function L} (hc : 1 ≤ c) (hν : (Fintype.card ν : ℝ) ≤ sc.T) (ha : ∀ i, chain_and_tails_property w sc c B m (a i))
    (hq : ∀ i, is_admissible_packing w sc m (q i)) (hq' : ∀ i, is_admissible_packing w sc m (q' i)) {X : ∀ i, product_finite_type → vec_mod_q w.D (q i)}
    {X' : ∀ i, product_finite_type → vec_mod_q w.D (q' i)} (hX : ∀ i, uniform_random_variable (X i)) (hX' : ∀ i, uniform_random_variable (X' i))
    (h : ∀ i, probability_x (fun o => w.twisted_module_map 1 (X i) o ≠ w.twisted_module_map 1 (X' i) o) ≤ sc.τ / 2) :
    dist (span_of_finset_pairwise Finset.univ fun i => R.sieve_map_definition (a i) (q i) (X i))
      (span_of_finset_pairwise Finset.univ fun i => R.sieve_map_definition (a i) (q' i) (X' i)) ≤ sc.e * sc.T ^ 2 := by
  have he := sc.chain_edge_lengths_positive
  have hT := sc.sc_T_lower_bound
  calc _ ≤ ∑ i, dist (R.sieve_map_definition (a i) (q i) (X i)) (R.sieve_map_definition (a i) (q' i) (X' i)) := sub_4.finset_sum_distance_triangle_inequality _ _ _
    _ ≤ ∑ _i : ν, 20 * sc.e :=
        Finset.sum_le_sum fun i _ => R.dist_agree_approx hc (ha i) (hq i) (hq' i) (hX i) (hX' i) (h i)
    _ = (Fintype.card ν : ℝ) * (20 * sc.e) := by simp
    _ ≤ sc.T * (20 * sc.e) := mul_le_mul_of_nonneg_right hν (by linarith)
    _ ≤ sc.e * sc.T ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg he.le (by linarith : (0 : ℝ) ≤ sc.T)) (by linarith : (0 : ℝ) ≤ sc.T - 20)]

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation
