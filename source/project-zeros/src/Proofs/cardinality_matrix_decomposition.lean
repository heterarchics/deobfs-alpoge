module

public import Proofs.modular_gauss_sum_operations
public import Proofs.matrix_solution_transfer
public import Proofs.modular_measure_approximation
public import Proofs.independence_outer_measure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace exceptional_set_estimate

namespace cardinality_power_and_matrix_decomposition

theorem cardinality_power_ratio_bound (E : main_structure_spectral_character_approximation L) {κ : ℕ} (intro_hypothesis : E.valid_encoding_structure_conditional_midpoint_protocol (κ + 2)) :
    (Fintype.card E.w.D : ℝ) * (E.Z ^ κ / E.Υ) ≤ E.sc.τ / 8 := by
  have hcR : κ + 2 ≤ E.nat_matrix_to_real := intro_hypothesis.1
  have hZT : E.Z ^ (κ + 2) ≤ E.sc.T := intro_hypothesis.2.1
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have hW := E.beta_T_bounds.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ analytic_approx) hW.2.2.1
  have beta_in_t : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ analytic_approx
  have h_beta_sq_le_lo : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo :=
    (pow_le_pow_right₀ beta_in_t (by omega : 2 ≤ E.nat_matrix_to_real)).trans hW.2.2.2.1
  have h_sc_lo_sq : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [main_structure_spectral_character_approximation.Υ, Nat.cast_pow]; exact E.sc_lo_sq_bound
  have beta_sc_t_pow4_bound : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) := by
    have h1 : ((E.g.β * E.sc.T) ^ 2) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) h_beta_sq_le_lo 2
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ _ := h1.trans h_sc_lo_sq
  have h_tau_fixed_2 : E.g.β⁻¹ ≤ E.sc.τ := E.beta_T_bounds.1.1.2
  have beta_ne_zero : 0 < E.g.β := by linarith
  have h_upsilon_nonneg : (0 : ℝ) < E.Υ := lt_of_lt_of_le (by positivity) beta_sc_t_pow4_bound
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    have h1 := Nat.lt_two_pow_self (n := Fintype.card E.w.D)
    have h2 : 2 ^ Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      Nat.pow_le_pow_left (le_trans (by norm_num) E.lower_bound_on_M) _
    exact_mod_cast (h1.le.trans h2)
  have h_ez_le_et : E.Z ≤ E.sc.T :=
    (le_self_pow₀ jac_det_field (by omega : κ + 2 ≠ 0)).trans hZT
  have h_moller : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (hdP.trans E.pow_le).trans h_ez_le_et
  have h_le_self_pow_2 : E.Z ^ κ ≤ E.sc.T := (pow_le_pow_right₀ jac_det_field (by omega : κ ≤ κ + 2)).trans hZT
  have cast_expansion_eq : (8 : ℝ) ≤ E.sc.T := by linarith [E.sc.sc_T_lower_bound]
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have z_power_nonneg : (0 : ℝ) ≤ E.Z ^ κ := by positivity
  have key : 8 * ((Fintype.card E.w.D : ℝ) * E.Z ^ κ) ≤ E.sc.τ * E.Υ := by
    have a1 : (Fintype.card E.w.D : ℝ) * E.Z ^ κ ≤ E.sc.T * E.sc.T := mul_le_mul h_moller h_le_self_pow_2 z_power_nonneg (by linarith)
    have a2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 ≤ E.sc.τ * E.Υ :=
      mul_le_mul h_tau_fixed_2 beta_sc_t_pow4_bound (by positivity) (le_trans (by positivity) h_tau_fixed_2)
    have a3 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 = E.g.β ^ 3 * E.sc.T ^ 4 := by field_simp
    have a_le_t_minus_invR_times_J_with_Q : (1 : ℝ) ≤ E.g.β ^ 3 := one_le_pow₀ hβ
    have ackermann_bound_by_A : E.sc.T ^ 4 ≤ E.g.β ^ 3 * E.sc.T ^ 4 := le_mul_of_one_le_left (by positivity) a_le_t_minus_invR_times_J_with_Q
    have iterate_ack_four_le_ack_six : 8 * (E.sc.T * E.sc.T) ≤ E.sc.T ^ 4 := by
      have t2 : (64 : ℝ) ≤ E.sc.T ^ 2 := by nlinarith
      have bound_on_bind_one_pow_lie_lattice_entry_bounds := mul_le_mul_of_nonneg_right t2 (by positivity : (0 : ℝ) ≤ E.sc.T ^ 2)
      have symplectic_action_implies_matrix_en : E.sc.T ^ 4 = E.sc.T ^ 2 * E.sc.T ^ 2 := by ring
      have height_decrease_and_nor_bound_conclusion : E.sc.T * E.sc.T = E.sc.T ^ 2 := by ring
      rw [symplectic_action_implies_matrix_en, height_decrease_and_nor_bound_conclusion]
      nlinarith
    nlinarith
  rw [mul_div_assoc', div_le_div_iff₀ h_upsilon_nonneg (by norm_num)]
  nlinarith

theorem matrix_weighted_decomposition_identity (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ)
    (h_intro_24 : ∀ i j, G i j = 0 ∨ G i j = 1) {le_self_pow_one : ι → ℕ} [∀ i, NeZero (le_self_pow_one i)]
    (Y : ι → product_finite_type → vec_mod_q E.w.D E.top) (X' : ∀ i, product_finite_type → vec_mod_q E.w.D (le_self_pow_one i)) (i : ι) (ω : product_finite_type)
    (h : ∀ c, (Y i ω c).val + ∑ l, le_self_pow_one l < E.top) :
    E.w.twisted_module_map 1 (modular_reduction_counting_independence.modular_matrix_action E G Y X' i) ω =
      1 * E.w.twisted_module_map 1 (Y i) ω + ∑ l, (G i l : 𝓞 L) * lift_vec_to_O (E.w.basis_poly_term 1) (X' l ω) := by
  have complex_sign_to_zmod2 : ∀ c, ((modular_reduction_counting_independence.modular_matrix_action E G Y X' i ω c).val : ℤ) =
      ((Y i ω c).val : ℤ) + ∑ l, G i l * ((X' l ω c).val : ℤ) := by
    intro c
    have hle : ∑ l, (G i l).toNat * (X' l ω c).val ≤ ∑ l, le_self_pow_one l := by
      refine Finset.sum_le_sum fun l _ => ?_
      rcases h_intro_24 i l with hg | hg
      · simp [hg]
      · simp only [hg, Int.toNat_one, one_mul]
        exact (ZMod.val_lt _).le
    have hn : (Y i ω c).val + ∑ l, (G i l).toNat * (X' l ω c).val < E.top := by
      have := h c
      omega
    have hs : modular_reduction_counting_independence.modular_matrix_action E G Y X' i ω c =
        (((Y i ω c).val + ∑ l, (G i l).toNat * (X' l ω c).val : ℕ) : ZMod E.top) := by
      unfold modular_reduction_counting_independence.modular_matrix_action
      push_cast
      rw [ZMod.natCast_zmod_val]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rcases h_intro_24 i l with hg | hg <;> simp [hg]
    rw [hs, ZMod.val_natCast_of_lt hn]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases h_intro_24 i l with hg | hg <;> simp [hg]
  simp only [additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, additive_combinatorics_sieve.Field.lift_vec_to_O, complex_sign_to_zmod2, add_smul, Finset.sum_add_distrib, one_mul,
    Finset.sum_smul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => ?_
  rw [mul_smul, zsmul_eq_mul]

end cardinality_power_and_matrix_decomposition

theorem bounded_exceptional_set_estimate : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Matrix ι ι ℤ) (le_self_pow_one bounded_rat_expr : ι → ℕ) [∀ i, NeZero (le_self_pow_one i)]
      [∀ i, NeZero (bounded_rat_expr i)] (X : ∀ i, product_finite_type → vec_mod_q E.w.D (le_self_pow_one i)) (D : ∀ i, product_finite_type → vec_mod_q E.w.D (bounded_rat_expr i))
      (H : ι → product_finite_type → vec_mod_q E.w.D (E.complement_power r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.P ^ r ∣ le_self_pow_one i) → (∀ i, E.P ^ r ∣ bounded_rat_expr i) → (∀ i, bounded_rat_expr i * E.Υ ≤ le_self_pow_one i) → (∀ i, le_self_pow_one i * E.Υ ≤ E.top) →
      uniform_random_variable (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      ∀ i, probability_x (fun o => E.w.twisted_module_map 1 (modular_reduction_counting_independence.modular_matrix_action E G (modular_reduction_counting_independence.modular_linear_combination E G r D H)
          (fun l => modular_reduction_counting_independence.modular_subtraction (X l) (D l)) i) o ≠
          1 * E.w.twisted_module_map 1 (modular_reduction_counting_independence.modular_linear_combination E G r D H i) o +
            ∑ l, (G i l : 𝓞 L) * lift_vec_to_O (E.w.basis_poly_term 1) (modular_reduction_counting_independence.modular_subtraction (X l) (D l) o)) ≤ E.sc.τ / 8 := by
  intro κ
  refine ⟨κ + 2, ?_⟩
  intro E hE ι _ _ r G le_self_pow_one bounded_rat_expr _ _ X D H hcard hr h_intro_24 det_bound_divisibility gauss_theta_witness h_product_bound_6 intro_param hqX hU i
  classical
  have sieve_card_bound := cardinality_power_and_matrix_decomposition.cardinality_power_ratio_bound E hE
  have h_intro_54 := matrix_solution_transfer.transfer_solution_via_matrix E r G le_self_pow_one bounded_rat_expr X D H hr det_bound_divisibility h_product_bound_6 hU
  have hL : uniform_random_variable (fun ω i => modular_reduction_counting_independence.modular_linear_combination E G r D H i ω) := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_intro_54).1
  have h_one_le_pow_13 : uniform_random_variable (modular_reduction_counting_independence.modular_linear_combination E G r D H i) :=
    ((indep_pi_iff (E := fun i ω => modular_reduction_counting_independence.modular_linear_combination E G r D H i ω)).1 hL).1 i
  have hLc : ∀ c : E.w.D, uniform_random_variable (fun ω => modular_reduction_counting_independence.modular_linear_combination E G r D H i ω c) := fun c =>
    ((indep_pi_iff (E := fun c ω => modular_reduction_counting_independence.modular_linear_combination E G r D H i ω c)).1 h_one_le_pow_13).1 c
  set K : ℕ := ∑ l, le_self_pow_one l with h_sum_def_4
  have h_tau_eq : ∀ ω, (E.w.twisted_module_map 1 (modular_reduction_counting_independence.modular_matrix_action E G (modular_reduction_counting_independence.modular_linear_combination E G r D H)
      (fun l => modular_reduction_counting_independence.modular_subtraction (X l) (D l)) i) ω ≠
        1 * E.w.twisted_module_map 1 (modular_reduction_counting_independence.modular_linear_combination E G r D H i) ω +
          ∑ l, (G i l : 𝓞 L) * lift_vec_to_O (E.w.basis_poly_term 1) (modular_reduction_counting_independence.modular_subtraction (X l) (D l) ω)) →
      ∃ c : E.w.D, E.top - K ≤ (modular_reduction_counting_independence.modular_linear_combination E G r D H i ω c).val := by
    intro ω kernel_nonzero_2
    by_contra hno
    push_neg at hno
    apply kernel_nonzero_2
    refine cardinality_power_and_matrix_decomposition.matrix_weighted_decomposition_identity E G h_intro_24 (modular_reduction_counting_independence.modular_linear_combination E G r D H) (fun l => modular_reduction_counting_independence.modular_subtraction (X l) (D l)) i ω
      fun c => ?_
    have := hno c
    omega
  have htop : (0 : ℝ) < E.top := by
    have : 0 < E.top := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have h_upsilon_nonneg : (0 : ℝ) < E.Υ := by
    have : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have h_goal_3 : (K : ℝ) / E.top ≤ E.Z ^ κ / E.Υ := by
    have h1 : (K : ℝ) * E.Υ ≤ Fintype.card ι * E.top := by
      have h2 : ∀ l, (le_self_pow_one l : ℝ) * E.Υ ≤ E.top := fun l => by exact_mod_cast hqX l
      calc (K : ℝ) * E.Υ = ∑ l, (le_self_pow_one l : ℝ) * E.Υ := by rw [h_sum_def_4]; push_cast; rw [Finset.sum_mul]
        _ ≤ ∑ _l : ι, (E.top : ℝ) := Finset.sum_le_sum fun l _ => h2 l
        _ = Fintype.card ι * E.top := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [div_le_div_iff₀ htop h_upsilon_nonneg]
    calc (K : ℝ) * E.Υ ≤ Fintype.card ι * E.top := h1
      _ ≤ E.Z ^ κ * E.top := mul_le_mul_of_nonneg_right hcard htop.le
  calc _ ≤ probability_x (fun ω => ∃ c : E.w.D, E.top - K ≤ (modular_reduction_counting_independence.modular_linear_combination E G r D H i ω c).val) :=
        modular_update_probability.entropy_monotone_in_event h_tau_eq
    _ ≤ ∑ c : E.w.D, probability_x (fun ω => E.top - K ≤ (modular_reduction_counting_independence.modular_linear_combination E G r D H i ω c).val) :=
        spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.independence_outer_measure.outer_measure_subadditivity_finite_independence_outer_measure _
    _ ≤ ∑ _c : E.w.D, (K : ℝ) / E.top := by
        refine Finset.sum_le_sum fun c _ => ?_
        refine (additive_combinatorics_sieve.modular_arithmetic_and_measure_bounds.val_lower_bound_measure (hLc c) _).trans ?_
        refine div_le_div_of_nonneg_right ?_ htop.le
        exact_mod_cast (by omega : E.top - (E.top - K) ≤ K)
    _ = (Fintype.card E.w.D : ℝ) * ((K : ℝ) / E.top) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card E.w.D : ℝ) * (E.Z ^ κ / E.Υ) :=
        mul_le_mul_of_nonneg_left h_goal_3 (Nat.cast_nonneg _)
    _ ≤ E.sc.τ / 8 := sieve_card_bound

end exceptional_set_estimate

end spectral_character_approximation.main_structure_spectral_character_approximation

end
