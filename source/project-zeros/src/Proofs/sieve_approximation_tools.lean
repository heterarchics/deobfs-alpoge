module

public import Proofs.diophantine_approximation_stability
public import Proofs.zmod_fiber_count_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sieve_approximation_tools
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem outer_measure_subadditivity_2 {κ : Type} [Fintype κ] (A : κ → product_finite_type → Prop) :
    probability_x (fun o => ∃ i, A i o) ≤ ∑ i, probability_x (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset κ), {o | A i o} := by ext; simp
  unfold probability_x
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem basis_repr_rounding {D : Type} [Fintype D] [DecidableEq D] {O : Type} [CommRing O]
    (b : Module.Basis D ℤ O) {n : ℕ} (x : vec_mod_q D n) (j : D) : b.repr (additive_combinatorics_sieve.Field.lift_vec_to_O b x) j = ((x j).val : ℤ) := by
  unfold additive_combinatorics_sieve.Field.lift_vec_to_O
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

private theorem is_zmod_reduction (E : main_structure_spectral_character_approximation L) (r : ℕ) {q : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) (o : product_finite_type) (j : E.w.D) :
    E.lift_to_power r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  classical
  simp only [main_structure_spectral_character_approximation.lift_to_power, basis_repr_to_zmod]
  rw [basis_repr_rounding]

private theorem bound_N_times_T_inv (E : main_structure_spectral_character_approximation L) (hE : E.valid_encoding_structure_conditional_midpoint_protocol 1) {m r a b : ℕ} (ha : E.good_norm_condition m r a) (hb : E.good_norm_condition m r b)
    (ha0 : 0 < a) (corollary_Q : 0 < b) :
    (Fintype.card E.w.D : ℝ) * (((E.P ^ r : ℕ) : ℝ) * ((a : ℝ) + b) / ((a : ℝ) * b)) ≤ E.sc.τ / 32 := by
  obtain ⟨⟨⟨-, term_dkpmwk⟩, -, -, h_bound_122, hlo, -⟩, -⟩ := E.beta_T_bounds
  obtain ⟨hcR, hZT, -⟩ := hE
  have hT := E.sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := by linarith
  have one_le_exp_beta : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ analytic_approx (by omega)) h_bound_122
  have beta_in_t : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) hlo
  have h_lo_le_one : 0 < E.sc.lo := by nlinarith
  have beta_ne_zero : 0 < E.g.β := by linarith
  have hτ : E.g.β⁻¹ ≤ E.sc.τ := term_dkpmwk
  have lam_pow_bound := E.lower_bound_on_M
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < E.P ^ Fintype.card E.w.D := Nat.lt_pow_self (by unfold main_structure_spectral_character_approximation.P; omega)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ ((E.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast h1.le
    exact h2.trans E.pow_le
  have h_power_bound_23 : E.Z ≤ E.sc.T := by simpa using hZT
  have lo_sq_bound : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.sc_lo_sq_bound
    unfold main_structure_spectral_character_approximation.Υ
    push_cast
    exact this
  have h_upsilon_nonneg : 0 < (E.Υ : ℝ) := lt_of_lt_of_le (by positivity) lo_sq_bound
  have hq : ∀ c : ℕ, E.good_norm_condition m r c → 0 < c → ((E.P ^ r : ℕ) : ℝ) / c ≤ 1 / E.sc.lo ^ 4 := by
    intro c hc hc0
    have h1 : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ c := by exact_mod_cast hc.2.1
    have h_c0_ne_zero : (0 : ℝ) < c := by exact_mod_cast hc0
    rw [div_le_div_iff₀ h_c0_ne_zero (by positivity)]
    have h4 : E.sc.lo ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (E.P ^ r)]
  have hsplit : ((E.P ^ r : ℕ) : ℝ) * ((a : ℝ) + b) / ((a : ℝ) * b) =
      ((E.P ^ r : ℕ) : ℝ) / a + ((E.P ^ r : ℕ) : ℝ) / b := by
    have : (0 : ℝ) < a := by exact_mod_cast ha0
    have : (0 : ℝ) < b := by exact_mod_cast corollary_Q
    field_simp
    ring
  rw [hsplit]
  have h2 : ((E.P ^ r : ℕ) : ℝ) / a + ((E.P ^ r : ℕ) : ℝ) / b ≤ 2 / E.sc.lo ^ 4 := by
    have e2 : 2 / E.sc.lo ^ 4 = 1 / E.sc.lo ^ 4 + 1 / E.sc.lo ^ 4 := by ring
    linarith [hq a ha ha0, hq b hb corollary_Q]
  have hdn : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h3 : (Fintype.card E.w.D : ℝ) * (2 / E.sc.lo ^ 4) ≤ E.sc.τ / 32 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have log_4_le_3 : (E.g.β * E.sc.T) ^ 4 ≤ E.sc.lo ^ 4 := pow_le_pow_left₀ (by positivity) beta_in_t 4
    have h_tau_fixed_2 : 1 ≤ E.sc.τ * E.g.β := by
      have := mul_le_mul_of_nonneg_right hτ beta_ne_zero.le
      rwa [inv_mul_cancel₀ beta_ne_zero.ne'] at this
    have h_size_bound : (64 : ℝ) ≤ E.sc.T ^ 3 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3)
    have cumulative_implication : 64 * E.sc.T ≤ E.sc.T ^ 4 := by
      calc 64 * E.sc.T ≤ E.sc.T ^ 3 * E.sc.T := mul_le_mul_of_nonneg_right h_size_bound (by linarith)
        _ = E.sc.T ^ 4 := by ring
    have h_c_le_beta : 1 ≤ E.g.β ^ 3 := one_le_pow₀ (by linarith)
    have g_nonzero_tau : 0 < E.sc.τ := by
      have := E.sc.tau_positive_2; exact this
    have ceiling_quotient_formula : E.sc.τ * (E.g.β * E.sc.T) ^ 4 ≤ E.sc.τ * E.sc.lo ^ 4 := mul_le_mul_of_nonneg_left log_4_le_3 g_nonzero_tau.le
    have degree_formula_local_embedding_approximation : E.sc.τ * (E.g.β * E.sc.T) ^ 4 = (E.sc.τ * E.g.β) * (E.g.β ^ 3 * E.sc.T ^ 4) := by ring
    have unit_shift_lemma : E.sc.T ^ 4 ≤ (E.sc.τ * E.g.β) * (E.g.β ^ 3 * E.sc.T ^ 4) := by
      have h5 : E.sc.T ^ 4 ≤ E.g.β ^ 3 * E.sc.T ^ 4 := le_mul_of_one_le_left (by positivity) h_c_le_beta
      have reduction_coordinate_height_dichotomy := mul_le_mul h_tau_fixed_2 h5 (by positivity) (by positivity)
      simpa using reduction_coordinate_height_dichotomy
    linarith [hd, h_power_bound_23, cumulative_implication]
  exact (mul_le_mul_of_nonneg_left h2 hdn).trans h3

theorem sieve_approximation_existence_sieve_approximation_tools : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q q' : ι → ℕ) [∀ z, NeZero (q z)]
      [∀ z, NeZero (q' z)] (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z)), (∀ z, E.good_norm_condition m r (q z)) →
      (∀ z, E.good_norm_condition m r (q' z)) → E.family_independence X →
      ∃ X' : ∀ z, product_finite_type → vec_mod_q E.w.D (q' z), E.family_independence X' ∧
        ∀ z, probability_x (fun o => E.lift_to_power r (X z) o ≠ E.lift_to_power r (X' z) o) ≤ E.sc.τ / 32 := by
  refine ⟨1, fun E hE ι _ _ m r q q' _ _ X hq hq' hX => ?_⟩
  classical
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  choose φ hφ using fun z => fiber_count_zmod_approx.swap_product_zmod_approx (q z) (q' z) (E.P ^ r)
  obtain ⟨W, h_unique_2, h_surj_4⟩ := exists_independent_rename ((z : ι) → vec_mod_q E.w.D (q' z)) hX.1
  have h_lift_preserves_pair : uniform_random_variable (shifted_pair W fun o z => X z o) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_unique_2, hX, h_surj_4⟩
  let G : ((z : ι) → vec_mod_q E.w.D (q' z)) × ((z : ι) → vec_mod_q E.w.D (q z)) ≃
      ((z : ι) → vec_mod_q E.w.D (q' z)) × ((z : ι) → vec_mod_q E.w.D (q z)) :=
    { toFun := fun p => (fun z j => (φ z (p.2 z j, p.1 z j)).1, fun z j => (φ z (p.2 z j, p.1 z j)).2)
      invFun := fun p => (fun z j => ((φ z).symm (p.1 z j, p.2 z j)).2,
        fun z j => ((φ z).symm (p.1 z j, p.2 z j)).1)
      left_inv := fun p => by ext z j <;> simp
      right_inv := fun p => by ext z j <;> simp }
  have hG := independent_family_measure.indep_equiv_map h_lift_preserves_pair G
  let X' : ∀ z, product_finite_type → vec_mod_q E.w.D (q' z) := fun z o j => (φ z (X z o j, W o z j)).1
  refine ⟨X', independent_family_measure.indep_fst (E' := fun o => (G (W o, fun z => X z o)).2) hG, fun z => ?_⟩
  let H : ((z : ι) → vec_mod_q E.w.D (q' z)) × ((z : ι) → vec_mod_q E.w.D (q z)) ≃
      ((z : ι) → E.w.D → ZMod (q z) × ZMod (q' z)) :=
    { toFun := fun p z j => (p.2 z j, p.1 z j)
      invFun := fun f => (fun z j => (f z j).2, fun z j => (f z j).1)
      left_inv := fun p => rfl
      right_inv := fun f => rfl }
  have h1 := independent_family_measure.indep_equiv_map h_lift_preserves_pair H
  have h2 := ((indep_pi_iff (E := fun z o => H (shifted_pair W (fun o z => X z o) o) z)).1 h1).1 z
  have hypothesis_name_2 : ∀ j, uniform_random_variable (fun o => (X z o j, W o z j)) := fun j =>
    ((indep_pi_iff (E := fun j o => (X z o j, W o z j))).1 h2).1 j
  have hres : ∀ o, E.lift_to_power r (X z) o ≠ E.lift_to_power r (X' z) o → ∃ j,
      (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r)) := by
    intro o h
    by_contra hc
    push Not at hc
    apply h
    funext j
    rw [is_zmod_reduction, is_zmod_reduction, hc j]
  have hj : ∀ j, probability_x (fun o => (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) ≤
      ((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) / ((q z : ℝ) * q' z) := by
    intro j
    have he : probability_x (fun o => (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) =
        gl_index_type.probability_x (fun p : ZMod (q z) × ZMod (q' z) =>
          (((φ z p).1.val : ℤ) : ZMod (E.P ^ r)) ≠ ((p.1.val : ℤ) : ZMod (E.P ^ r))) :=
      independent_family_measure.probability_of_preimage (hypothesis_name_2 j) (fun p : ZMod (q z) × ZMod (q' z) =>
        (((φ z p).1.val : ℤ) : ZMod (E.P ^ r)) ≠ ((p.1.val : ℤ) : ZMod (E.P ^ r)))
    rw [he]
    unfold gl_index_type.probability_x
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    have hc := hφ z
    have zero_character_bounded_denominator : (0 : ℝ) < (q z : ℝ) * q' z := by
      have := NeZero.pos (q z); have := NeZero.pos (q' z); positivity
    rw [Nat.cast_mul, div_le_div_iff_of_pos_right zero_character_bounded_denominator]
    have hc' : (((Finset.univ.filter fun p : ZMod (q z) × ZMod (q' z) =>
        (((φ z p).1.val : ℤ) : ZMod (E.P ^ r)) ≠ ((p.1.val : ℤ) : ZMod (E.P ^ r))).card : ℕ) : ℝ) ≤
        ((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) := by exact_mod_cast hc
    convert hc' using 3
    ext p
    simp
  have hfin := bound_N_times_T_inv E hE (hq z) (hq' z) (NeZero.pos _) (NeZero.pos _)
  calc probability_x (fun o => E.lift_to_power r (X z) o ≠ E.lift_to_power r (X' z) o)
      ≤ probability_x (fun o => ∃ j, (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) :=
        measureReal_mono fun o ho => hres o ho
    _ ≤ ∑ j, probability_x (fun o => (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) :=
        outer_measure_subadditivity_2 _
    _ ≤ ∑ _j : E.w.D, ((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) / ((q z : ℝ) * q' z) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = (Fintype.card E.w.D : ℝ) * (((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) / ((q z : ℝ) * q' z)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ E.sc.τ / 32 := hfin

end spectral_character_approximation.main_structure_spectral_character_approximation.sieve_approximation_tools

end
