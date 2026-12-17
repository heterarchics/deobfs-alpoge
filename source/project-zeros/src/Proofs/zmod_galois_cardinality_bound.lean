module

public import Proofs.diophantine_approximation_stability
public import Proofs.smoothed_dist_bounds
public import Proofs.carry_probability_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.zmod_pair_equivalence_and_subtraction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation

variable {D : Type} [Fintype D] [DecidableEq D]

def zmod_pair_equiv (q s : ℕ) : vec_mod_q D q × vec_mod_q D s ≃ vec_mod_q D q × vec_mod_q D s where
  toFun p := (fun j => p.1 j - (((p.2 j).val : ℕ) : ZMod q), p.2)
  invFun p := (fun j => p.1 j + (((p.2 j).val : ℕ) : ZMod q), p.2)
  left_inv p := by ext j <;> simp
  right_inv p := by ext j <;> simp

theorem distribution_of_negated_shift {q s : ℕ} [NeZero q] [NeZero s] {X : product_finite_type → vec_mod_q D q} {Y : product_finite_type → vec_mod_q D s}
    (h : uniform_random_variable (shifted_pair X Y)) : uniform_random_variable (fun ω j => X ω j - (((Y ω j).val : ℕ) : ZMod q)) := by
  have h2 := indep_equiv_map h (zmod_pair_equiv q s)
  exact indep_fst (E' := fun ω => Y ω) h2

omit [DecidableEq D] in
theorem basis_repr_val_eq {O : Type} [CommRing O] (bs : Module.Basis D ℤ O) {s : ℕ} (x : vec_mod_q D s) (j : D) :
    bs.repr (additive_combinatorics_sieve.Field.lift_vec_to_O bs x) j = ((x j).val : ℤ) := by
  unfold additive_combinatorics_sieve.Field.lift_vec_to_O
  rw [Module.Basis.repr_sum_self]

omit [DecidableEq D] in
theorem zmod_subtraction_as_field_map {O : Type} [CommRing O] (bs : Module.Basis D ℤ O) {q s : ℕ} (x : vec_mod_q D q) (d : vec_mod_q D s) :
    (fun j => x j - (((d j).val : ℕ) : ZMod q)) = add_basis_repr_to_zmod bs x (-(additive_combinatorics_sieve.Field.lift_vec_to_O bs d)) := by
  funext j
  simp [add_basis_repr_to_zmod, basis_repr_to_zmod, basis_repr_val_eq, sub_eq_add_neg]

theorem cardinality_bound_galois {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : main_structure_spectral_character_approximation L) {m r q : ℕ}
    (hS : E.good_norm_condition m r q) (hc : 1 ≤ E.nat_matrix_to_real) (hZT : E.Z ≤ E.sc.T) :
    (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q ≤ E.sc.τ / 8 := by
  obtain ⟨⟨⟨-, term_dkpmwk⟩, h_extra_27⟩, -⟩ := E.beta_T_bounds
  obtain ⟨-, -, h_bound_122, term_rcuemq, -⟩ := h_extra_27
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) hT
  have h1 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ analytic_approx (by omega)) h_bound_122
  have beta_ne_zero : 0 < E.g.β := by linarith
  have beta_in_t : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have h2 : E.g.β * E.sc.T ≤ E.sc.lo := le_trans (le_self_pow₀ beta_in_t (by omega)) term_rcuemq
  have h3 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.sc_lo_sq_bound
    simpa [main_structure_spectral_character_approximation.Υ, main_structure_spectral_character_approximation.P] using this
  have h_upsilon_nonneg : 0 < (E.Υ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hP2 : 2 ≤ E.P := le_trans (by norm_num) E.lower_bound_on_M
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have house_pow_le_pow_house := E.pow_le
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      have h := Nat.lt_pow_self (n := Fintype.card E.w.D) (by omega : 1 < E.P)
      exact_mod_cast h.le
    exact le_trans this (by simpa [main_structure_spectral_character_approximation.P] using house_pow_le_pow_house)
  have hq : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hS.2.1
  have h_t_2 : 0 < ((E.P ^ r : ℕ) : ℝ) := by
    have : 0 < E.P ^ r := pow_pos (by omega) r
    exact_mod_cast this
  have g_nonzero_tau : 0 ≤ E.sc.τ := E.sc.tau_positive_2.le
  have lo_le_bound : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have ha : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.sc.lo ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have from_membership : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 :=
    mul_le_mul term_dkpmwk lo_le_bound (by positivity) g_nonzero_tau
  have transfer_prop_a : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 = E.g.β ^ 3 * E.sc.T ^ 4 := by
    field_simp
  have k_at_least_three : E.sc.T ^ 3 * E.sc.T ^ 4 ≤ E.g.β ^ 3 * E.sc.T ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) h1 3
    nlinarith [pow_pos (by positivity : (0:ℝ) < E.sc.T) 4]
  have tk_plus_one_le : 8 * E.sc.T ≤ E.sc.T ^ 3 * E.sc.T ^ 4 := by
    have reduction_coordinate_height_dichotomy : (8 : ℝ) ≤ E.sc.T ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 6)
    nlinarith
  have key : (Fintype.card E.w.D : ℝ) * 8 ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 := by linarith
  calc (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q
      ≤ (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / (((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hq
    _ = (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 := by field_simp
    _ ≤ E.sc.τ / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact key

end spectral_character_approximation.main_structure_spectral_character_approximation.zmod_pair_equivalence_and_subtraction

end
