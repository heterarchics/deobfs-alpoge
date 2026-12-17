module
public import Proofs.diophantine_approximation_stability
public import Proofs.field_encoding_injectivity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.option_independence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem power_intermediate {E : main_structure_spectral_character_approximation L} {m r e : ℕ} (h0 : E.good_norm_condition m r (E.P ^ e))
    (h4 : E.good_norm_condition m r (E.P ^ e * E.Υ ^ 4)) : E.good_norm_condition m r (E.P ^ e * E.Υ ^ 2) := by
  obtain ⟨a1, a2, -⟩ := h0
  obtain ⟨-, -, a3⟩ := h4
  have lo_sq_bound : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hle : E.P ^ e ≤ E.P ^ e * E.Υ ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos lo_sq_bound 2)
  refine ⟨a1.trans (by exact_mod_cast hle), a2.trans hle, Or.inl ?_⟩
  have h23 : E.P ^ e * E.Υ ^ 2 * E.Υ ≤ E.P ^ e * E.Υ ^ 4 := by
    rw [mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right lo_sq_bound (by norm_num))
  rcases a3 with a3 | a3
  · exact h23.trans ((Nat.le_mul_of_pos_right _ lo_sq_bound).trans a3)
  · exact h23.trans a3.le

theorem exponent_swap {E : main_structure_spectral_character_approximation L} {m q q' : ℕ} {a b : bounded_measurable_function L} (ha : E.parameter_size_constraints_complexity_degree_bounds m a q) (hb : E.parameter_size_constraints_complexity_degree_bounds m b q') :
    E.parameter_size_constraints_complexity_degree_bounds m a q' :=
  ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, hb.2.2.2.2⟩

theorem is_zmod_reduction (E : main_structure_spectral_character_approximation L) (r : ℕ) {q : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) (o : product_finite_type) (j : E.w.D) :
    E.lift_to_power r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  simp only [main_structure_spectral_character_approximation.lift_to_power, basis_repr_to_zmod, basis_repr_rounding]
  push_cast
  rfl

theorem zmod_val_cast_divisor {n q : ℕ} [NeZero q] (h : n ∣ q) (x : ZMod q) :
    ((x.val : ℕ) : ZMod n) = ZMod.castHom h (ZMod n) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem cast_hom (E : main_structure_spectral_character_approximation L) (r : ℕ) {q : ℕ} [NeZero q] (d : E.P ^ r ∣ q) (X : product_finite_type → vec_mod_q E.w.D q)
    (o : product_finite_type) (j : E.w.D) : E.lift_to_power r X o j = ZMod.castHom d (ZMod (E.P ^ r)) (X o j) := by
  rw [is_zmod_reduction, zmod_val_cast_divisor d]

theorem composition_simplification (E : main_structure_spectral_character_approximation L) {r e : ℕ} (hr : r ≤ e) {q₂ nonvanishing_coeff q₀ to_rat_alg_hom : ℕ} [NeZero q₂] [NeZero nonvanishing_coeff]
    (h₂ : E.P ^ e ∣ q₂) (h₄ : E.P ^ e ∣ nonvanishing_coeff)
    (X : product_finite_type → vec_mod_q E.w.D q₂) (Y : product_finite_type → vec_mod_q E.w.D q₀) (H' : product_finite_type → vec_mod_q E.w.D to_rat_alg_hom) :
    E.lift_to_power r (E.add_mod_q (E.lift_mod_n r (fun ω j => -X ω j) H' nonvanishing_coeff) (E.add_mod_q X Y)) = E.lift_to_power r Y := by
  have h_t_2 : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hr
  have d₂ : E.P ^ r ∣ q₂ := h_t_2.trans h₂
  have h_dvd_trans : E.P ^ r ∣ nonvanishing_coeff := h_t_2.trans h₄
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  funext o j
  rw [cast_hom E r h_dvd_trans, is_zmod_reduction]
  simp only [main_structure_spectral_character_approximation.add_mod_q, main_structure_spectral_character_approximation.lift_mod_n, map_add, map_natCast]
  rw [zmod_val_cast_divisor d₂, map_add, map_natCast, cast_hom E r d₂, map_neg]
  push_cast
  have hz : ((E.P : ZMod (E.P ^ r))) ^ r = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [ZMod.natCast_zmod_val, hz, zero_mul, add_zero]
  abel

end spectral_character_approximation.main_structure_spectral_character_approximation.option_independence

end
