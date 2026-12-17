module

public import Proofs.sieve_cone_construction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.crt_approximation_existence

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def combine_zmod_values_via_crt (w : main_construction_data_additive_combinatorics_sieve L) {κ : Type} {r : ℕ} (q₂ m q₃ : ℕ) (v : ℤ) (Z : κ × Fin (r + 1) → product_finite_type → vec_mod_q w.D q₂)
    (U : κ × Fin (r + 1) → product_finite_type → vec_mod_q w.D m) : κ × Fin (r + 1) × w.D → product_finite_type → ZMod q₃ :=
  fun ν o => cone_evaluation_bounds.binomial_power_matrix (v : ZMod q₃)
    (fun l => ((((Z (ν.1, l) o ν.2.2).val + q₂ * (U (ν.1, l) o ν.2.2).val : ℕ)) : ZMod q₃)) ν.2.1

theorem combined_zmod_preserves_property (w : main_construction_data_additive_combinatorics_sieve L) {κ : Type} [Fintype κ] [DecidableEq κ] {r : ℕ} {q₂ m q₃ : ℕ} [NeZero q₂]
    [NeZero m] [NeZero q₃] (hq3_2 : q₃ = q₂ * m) (v : ℤ) (Z : κ × Fin (r + 1) → product_finite_type → vec_mod_q w.D q₂)
    (U : κ × Fin (r + 1) → product_finite_type → vec_mod_q w.D m) (hZU : uniform_random_variable (shifted_pair (fun o ν => Z ν o) fun o ν => U ν o)) :
    uniform_random_variable fun o ν => combine_zmod_values_via_crt w q₂ m q₃ v Z U ν o := by
  classical
  subst hq3_2
  have norm_inv_two_rat_le_one : 0 < q₂ := Nat.pos_of_ne_zero (NeZero.ne q₂)
  have h_bit_decode_eq : Function.Injective fun index_map_fin2_to_fin7 : ZMod q₂ × ZMod m =>
      (((index_map_fin2_to_fin7.1.val + q₂ * index_map_fin2_to_fin7.2.val : ℕ)) : ZMod (q₂ * m)) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only at h
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    have ha' := ZMod.val_lt a'
    have hb' := ZMod.val_lt b'
    have hlt : a.val + q₂ * b.val < q₂ * m := by nlinarith
    have hlt' : a'.val + q₂ * b'.val < q₂ * m := by nlinarith
    have h2 := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] at h2
    have e1 : a.val = a'.val := by
      have h3 := congrArg (· % q₂) h2
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at h3
      exact h3
    have e2 : b.val = b'.val := by
      rw [e1] at h2
      exact Nat.eq_of_mul_eq_mul_left norm_inv_two_rat_le_one (Nat.add_left_cancel h2)
    exact Prod.ext (ZMod.val_injective _ e1) (ZMod.val_injective _ e2)
  have pair_shift_succ : Function.Injective (cone_evaluation_bounds.binomial_power_matrix (r := r) ((v : ℤ) : ZMod (q₂ * m))) := by
    have det_bound_divisibility : (cone_evaluation_bounds.binomial_lower_triangular_matrix r ((v : ℤ) : ZMod (q₂ * m))).det = 1 := by
      rw [Matrix.det_of_upperTriangular]
      · simp [cone_evaluation_bounds.binomial_lower_triangular_matrix]
      · intro i j hij
        simp [cone_evaluation_bounds.binomial_lower_triangular_matrix, Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij)]
    intro x y hxy
    unfold cone_evaluation_bounds.binomial_power_matrix at hxy
    have hinv : (cone_evaluation_bounds.binomial_lower_triangular_matrix r ((v : ℤ) : ZMod (q₂ * m)))⁻¹ * cone_evaluation_bounds.binomial_lower_triangular_matrix r ((v : ℤ) : ZMod (q₂ * m)) = 1 :=
      Matrix.nonsing_inv_mul _ (by rw [det_bound_divisibility]; exact isUnit_one)
    calc x = ((cone_evaluation_bounds.binomial_lower_triangular_matrix r ((v : ℤ) : ZMod (q₂ * m)))⁻¹ * cone_evaluation_bounds.binomial_lower_triangular_matrix r ((v : ℤ) : ZMod (q₂ * m))).mulVec x := by
          rw [hinv, Matrix.one_mulVec]
      _ = ((cone_evaluation_bounds.binomial_lower_triangular_matrix r ((v : ℤ) : ZMod (q₂ * m)))⁻¹ * cone_evaluation_bounds.binomial_lower_triangular_matrix r ((v : ℤ) : ZMod (q₂ * m))).mulVec y := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
      _ = y := by rw [hinv, Matrix.one_mulVec]
  let Φ : ((κ × Fin (r + 1) → vec_mod_q w.D q₂) × (κ × Fin (r + 1) → vec_mod_q w.D m)) →
      (κ × Fin (r + 1) × w.D → ZMod (q₂ * m)) := fun root_of_unity_or_theta ν =>
    cone_evaluation_bounds.binomial_power_matrix ((v : ℤ) : ZMod (q₂ * m))
      (fun l => (((root_of_unity_or_theta.1 (ν.1, l) ν.2.2).val + q₂ * (root_of_unity_or_theta.2 (ν.1, l) ν.2.2).val : ℕ) : ZMod (q₂ * m))) ν.2.1
  have hΦ : Function.Injective Φ := by
    rintro ⟨z, u⟩ ⟨z', u'⟩ h
    have key : ∀ β ι l, z (β, l) ι = z' (β, l) ι ∧ u (β, l) ι = u' (β, l) ι := by
      intro β ι l
      have h1 := pair_shift_succ (a₁ := fun l => (((z (β, l) ι).val + q₂ * (u (β, l) ι).val : ℕ) : ZMod (q₂ * m)))
        (a₂ := fun l => (((z' (β, l) ι).val + q₂ * (u' (β, l) ι).val : ℕ) : ZMod (q₂ * m)))
        (funext fun i => congrFun h (β, i, ι))
      have h2 := h_bit_decode_eq (a₁ := (z (β, l) ι, u (β, l) ι)) (a₂ := (z' (β, l) ι, u' (β, l) ι)) (congrFun h1 l)
      exact ⟨(Prod.ext_iff.mp h2).1, (Prod.ext_iff.mp h2).2⟩
    simp only [Prod.mk.injEq]
    exact ⟨funext fun ν => funext fun ι => (key ν.1 ι ν.2).1, funext fun ν => funext fun ι => (key ν.1 ι ν.2).2⟩
  have hcard : Fintype.card ((κ × Fin (r + 1) → vec_mod_q w.D q₂) × (κ × Fin (r + 1) → vec_mod_q w.D m)) =
      Fintype.card (κ × Fin (r + 1) × w.D → ZMod (q₂ * m)) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card,
      Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, ← mul_pow]
    ring
  have hbij := (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ, hcard⟩
  have h := independent_family_measure.indep_equiv_map hZU (Equiv.ofBijective Φ hbij)
  exact ⟨h.1, fun c => (h.2 c).trans (by congr!)⟩

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.crt_approximation_existence
