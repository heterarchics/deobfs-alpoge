module

public import Proofs.sieve_cone_construction
public import Proofs.coordinate_sigma_measurability
public import Proofs.zmod_lift_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.top_bound_squared

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem top_eval_bound (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {r : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] {q₁ m : ℕ}
    [NeZero q₁] [NeZero m] (X : Fin (r + 1) × ν → product_finite_type → vec_mod_q w.D q₁) (T : product_finite_type → Fin (r + 1) × ν → vec_mod_q w.D m)
    (hU : uniform_random_variable (shifted_pair (fun o x => X x o) T)) {S : ℝ} (hH : H (shifted_pair (fun o x => X x o) T) ≤ S ^ 2) (B : partition_block)
    (j : Fin (r + 1)) (hB : B.Is (shifted_pair T fun o (x : {x : Fin (r + 1) × ν // x.1 < j}) => X x o)) :
    norm_from_origin (B.top w.W) ^ 2 ≤ S ^ 2 := by
  rw [hB.top, norm_sq_W_eq_H hB.depends_on]
  refine (additive_combinatorics_sieve.entropy_upper_bound_log_card hB.depends_on).trans ?_
  have hsurj : Function.Surjective (fun p : (Fin (r + 1) × ν → vec_mod_q w.D q₁) ×
      (Fin (r + 1) × ν → vec_mod_q w.D m) =>
      (p.2, fun x : {x : Fin (r + 1) × ν // x.1 < j} => p.1 x.1)) := by
    rintro ⟨t, g⟩
    refine ⟨(fun x => if hx : x.1 < j then g ⟨x, hx⟩ else 0, t), Prod.ext rfl (funext fun x => ?_)⟩
    exact dif_pos x.2
  have hc := Fintype.card_le_of_surjective _ hsurj
  calc Real.log (Fintype.card ((Fin (r + 1) × ν → vec_mod_q w.D m) ×
        ({x : Fin (r + 1) × ν // x.1 < j} → vec_mod_q w.D q₁)))
      ≤ Real.log (Fintype.card ((Fin (r + 1) × ν → vec_mod_q w.D q₁) ×
        (Fin (r + 1) × ν → vec_mod_q w.D m))) :=
        Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hc)
    _ = H (shifted_pair (fun o x => X x o) T) := (uniform_random_variable.H hU).symm
    _ ≤ S ^ 2 := hH

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.top_bound_squared
