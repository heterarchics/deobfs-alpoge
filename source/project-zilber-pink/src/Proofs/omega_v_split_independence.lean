module
public import Proofs.zmod_independence_vanishing
public import Proofs.reduction_mod_prime_power
public import Proofs.basis_unit_mod_powers

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability additive_combinatorics_sieve.Field

section Cube
variable {D : Type} [Fintype D] [DecidableEq D] {Ω v : ℕ} [NeZero Ω] [NeZero v]

def omega_v_equiv_split (D : Type) (Ω v : ℕ) [NeZero Ω] [NeZero v] : uniform_ball D (Ω * v) ≃ uniform_ball D Ω × (D → Fin v) where
  toFun x := (fun j => (additive_combinatorics_sieve.omega_v_equiv_split Ω v (x j)).1, fun j => (additive_combinatorics_sieve.omega_v_equiv_split Ω v (x j)).2)
  invFun p := fun j => (additive_combinatorics_sieve.omega_v_equiv_split Ω v).symm (p.1 j, p.2 j)
  left_inv x := by
    funext j
    simp
  right_inv p := by
    ext j
    · simp
    · simp

theorem omega_v_split_snd_val (x : uniform_ball D (Ω * v)) (j : D) :
    ((omega_v_equiv_split D Ω v x).2 j).val = quotient_by_omega Ω x j := rfl

theorem omega_v_split_independence {X : saturation_set → uniform_ball D (Ω * v)} (hX : proper_analytic_action_data X) :
    proper_analytic_action_data (fun ω => (omega_v_equiv_split D Ω v (X ω)).1) ∧ proper_analytic_action_data (fun ω => (omega_v_equiv_split D Ω v (X ω)).2) ∧
      Indep (fun ω => (omega_v_equiv_split D Ω v (X ω)).1) (fun ω => (omega_v_equiv_split D Ω v (X ω)).2) :=
  indep_pair_iff_probabilistic_independence_bounds_3.mp (equiv_preserves_valid_config hX (omega_v_equiv_split D Ω v))

theorem omega_v_split_basis_coord {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (x : uniform_ball D (Ω * v)) :
    inv_apply_2 b x = inv_apply_2 b (omega_v_equiv_split D Ω v x).1 + ∑ c, (((Ω * ((omega_v_equiv_split D Ω v x).2 c).val : ℕ) : ℤ)) • b c := by
  unfold inv_apply_2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← add_smul]
  congr 1
  show (((x c).val : ℕ) : ℤ) = (((((x c).val % Ω : ℕ) : ZMod Ω).val : ℕ) : ℤ) + ((Ω * ((x c).val / Ω) : ℕ) : ℤ)
  rw [ZMod.val_natCast, Nat.mod_mod]
  exact_mod_cast (Nat.mod_add_div _ _).symm

end Cube

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem zeta_vanishing_mod_p_power (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a)
    {E : saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data E) {Γ : Type} {Z : saturation_set → Γ} (h_indep_15 : Indep E Z) :
    fin_sum_inclusion (gamma_condition (w.A.res P) Z) (w.omega_is_good.span_membership_set P n a E) = 0 :=
  w.omega_is_good.zeta_vanishing_mod_p_power P ha hE h_indep_15

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
