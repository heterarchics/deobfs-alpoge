module
public import Proofs.zmod_product_independence
public import Proofs.reduction_modulo_prime_power
public import Proofs.basis_unit_mod_prime_power

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability additive_combinatorics_sieve.Field

section Cube
variable {D : Type} [Fintype D] [DecidableEq D] {Ω v : ℕ} [NeZero Ω] [NeZero v]

def omega_v_equiv_split (D : Type) (Ω v : ℕ) [NeZero Ω] [NeZero v] : vec_mod_q D (Ω * v) ≃ vec_mod_q D Ω × (D → Fin v) where
  toFun x := (fun j => (additive_combinatorics_sieve.omega_v_equiv_split Ω v (x j)).1, fun j => (additive_combinatorics_sieve.omega_v_equiv_split Ω v (x j)).2)
  invFun p := fun j => (additive_combinatorics_sieve.omega_v_equiv_split Ω v).symm (p.1 j, p.2 j)
  left_inv x := by
    funext j
    simp
  right_inv p := by
    ext j
    · simp
    · simp

theorem omega_v_split_snd_val (x : vec_mod_q D (Ω * v)) (j : D) :
    ((omega_v_equiv_split D Ω v x).2 j).val = quotient_by_omega Ω x j := rfl

theorem omega_v_split_independence {X : product_finite_type → vec_mod_q D (Ω * v)} (hX : uniform_random_variable X) :
    uniform_random_variable (fun ω => (omega_v_equiv_split D Ω v (X ω)).1) ∧ uniform_random_variable (fun ω => (omega_v_equiv_split D Ω v (X ω)).2) ∧
      Indep (fun ω => (omega_v_equiv_split D Ω v (X ω)).1) (fun ω => (omega_v_equiv_split D Ω v (X ω)).2) :=
  indep_pair_iff_probabilistic_independence_bounds_3.mp (indep_equiv_map hX (omega_v_equiv_split D Ω v))

theorem omega_v_split_basis_coord {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (x : vec_mod_q D (Ω * v)) :
    lift_vec_to_O b x = lift_vec_to_O b (omega_v_equiv_split D Ω v x).1 + ∑ c, (((Ω * ((omega_v_equiv_split D Ω v x).2 c).val : ℕ) : ℤ)) • b c := by
  unfold lift_vec_to_O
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
    {E : product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E) {Γ : Type} {Z : product_finite_type → Γ} (h_indep_29 : Indep E Z) :
    inner_product_form (kernel_quotient_path_construction (w.A.res P) Z) (w.omega_is_good.parallel_set P n a E) = 0 :=
  w.omega_is_good.zeta_vanishing_mod_p_power P ha hE h_indep_29

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
