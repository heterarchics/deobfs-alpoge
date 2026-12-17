module
public import Proofs.sieve_pairing_modular_lift
public import Proofs.independent_family_props
public import Proofs.event_probability_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability

def omega_v_equiv_split (Ω v : ℕ) [NeZero Ω] [NeZero v] : ZMod (Ω * v) ≃ ZMod Ω × Fin v where
  toFun x := (((x.val % Ω : ℕ) : ZMod Ω), ⟨x.val / Ω, Nat.div_lt_of_lt_mul (ZMod.val_lt x)⟩)
  invFun p := ((p.1.val + Ω * p.2.val : ℕ) : ZMod (Ω * v))
  left_inv x := by
    simp only [ZMod.val_natCast, Nat.mod_mod]
    rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv p := by
    have sym_implies : 0 < Ω := Nat.pos_of_ne_zero (NeZero.ne Ω)
    have h1 : p.1.val < Ω := ZMod.val_lt p.1
    have hlt : p.1.val + Ω * p.2.val < Ω * v := by
      have h2 : p.2.val + 1 ≤ v := p.2.isLt
      nlinarith
    simp only [ZMod.val_cast_of_lt hlt]
    ext
    · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, ZMod.natCast_zmod_val]
    · simp only [Nat.add_mul_div_left _ _ sym_implies, Nat.div_eq_of_lt h1, zero_add]

variable {Ω v : ℕ} [NeZero Ω] [NeZero v]

theorem omega_v_split_independence {X : product_finite_type → ZMod (Ω * v)} (hX : uniform_random_variable X) :
    uniform_random_variable (fun ω => (omega_v_equiv_split Ω v (X ω)).1) ∧ uniform_random_variable (fun ω => (omega_v_equiv_split Ω v (X ω)).2) ∧
      Indep (fun ω => (omega_v_equiv_split Ω v (X ω)).1) (fun ω => (omega_v_equiv_split Ω v (X ω)).2) :=
  indep_pair_iff_probabilistic_independence_bounds_3.mp (indep_equiv_map hX (omega_v_equiv_split Ω v))

variable (w : main_construction_data_additive_combinatorics_sieve)

theorem main_construction_data_additive_combinatorics_sieve.zeta_vanishing_mod_p_power (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a)
    {E : product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E) {Γ : Type} {Z : product_finite_type → Γ} (h_indep_29 : Indep E Z) :
    inner_product_form (kernel_quotient_path_construction (w.A.res P) Z) (w.parallel_set P n a E) = 0 := by
  unfold main_construction_data_additive_combinatorics_sieve.parallel_set
  split_ifs with h
  · rw [← (w.core P).localized_construction h_indep_29.2.1, ((w.core P).embedding_preserves_gram_and_norm _ _).1, inner_symm_normed_cone_structure]
    have h_transform_valid := additive_combinatorics_sieve.Cone.cone_construction_is_cone (w.sys P h) ha
    exact inner_indep_families_zero h_indep_29 (h_transform_valid.apply_satisfies E hE) (h_transform_valid.eqv.span_implies hE) (W_Z_satisfies_predicate h_indep_29.2.1)
  · simp

end additive_combinatorics_sieve
