module
public import Proofs.house_bound_constant
public import Proofs.minkowski_multiplicative_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace filter_extension_data
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : matroid_structure_entropy_decomposition_determinant_3} (proj_omega_action : filter_extension_data L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem padic_val_norm_formula_padic_valuation_submodule_lattice_3 (hb : ∀ j, b j = (ω j : L)) (deg : entropy_structure A) (ℓ : Nat.Primes) (S : proj_omega_action.W.M.Sub κ)
    (hS : proj_omega_action.W.sub_module_closure_inductive S) (a : 𝓞 L) (ha : a ≠ 0) :
    proj_omega_action.local_valuation_weighted ω ℓ a S = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (finite_strict_complete_distance.theta_log_map S) := by
  classical
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have h_log_pos : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have hlg : 0 ≤ finite_strict_complete_distance.theta_log_map S := finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule S
  have hd : (Module.finrank ℚ L : ℝ) = Fintype.card D := by
    rw [Module.finrank_eq_card_basis b]
  have finrank_pos_3 : (0 : ℝ) < Fintype.card D := by
    rw [← hd]; exact_mod_cast Module.finrank_pos
  obtain ⟨C, hC⟩ := proj_omega_action.house_bound_with_constant ω hb deg S hS
  set χ : 𝓞 L → ℝ := fun x => Real.log (ℓ : ℕ) * (proj_omega_action.local_valuation_weighted ω ℓ x S).toReal with w_def_x
  have hχ : field_is_multiplicative χ := by
    intro x y hx hy
    simp only [w_def_x]
    rw [proj_omega_action.local_valuation_additive ω hb ℓ x y hx hy S,
      ENNReal.toReal_add (proj_omega_action.valuation_sub_ne_top ω hb ℓ x hx S) (proj_omega_action.valuation_sub_ne_top ω hb ℓ y hy S)]
    ring
  have hnn : ∀ x : 𝓞 L, x ≠ 0 → 0 ≤ χ x := fun x _ =>
    mul_nonneg h_log_pos.le ENNReal.toReal_nonneg
  have bound_monotone_exponent : ∀ x : 𝓞 L, x ≠ 0 →
      χ x ≤ (Fintype.card D * finite_strict_complete_distance.theta_log_map S) * Real.log (NumberField.house (x : L)) + C := by
    intro x hx
    have hw : A.sub_module_closure_inductive (proj_omega_action.e κ S) := proj_omega_action.free_implies_ext_free S hS
    have hs := deg.summable (at_4 ω (x • (1 : Matrix κ κ (𝓞 L)))) (proj_omega_action.e κ S) hw
    have hsum := A.summable_log_primes_times hs
    have hle : Real.log (ℓ : ℕ) * A.local_relative_measure ℓ (at_4 ω (x • (1 : Matrix κ κ (𝓞 L)))) (proj_omega_action.e κ S) ≤
        A.delta_i (at_4 ω (x • (1 : Matrix κ κ (𝓞 L)))) (proj_omega_action.e κ S) :=
      hsum.le_tsum ℓ (fun j _ => mul_nonneg (Real.log_nonneg (by exact_mod_cast j.2.one_lt.le))
        (by rw [A.eq_measure_toReal]; exact ENNReal.toReal_nonneg))
    have h1 : χ x = Real.log (ℓ : ℕ) * A.local_relative_measure ℓ (at_4 ω (x • (1 : Matrix κ κ (𝓞 L)))) (proj_omega_action.e κ S) := by
      simp only [w_def_x]; rw [A.eq_measure_toReal]; rfl
    rw [h1]
    exact hle.trans (hC x hx)
  have hint : ∀ q : ℤ, q ≠ 0 →
      χ (q : 𝓞 L) = (Fintype.card D * finite_strict_complete_distance.theta_log_map S) * (padicValInt ℓ q : ℝ) * Real.log (ℓ : ℕ) := by
    intro q hq
    simp only [w_def_x]
    rw [proj_omega_action.local_valuation_of_rational_integer ω ℓ q hq S, ENNReal.toReal_ofReal (by positivity)]
    ring
  have key := hχ.chi_equals_padic_val_formula (ℓ := (ℓ : ℕ)) hnn bound_monotone_exponent hint a ha
  simp only [w_def_x] at key
  rw [hd] at key
  have hT : (proj_omega_action.local_valuation_weighted ω ℓ a S).toReal =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * finite_strict_complete_distance.theta_log_map S := by
    have h2 : Real.log (ℓ : ℕ) * (proj_omega_action.local_valuation_weighted ω ℓ a S).toReal =
        Real.log (ℓ : ℕ) * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * finite_strict_complete_distance.theta_log_map S) := by
      rw [key]; field_simp
    exact mul_left_cancel₀ h_log_pos.ne' h2
  rw [← ENNReal.ofReal_toReal (proj_omega_action.valuation_sub_ne_top ω hb ℓ a ha S), hT,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

end filter_extension_data

end additive_combinatorics_sieve.Field
