import Mathlib
import Proofs.log_height_invariance
import Proofs.elliptic_lattice_period_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.G.log_embedding_height_bound

open NumberField

noncomputable section

theorem log_embedding_bounded_by_height {K : Type} [Field K] [NumberField K] (φ : K →+* ℂ) (x : K) :
    Real.log ‖φ x‖ ≤ Height.logHeight₁ x := by
  have h := NumberField.logHeight₁_eq x
  set w := InfinitePlace.mk φ
  have hw : w x = ‖φ x‖ := InfinitePlace.apply φ x
  have h1 : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v x) :=
    finsum_nonneg fun v => Real.posLog_nonneg
  have h2 : (w.mult : ℝ) * Real.posLog (w x) ≤
      ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v x) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K => (v.mult : ℝ) * Real.posLog (v x))
      (fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h3 : Real.posLog (w x) ≤ (w.mult : ℝ) * Real.posLog (w x) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h4 : Real.log (w x) ≤ Real.posLog (w x) := by
    rw [Real.posLog]; exact le_max_right _ _
  have h5 : Real.log (w x) = Real.log ‖φ x‖ := by rw [hw]
  linarith

end

end abc_analytic_foundation.G.log_embedding_height_bound

namespace abc_analytic_foundation.G

open abc_analytic_foundation.G.log_embedding_height_bound

theorem bounded_log_height_conjecture_holds : abc_analytic_foundation.G.elliptic_curve_lattice_period.bounded_log_height_conjecture_elliptic_curve_lattice_period := by
  intro F hF x
  have : NumberField F := {}
  rw [← elliptic_torsion_conjecture.G.log_height_degree_scaling_proof F x]
  exact log_embedding_bounded_by_height F.val.toRingHom x

theorem group_property_g : abc_analytic_foundation.G.elliptic_curve_lattice_period.log_bound_inequality_elliptic_curve_lattice_period := by
  intro x hx
  have hx0 : 0 < x := by linarith
  set t := x ^ ((1 : ℝ) / 4) with ht
  have flat_subproperty_from_valuation_separation : 1 ≤ t := Real.one_le_rpow hx (by norm_num)
  have hlt : Real.log t = (1 / 4) * Real.log x := Real.log_rpow hx0 _
  have hle : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have reduction_coordinate_height_dichotomy : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  rw [Real.log_mul (by norm_num) hx0.ne']
  nlinarith

end abc_analytic_foundation.G
