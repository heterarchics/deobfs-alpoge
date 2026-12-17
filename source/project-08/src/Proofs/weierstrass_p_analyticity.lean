module
public import Proofs.periodic_auxiliary_bounds

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.period_pair_main_theorem

open diophantine_approximation_height_bounds

private lemma weierstrassP_analytic_off_lattice (Λ : PeriodPair) {w : ℂ} (hw : w ∉ Λ.lattice) :
    AnalyticAt ℂ Λ.weierstrassP w :=
  Λ.differentiableOn_weierstrassP.analyticAt (Λ.isClosed_lattice.isOpen_compl.mem_nhds hw)

theorem analyticity_away_from_lattice_period_pair_main_theorem_2 : analyticity_away_from_lattice_period_pair_main_theorem_3 := by
  intro p _ Λ c z hz
  have factor : ∀ (i : Fin 2) (a : Fin 2 → ZMod p),
      AnalyticAt ℂ (fun w : Fin 2 → ℂ => Λ.weierstrassP (w i + lattice_point_from_zmod_pair Λ a)) z := by
    intro i a
    have affine : AnalyticAt ℂ (fun w : Fin 2 → ℂ => w i + lattice_point_from_zmod_pair Λ a) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt z |>.add
        analyticAt_const
    exact AnalyticAt.comp (f := fun w : Fin 2 → ℂ => w i + lattice_point_from_zmod_pair Λ a)
      (weierstrassP_analytic_off_lattice Λ (hz i a)) affine
  unfold weierstrass_sum
  exact Finset.analyticAt_fun_sum _ fun m _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => factor i (m i))

end valuation_height_bounds_4.main_result_and_hypothesis_chain.period_pair_main_theorem
