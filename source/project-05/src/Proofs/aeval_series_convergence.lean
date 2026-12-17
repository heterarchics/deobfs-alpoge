module
public import Proofs.power_series_fractions

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open MvPolynomial

theorem sum_product_convergence {ι T F α : Type} [Field F] [Fintype α] {x : ι → F}
    {w : ι → MvPowerSeries T F} {c g : α → MvPowerSeries T F}
    (hc : ∀ a, formally_rational_at_point x w (c a)) (hg : ∀ a, formally_rational_at_point x w (g a)) :
    formally_rational_at_point x w (∑ a, c a * g a) :=
  mem_convergent_power_series_subalgebra.1 <| Subalgebra.sum_mem _ fun a _ =>
    Subalgebra.mul_mem _ (mem_convergent_power_series_subalgebra.2 (hc a)) (mem_convergent_power_series_subalgebra.2 (hg a))

theorem aeval_convergence {ι T F k σ : Type} [Field F] [Field k] [Algebra k F] {x : ι → F}
    {w : ι → MvPowerSeries T F} (v : σ → ι) (p : MvPolynomial σ k) :
    formally_rational_at_point x w (aeval (fun s => w (v s)) p) := by
  have h : aeval (fun s => w (v s)) p =
      aeval w (MvPolynomial.map (algebraMap k F) (rename v p)) := by
    rw [aeval_map_algebraMap, aeval_rename]
    rfl
  rw [h]
  exact ⟨MvPolynomial.map (algebraMap k F) (rename v p), 1, by simp, by simp⟩

end valuation_height_bounds_4.derivations_and_power_series_independence
