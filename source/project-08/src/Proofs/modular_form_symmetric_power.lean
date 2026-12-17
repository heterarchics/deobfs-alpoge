module
public import Proofs.q_expansion_algebra
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups

variable {A : Type*} [CommRing A] [Algebra A ℂ]

theorem hasSum_qexp_modular_form.modular_form_symmetric_power_in_ideal {ι : Type*} [Fintype ι] (I : Ideal A) {N b : ℕ}
    {F : ι → ℍ → ℂ} {c : ι → ℕ → A} (hc : ∀ i n, c i n ∈ I)
    (hF : ∀ i, hasSum_qexp_modular_form N b (c i) (F i)) (k : ℕ) :
    ∃ e : ℕ → A, (∀ n, e n ∈ I ^ k) ∧
      hasSum_qexp_modular_form N (k * b) e fun τ ↦ (Finset.univ.val.map fun i ↦ F i τ).esymm k := by
  classical
  choose e he hs using fun t : Finset ι ↦
    hasSum_qexp_modular_form.qexpansion_prod_ideal_power I t (fun i _ n ↦ hc i n) (fun i _ ↦ hF i)
  refine ⟨fun n ↦ ∑ t ∈ Finset.univ.powersetCard k, e t n, fun n ↦ ?_, fun τ ↦ ?_⟩
  · refine Ideal.sum_mem _ fun t ht ↦ ?_
    rw [← (Finset.mem_powersetCard.1 ht).2]
    exact he t n
  · have h := hasSum_sum (s := Finset.univ.powersetCard k) fun t _ ↦ hs t τ
    dsimp only
    rw [Finset.esymm_map_val, Finset.mul_sum]
    convert h using 1
    · funext n
      simp only [map_sum, Finset.sum_mul]
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [(Finset.mem_powersetCard.1 ht).2]

end ModularForm
