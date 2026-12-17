module

public import Proofs.height_bound_equivalence
import Proofs.finite_place_padic_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.pair_nonvanishing_indexed_family
open NumberField MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.matrix_filtration_data

variable {Z σ ν : Type} [Fintype σ] [DecidableEq σ]

private lemma infinite_place_log_sum_identity (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (a : InfinitePlace ℚ → σ → σ ⊕ ν) :
    ∑ w : InfinitePlace ℚ, w.mult * Real.log (w (cauchy_determinant x v (a w))) =
      Real.log |((cauchy_determinant x v (a Rat.infinitePlace) : ℚ) : ℝ)| := by
  rw [Fintype.sum_unique]
  rw [Subsingleton.elim (default : InfinitePlace ℚ) Rat.infinitePlace, Rat.isReal_infinitePlace.mult_eq_one,
    Rat.infinitePlace_apply]
  simp

open Classical in
private lemma finite_place_log_sum_rewrite (e : FinitePlace ℚ ≃ Nat.Primes)
    (he : ∀ w : FinitePlace ℚ, Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧
      ∀ t : ℚ, w t = bounded_height_framework.V.adelic_transcendence_setup.weighted_norm_adelic_transcendence_setup (some (e w)) t)
    (z : Z → ℚ) (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (b : Nat.Primes → σ → σ ⊕ ν) :
    ∑ᶠ w : FinitePlace ℚ, (Real.log (w (cauchy_determinant x v (b (e w)))) -
        if (∀ j, z j ≠ 0 → w (z j) = 1) ∧ ∃ s, w (x (b (e w) s)) ≠ 1 then height_bound_specialization.local_height_weight w else 0) =
      ∑ᶠ q : Nat.Primes, (Real.log ((padicNorm q (cauchy_determinant x v (b q)) : ℚ) : ℝ) -
        if (∀ j, z j ≠ 0 → padicNorm q (z j) = 1) ∧ ∃ s, padicNorm q (x (b q s)) ≠ 1 then
          Real.log (q : ℕ) else 0) := by
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun w => ?_
  have complex_sign_to_zmod2 : ∀ t : ℚ, w t = ((padicNorm (e w) t : ℚ) : ℝ) := (he w).2
  simp only [complex_sign_to_zmod2, height_bound_specialization.local_height_weight, (he w).1]
  have h_nilpotent_3 : ((∀ j, z j ≠ 0 → ((padicNorm (e w) (z j) : ℚ) : ℝ) = 1) ∧
      ∃ s, ((padicNorm (e w) (x (b (e w) s)) : ℚ) : ℝ) ≠ 1) ↔
      ((∀ j, z j ≠ 0 → padicNorm (e w) (z j) = 1) ∧ ∃ s, padicNorm (e w) (x (b (e w) s)) ≠ 1) := by
    norm_cast
  rw [if_congr h_nilpotent_3 rfl rfl]

theorem height_bound_property_main : height_bound_property_height_bound_equivalence := by
  intro Z σ ν _ _ _ _ z x v E
  obtain ⟨e, he⟩ := bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection.main_result_finite_places_bijection
  unfold height_bound_condition_implicit_height_bound_framework
  constructor
  · intro h I b hI hb
    have hsum := h (fun _ => I) (fun w => b (e w)) (fun _ => hI) (fun w => hb _)
    rw [infinite_place_log_sum_identity, finite_place_log_sum_rewrite e he] at hsum
    exact hsum
  · intro h a b ha hb
    obtain ⟨c, rfl⟩ : ∃ c : Nat.Primes → σ → σ ⊕ ν, b = fun w => c (e w) :=
      ⟨fun q => b (e.symm q), by simp⟩
    rw [infinite_place_log_sum_identity, finite_place_log_sum_rewrite e he]
    exact h (a Rat.infinitePlace) c (ha _) (fun q => by simpa using hb (e.symm q))

end bounded_height_framework.divisor_bound_lattice_geometry.pair_nonvanishing_indexed_family
