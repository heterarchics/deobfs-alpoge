import Proofs.fiberwise_integral_finiteness

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.noetherian_fiberwise_analysis

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace slice_evaluation_and_factorization

theorem slice_commutes {X : Type} {n : ℕ} (U : structure_with_polynomial_data X (n + 1)) (a : complex_vector_main_multivariable_approximation (n + 1))
    (z : complex_vector_main_multivariable_approximation n) :
    (U.slice a).fiber_of_p z = U.fiber_of_p (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) := by
  ext x
  simp only [structure_with_polynomial_data.fiber_of_p, structure_with_polynomial_data.slice, mem_inter_iff, mem_ofPred_eq, mem_preimage,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx, h0⟩, rfl⟩
    refine ⟨hx, ?_⟩
    simp only [Fin.tail]
    rw [← h0]
    exact (Fin.cons_self_tail (U.p x)).symm
  · rintro ⟨hx, hp⟩
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · rw [hp]; simp
    · rw [hp]; exact Fin.tail_cons _ _

theorem slice_sum_factorization {X : Type} {n : ℕ} (U : structure_with_polynomial_data X (n + 1)) (a : complex_vector_main_multivariable_approximation (n + 1))
    (g : X → ℝ≥0∞) (z : complex_vector_main_multivariable_approximation n) :
    ∑' x : (U.slice a).fiber_of_p z, g x * ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation ((U.slice a).p x)) =
      (∑' x : U.fiber_of_p (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z), g x) *
        ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation z) := by
  have h1 : ∑' x : (U.slice a).fiber_of_p z, g x * ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation ((U.slice a).p x)) =
      ∑' x : (U.slice a).fiber_of_p z, g x * ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation z) := by
    refine tsum_congr fun x => ?_
    have hx : (U.slice a).p x = z := x.2.2
    rw [hx]
  rw [h1, slice_commutes, ENNReal.tsum_mul_right]

end slice_evaluation_and_factorization

theorem slice_evaluation_and_factorization : cond_implication_c := by
  intro hL hC n X _ U g hU hg hm
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, hmeas⟩ := (hL.mass (n + 1) X U hU).1.2.2.2
  have hgm : Measurable (U.Ω.domRestrict g) :=
    (continuousOn_iff_continuous_domRestrict.1 hg).measurable
  have hG : Measurable fun ξ => ∑' x : U.fiber_of_p ξ, g x := (hmeas g hgm).1
  filter_upwards [hC n (fun ξ => ∑' x : U.fiber_of_p ξ, g x) hG hm] with a ha
  show ∫⁻ z, ∑' x : (U.slice a).fiber_of_p z,
    g x * ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation ((U.slice a).p x)) < ⊤
  exact lt_of_eq_of_lt (lintegral_congr fun z => slice_evaluation_and_factorization.slice_sum_factorization U a g z) ha

end bounded_height_framework.height_bound_conjectures_2.noetherian_fiberwise_analysis
