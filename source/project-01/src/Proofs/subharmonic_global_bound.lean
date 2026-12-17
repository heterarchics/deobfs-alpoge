import Proofs.spectral_sl2_triple

open Filter Topology Metric
open scoped InnerProductSpace ComplexConjugate
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem subharmonic_global_bound_chain : subharmonic_global_bound → continuous_inner_product_condition → gramian_log_derivative_bound_analytic → gramian_log_derivative_ball_bound := by
  intro recursive_sequence_def hg fs B _ _ _ n r O θ 𝓗 H Φ t₀ t R rel_iff_char_equiv mp ht
  have _c := FiniteDimensional.complete ℂ B
  rcases Nat.eq_zero_or_pos r with z | poly_f
  · rw [show (r : ℝ) = 0 from Nat.cast_eq_zero.2 z, div_zero, mul_zero]
    positivity
  have and_of_pred : ∀ s ∈ ball t₀ R, AnalyticAt ℂ Φ s := fun s u => rel_iff_char_equiv.analyticAt (isOpen_ball.mem_nhds u)
  have q : ∀ v : EuclideanSpace ℂ (Fin r × Fin r), (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => inner_self_eq_norm_sq (𝕜 := ℂ) v
  have q' : ∀ v : EuclideanSpace ℂ (Fin r × Fin r), gram_determinant_derivation_frame_existence (fun _ : Fin 1 => v) = ‖v‖ ^ 2 := fun v => by
    rw [gram_determinant_derivation_frame_existence, Matrix.det_unique]
    exact q v
  let b := Module.finBasis ℂ B
  have e : ∀ x ξ, ‖to_int_finsupp (θ x ξ)‖ ^ 2 = (∑ i, ∑ j, conj (b.coord i ξ) * (b.coord j ξ * ⟪to_int_finsupp (θ x (b i)), to_int_finsupp (θ x (b j))⟫_ℂ)).re := fun x ξ => by
    rw [← q]
    congr 1
    conv_lhs => rw [← b.sum_repr ξ]
    rw [map_sum, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, map_smul, map_smul, inner_smul_left, inner_smul_right]
    rfl
  have k : ∀ a : ℝ, 4 / ((n : ℝ) + 1) ^ 2 * (a / r) = 4 / ((n : ℝ) + 1) ^ 2 / r * a := fun a => by ring
  rw [k]
  refine recursive_sequence_def (fun s => ‖to_int_finsupp (θ (Φ s) (deriv Φ s))‖ ^ 2) t₀ R _ (by positivity) (fun s u => ContinuousAt.continuousWithinAt ?_) (fun s u p => ?_) t ht
  · have c : ∀ i, ContinuousAt (fun s => b.coord i (deriv Φ s)) s := fun i => (b.coord i).continuous_of_finiteDimensional.continuousAt.comp (and_of_pred s u).deriv.continuousAt
    simp only [e]
    exact Complex.continuous_re.continuousAt.comp (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (Complex.continuous_conj.continuousAt.comp (c i)).mul
      ((c j).mul ((((hg B n r O θ 𝓗 H).2 _ (mp u)).1 (b i) (b j)).comp (and_of_pred s u).continuousAt)))
  · have := (fs B n r O θ 𝓗 H 1 Φ (fun _ => deriv Φ) s (and_of_pred s u) (mp u) (fun _ => (and_of_pred s u).deriv) (p.trans_eq (q' _).symm)).2 (Submodule.subset_span ⟨0, rfl⟩)
    simp only [q', k] at this
    exact this

end ideal_saturation_main_theorems.spectral_sl2_analytic
