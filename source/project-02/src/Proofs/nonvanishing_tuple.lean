import Proofs.analytic_factorization
import Proofs.fiber_vandermonde_discriminant

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

theorem ax_cost_function_theorem : prop_alias_c := by
  intro cl product_gaussian_measure fl dl scaled_reduction fa g k d C a u β φ f hk hg ⟨r, hr, hd, frame_derivative_formula⟩ hφ hf
  have h₀ : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have hp := (frame_derivative_formula 0 h₀).2.2 φ f hφ hf
  have hA := product_gaussian_measure.1 g _ (frame_derivative_formula 0 h₀).2.1
  obtain ⟨⟨h, hh⟩, -, -, last_component_3⟩ := fl _ g k φ f hA hk hp.1 hp.2.1
  obtain ⟨χ, E, P, H, han, h_mem_ideal, hH⟩ :=
    local_variable_finite_range cl scaled_reduction fa d h₀ hd (fun s hs => ⟨(frame_derivative_formula s hs).1, (frame_derivative_formula s hs).2.1⟩) hk hg a h
  have submodule_eq_2 := (hH 0 h₀).2 φ f h (u 0) hφ hf (fun i => (h_mem_ideal i).symm) hp
  refine ⟨fun z i => (∑ j, P i j (z.1, z.2.1) * z.2.2 ^ (j : ℕ)) / E (z.1, z.2.1), h,
    ⟨χ, (han (0, β) h₀).1.continuousAt, ?_, ?_⟩, fun w hw i => ?_⟩
  · obtain ⟨c, hc, h_entropy_bound_5⟩ := (dl _ g k φ f hA hk hp.1 hp.2.1).2.2.1 _ h hp.2.2.2 hh
    refine eval_times_char_sq_eq_const_implies_char_nonzero (χ := fun T => χ (0, T)) (coeff_vec_monic (u 0).2).ne_zero hc
      ((han (0, β) h₀).1.continuousAt.comp (Continuous.prodMk_right (0 : ℂ)).continuousAt) ?_
    filter_upwards [(last_component_3 d (u 0) hp.2.2.1).1] with T hT
    obtain ⟨-, total_coeff_degree, hb⟩ := (last_component_3 d (u 0) hp.2.2.1).2 T
    rw [← h_entropy_bound_5 T (fiber_cardinality_equals_degree_discriminant_fiber_algebra_2 hT total_coeff_degree (hb hT)), (submodule_eq_2 T hT).1]
  · filter_upwards [isOpen_ball.mem_nhds h₀] with s hs
    obtain ⟨-, hC, intertwining_structured_decomposition_partition_3⟩ := frame_derivative_formula s hs
    let φ' : (C s).ring := ⟨_, (((cl g ℂ _ hC).2.2.2.1 k hg _).2 ⟨a, rfl⟩).1⟩
    let f' : (C s).ring := ⟨(C s).f (k + 1), Algebra.subset_adjoin ⟨k + 1, rfl⟩⟩
    let h' : Fin k → (C s).ring := fun i => ⟨H s i, (hH s hs).1 i⟩
    have hp' := intertwining_structured_decomposition_partition_3 φ' f' rfl rfl
    have key := (hH s hs).2 φ' f' h' (u s) rfl rfl (fun _ => rfl) hp'
    obtain ⟨⟨b', hb'⟩, -, -, h_fl_result⟩ := fl _ g k φ' f' (product_gaussian_measure.1 g _ hC) hk hp'.1 hp'.2.1
    have hbij := (h_fl_result d (u s) hp'.2.2.1).2
    have hx : ∀ T, ((u s).F T).Separable → ∀ x ∈ adjoin_element_of_sequence φ' T, ∀ i,
        (∑ j, P i j (s, T) * x f' ^ (j : ℕ)) / E (s, T) = x (h' i) := fun T hT x hx i => by
      rw [← (key T hT).2.2 x hx i, mul_div_cancel_left₀ _ (key T hT).2.1]
    refine ⟨fun z hz => analytic_rational_function z.2 (han (s, z.1) hs).2.1 (han (s, z.1) hs).2.2 (key z.1 hz.2.1).2.1, ?_,
      fun T hT => ?_⟩
    · choose M hM using fun i => hb'.inverse_bounded (h' i) β 1
      refine ⟨∑ i, |M i|, fun z hz => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
      obtain ⟨x, h_prod_ne_zero, hxz⟩ := ((hbij z.1).2.2 hz.2.1).surjOn
        (mem_rootSet.2 ⟨(hbij z.1).1.ne_zero, by simpa using hz.2.2⟩)
      have hxi := hx z.1 hz.2.1 x h_prod_ne_zero i
      simp only at hxz ⊢
      rw [← hxz, hxi]
      exact ((hM i x (h_prod_ne_zero.symm ▸ hz.1)).trans (le_abs_self _)).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (M j)) (Finset.mem_univ i))
    · rw [← (key T hT).1]
      exact vandermonde_determinant_identity_discriminant_fiber_algebra hT ((hbij T).2.2 hT) h'
        (fun Y i => (∑ j, P i j (s, T) * Y ^ (j : ℕ)) / E (s, T)) (hx T hT)
  · simp only
    rw [← (submodule_eq_2 _ hw).2.2 w rfl i, mul_div_cancel_left₀ _ (submodule_eq_2 _ hw).2.1]

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
