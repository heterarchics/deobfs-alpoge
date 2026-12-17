import Proofs.good_valuation_transfer
import Proofs.derivation_norm_scaling

set_option autoImplicit false
open MvPolynomial derivation_frame_existence
namespace ideal_saturation_main_theorems.B

theorem main_rank_bound.commute_with_ring_hom {N : ℕ} {A B J : Type} [CommRing A] [CommRing B] (f : A →+* B) (G : J → exponential_map_posdef N A) (φ) :
    eval_coeff_hom_ambient_hypotheses_valuation_transfer (span_2 f G) φ = f (eval_coeff_hom_ambient_hypotheses_valuation_transfer G φ) :=
  RingHom.congr_fun (f := eval_coeff_hom_ambient_hypotheses_valuation_transfer (span_2 f G)) (g := f.comp (eval_coeff_hom_ambient_hypotheses_valuation_transfer G)) (ringHom_ext (fun r => by simp) fun u => by
    simp [eval_coeff_hom_ambient_hypotheses_valuation_transfer, span_2, coeff_map]) φ

theorem ambient_bundle_implies_inductive_bound : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → inductive_step_bound_ambient_hypotheses_valuation_transfer := by
  intro o N n d u u' J _ e
  have pointwise_eq_of_set_family := o.field_gen_discriminant
  have sl := o.covering_basic_props
  have co := o.choose_subfamily
  obtain ⟨B₂, e₂, index_three, ha⟩ := e.arch
  refine ⟨u + e₂ * u', ?_⟩
  intro k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ N' d' r q e' l S J' _ θ ϑ ν G G' P st
  obtain ⟨B₁, hl⟩ := st.iter.link
  obtain ⟨B₀, c₀, symmetry_condition, hs⟩ := pointwise_eq_of_set_family k E p m A τ δ₀ δ y hb hr hδ
  refine ⟨B₁ * B₂ ^ u', fun φ t j v R ρ good_pair_condition_algebraic_independence_heights_3 product_triple_homomorphism hc => ?_⟩
  have cross_ratio_field : 1 ≤ 1 + ∑ i, ‖φ (y i)‖ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨Φ, sh, e0, -⟩ := hs φ _ cross_ratio_field fun i => (Finset.single_le_sum (f := fun i => ‖φ (y i)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have mem : (fun i => φ (τ i)) ∈ Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ :=
    Metric.mem_ball_self (by positivity)
  generalize Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ = U at sh mem
  clear cross_ratio_field
  generalize (fun i => φ (τ i)) = w at e0 mem
  subst e0
  have shift_deriv := (sl k E p m A τ δ₀ δ y hb hr hδ U Φ sh).1 w mem
  obtain ⟨c1, c2⟩ := co p k A J J' U Φ sh.1 sh.2.1
  obtain ⟨-, f1, f2⟩ := c1 N n d 0 0 _ st.base
  have pair_three_eq_not := ((co p k A J' J' U Φ sh.1 sh.2.1).1 N' (r * n) d' 0 0 G' st.top).2.2
  have block_index_injection : ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), iterate_system ϑ (fun w => span_2 (Φ w : A →+* ℂ) G') (fun w => P.span_2 (Φ w : A →+* ℂ)) w v =
      iterate_bounded_function_transfer ϑ δ G' P (Φ w) v := fun j v => congrArg _ (_root_.funext fun i => pair_three_eq_not p δ (v i) w (v i) fun x => shift_deriv x _)
  have cf : ∀ (v : Fin p → ℂ) j α, (one_point_from_gamma δ G (Φ w) v j).coeff α = ∑ i, v i * Φ w (δ i ((G j).coeff α)) :=
    fun v j α => by simp [one_point_from_gamma, span_2, coeff_sum, coeff_map, fun i G => ((o.subst N A G).2.2.2.2.2.2.2.2.2 k (δ i)).1]
  have p0 : 0 < B₂ * R ^ e₂ := by positivity
  have h_norm_inv : ‖((ρ⁻¹ : ℝ) : ℂ)‖ = ρ⁻¹ := Complex.norm_of_nonneg (inv_pos.2 product_triple_homomorphism).le
  have h := hl p U _ _ _ (c2 _ _ G' P st.base st.top st.patch) _ (fun _ => 1) f1 (fun i j => analyticOnNhd_const)
    (fun y _ => ⟨by simp, fun x => by rw [Matrix.one_mulVec]⟩) w mem j (fun i => ((ρ⁻¹ : ℝ) : ℂ) • v i) R
    (‖Φ w (eval_coeff_hom_ambient_hypotheses_valuation_transfer G (e.φ t))‖ / (B₂ * R ^ e₂)) good_pair_condition_algebraic_independence_heights_3 (by positivity) (fun b α => ⟨by
      rw [span_2, coeff_map]
      exact (hc _ _).1, fun i => by
      refine (congrArg (fun G : J → hermitian_complex_structure N => ‖(G b).coeff α‖) (f2 p δ _ w _ fun x => shift_deriv x _)).trans_le ?_
      simp only [cf, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, norm_mul, h_norm_inv]
      exact (inv_mul_le_one₀ product_triple_homomorphism).2 ((hc _ _).2 i)⟩) fun x hx x1 => by
      obtain ⟨ι, κ, h⟩ := ha t (span_2 (Φ w : A →+* ℂ) G) R (fun j => (st.base.1 j).map _) good_pair_condition_algebraic_independence_heights_3
        (fun j α => by rw [span_2, coeff_map]; exact (hc j α).1) x hx x1
      rw [main_rank_bound.commute_with_ring_hom] at h
      exact ⟨ι, κ, (div_le_iff₀' p0).2 h⟩
  rw [block_index_injection, block_index_injection, scale_step.loc_scale, h_norm_inv] at h
  refine (integral_valuation_bounds.growth_estimate p0 product_triple_homomorphism h).trans (le_of_eq ?_)
  congr 2
  ring

end ideal_saturation_main_theorems.B
