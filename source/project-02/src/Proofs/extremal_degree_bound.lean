import Proofs.bounded_height_approximation
import Proofs.measurable_partial_sums

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open scheme_height_bounds scheme_height_bounds.main_approximation_theorem
open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures
open scoped Classical

private theorem extremal_degree_bound {V m e vanishing_ideal_cone_geometry drop_prefix_x ty Y c h_param_26 η A B t : ℝ} (he : 0 < e) (hm : 2 ≤ m)
    (hη : 0 ≤ η) (hA : h_param_26 ≤ A) (h1 : e * (V - vanishing_ideal_cone_geometry) ≤ drop_prefix_x) (h2 : drop_prefix_x ≤ m * (m - 1) / 2 * ty + e * (B + t))
    (h3 : ty ≤ e * (Y + c + h_param_26 * η)) : 
    V ≤ m * (m - 1) / 2 * (Y + A * η) + (vanishing_ideal_cone_geometry + m * (m - 1) / 2 * c) + B + t := by
  have exponential_size_bound : m * (m - 1) / 2 * ty ≤ m * (m - 1) / 2 * (e * (Y + c + h_param_26 * η)) :=
    mul_le_mul_of_nonneg_left h3 (by nlinarith)
  have product_le_exponential : m * (m - 1) / 2 * (Y + c + h_param_26 * η) ≤ m * (m - 1) / 2 * (Y + c + A * η) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith)
  have card_le_two_pow_threshold := mul_le_mul_of_nonneg_left product_le_exponential he.le
  refine le_of_mul_le_mul_left ?_ he
  nlinarith

theorem implication_chain_g_holds_transcendence_main_implications_2 : implication_chain_g_transcendence_main_implications_3 := by
  intro pl deg_lex_monomial_order ch st psum ⟨c₁, t₁, hc₁⟩ ⟨c₂, t₂, hc₂⟩ ⟨c₃, t₃, hc₃⟩
  have t1 : admissible_growth fun n : ℕ => Real.log n.factorial := .log_of_nat_bounded (by fun_prop)
  refine ⟨fun p => c₃ p.2 * (p.2.1 * p.2.1 + 1) + ∑ s ∈ Finset.range (p.2.2.1 + 1), c₁ (p.2.1, s) +
      (2 * p.1 - 2) * p.2.2.1,
    fun p => c₂ (p.2.2.1, p.2.2.2.2, (2 * p.2.2.2.2 - 1) * (p.1 - 1)) + p.2.2.2.2 * (p.2.2.2.2 - 1) / 2 *
      ((2 * p.1 - 2) * Real.log p.2.2.1.factorial + (2 * p.1 - 2) * (p.2.2.1 * p.2.2.1)),
    .real_add (.real_add (by fun_prop) (finite_sum_measurable.real_sum_measurable (f := fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ => c₁ (q.1.2.1, q.2))
      (by fun_prop) (by fun_prop))) (by fun_prop),
    .real_add (by fun_prop) (.real_mul (by fun_prop) (.real_add (.real_mul (by fun_prop) (t1.comp (by fun_prop)))
      (by fun_prop))), fun g d N₀ J hg => ?_⟩
  obtain ⟨approx_ring_hom_properties, eA, lt_max_right, h_mul_le_mul_15⟩ := hc₃ d N₀ J
  choose cover_data_lift_frame_transfer inverse_twelve_k_sq h_module_ext h_approx_bound_16 using fun s => hc₁ d s
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), cover_data_lift_frame_transfer s := Finset.sum_nonneg fun s _ => h_module_ext s
  refine ⟨approx_ring_hom_properties * (d * d + 1) + ∑ s ∈ Finset.range (N₀ + 1), cover_data_lift_frame_transfer s + (2 * g - 2) * N₀, by simp only [eA, inverse_twelve_k_sq],
    by positivity, fun m hm => ?_⟩
  obtain ⟨vanishing_ideal_cone_geometry, eL, hleft⟩ := hc₂ N₀ m (dim g m) (by omega)
  refine ⟨vanishing_ideal_cone_geometry + m * (m - 1) / 2 * ((2 * g - 2) * Real.log N₀.factorial + (2 * g - 2) * (N₀ * N₀)), by rw [eL], ?_⟩
  clear eA inverse_twelve_k_sq eL hc₁ hc₂ hc₃
  intro F K _ _ _ _ _ _ n C E _ _ _ Y n₀ n₁ s r b u e R f γ γ' A₀ η ε B hFE hd hgen h₀ h₁ hodd hrs hη aeval_homogeneous_scaling_span_integrality_transcendence hmo alg_hom_result
    hR homogeneous_submodule_as_span hno
  obtain ⟨no_w_ne_one, lin_form_lower_bnd⟩ := st F K n C g n₀ n₁ N₀ s Y b e A₀ aeval_homogeneous_scaling_span_integrality_transcendence
  obtain ⟨P⟩ := pl.prime_count_in_range F
  obtain ⟨c, q, ⟨hq, hq', hc⟩, h_final_bound_5⟩ := h_mul_le_mul_15 F K n C hd P Y s r g n₀ n₁ b u η _ e R no_w_ne_one hmo hgen hg h₀ h₁ hodd
    aeval_homogeneous_scaling_span_integrality_transcendence.rat.2 lin_form_lower_bnd hR
  obtain ⟨Z, morphism_evaluation_at_points⟩ := alg_hom_result _ ((((ch K Y).2.2 Y).2.2 m).2.2 _ f homogeneous_submodule_as_span)
  obtain ⟨E', _, _, _, h_idempotent, h_pow_le_e⟩ := (pl.plain E).2.1 Z
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨D⟩ := pl.below F E' T (hFE.trans h_idempotent)
  choose ι hι using fun a : F => (hFE.trans h_idempotent) (up a) ⟨a, rfl⟩
  obtain ⟨y, hy, hyi, hyf, specialization_transfer_preservation_polynomial_evaluation_and_n⟩ := psum F E' P T D R N₀.factorial (2 * g - 2) ((2 * g - 2) * (N₀ * (N₀ + η)))
    N₀.factorial_ne_zero hχ
  obtain ⟨l, hl, hlv, hlt⟩ := hleft F K n C E E' T Y Y s b f γ γ' hT h_idempotent no_w_ne_one
    (fun j => homogeneous_submodule_as_span ▸ Submodule.subset_span ⟨j, rfl⟩) hno
  have corollary_Q : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hW := aeval_homogeneous_scaling_span_integrality_transcendence.height
  have hL := (pl.plain F).2.2.2.1
  have hsN : s ≤ N₀ := by have := aeval_homogeneous_scaling_span_integrality_transcendence.card; omega
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hE : (0 : ℝ) < finrank ℚ E' := by exact_mod_cast finrank_pos
  have hd' : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  generalize A₀ * (C.H + 1) = W at *
  have h_w_nonneg : 0 ≤ W := corollary_Q.trans hW
  have x0 : 0 ≤ W + safe_pair_index F + 1 := by positivity
  have x1 : 0 ≤ approx_ring_hom_properties * (d * d + 1) * (W + safe_pair_index F + 1) := by positivity
  have C0prime_lower_bound := mul_nonneg hS x0
  have n0_cubed_le_n : 0 ≤ (2 * g - 2) * N₀ * (W + safe_pair_index F + 1) := by positivity
  have hh : approx_ring_hom_properties * (finrank ℚ F * (finrank ℚ F * W) + ht b + safe_pair_index F + 1) ≤ η + (approx_ring_hom_properties * (d * d + 1) +
      ∑ s ∈ Finset.range (N₀ + 1), cover_data_lift_frame_transfer s + (2 * g - 2) * N₀) * (W + safe_pair_index F + 1) := by
    have parameter_y_at_least_one : (finrank ℚ F : ℝ) * (finrank ℚ F * W) ≤ d * (d * W) := by gcongr
    have y2 : 0 ≤ (d : ℝ) * d * (safe_pair_index F + 1) := by positivity
    have h_zero_set_cover : approx_ring_hom_properties * (finrank ℚ F * (finrank ℚ F * W) + ht b + safe_pair_index F + 1) ≤ approx_ring_hom_properties * ((d * d + 1) * (W + safe_pair_index F + 1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) lt_max_right
    nlinarith
  have key := morphism_evaluation_at_points E' T (fun ν w => (c ν w).map ι) (fun _ => ι q) _ y l h_pow_le_e
    (fun ν => ⟨fun h => hq (by have := hι q; rw [h] at this; simpa [up] using this.symm), fun w hw =>
      ⟨fun h => (hc ν w hw).1 ?_, fun i => by simpa only [Matrix.map_apply, hι] using ((hc ν w hw).2 i).trans hh⟩⟩)
    (by simpa only [hι] using hq'.trans hh) (fun a => (h_approx_bound_16 s F hd b r u η hη no_w_ne_one.points hmo a).trans ?_) hy hl hlv
    (fun v => ?_) (fun v => ?_)
  · refine extremal_degree_bound hE (by exact_mod_cast hm) (h_param_26 := (2 * g - 2) * N₀) hη ?_ hlt key (specialization_transfer_preservation_polynomial_evaluation_and_n.trans (le_of_eq (by ring)))
    have : 0 ≤ approx_ring_hom_properties * (d * d + 1) := by positivity
    linarith
  · have e1 : (algebraMap E' dual_algebraic_closure_Q).mapMatrix ((c ν w).map ι) = (algebraMap F dual_algebraic_closure_Q).mapMatrix (c ν w) := by
      ext i j; exact hι _
    have e2 := (algebraMap E' dual_algebraic_closure_Q).map_det ((c ν w).map ι)
    rw [h, e1, ← RingHom.map_det, map_zero] at e2
    exact (map_eq_zero _).1 e2.symm
  · have parameter_y_at_least_one : cover_data_lift_frame_transfer s ≤ ∑ s ∈ Finset.range (N₀ + 1), cover_data_lift_frame_transfer s :=
      Finset.single_le_sum (fun s _ => h_module_ext s) (Finset.mem_range.2 (by omega))
    have y2 : cover_data_lift_frame_transfer s * (ht b + safe_pair_index F + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), cover_data_lift_frame_transfer s) * (W + safe_pair_index F + 1) :=
      mul_le_mul parameter_y_at_least_one (by linarith) (by positivity) hS
    nlinarith
  · obtain ⟨σ, hσ⟩ := hT.inf v
    have e1 : ⇑(T.inf v) = fun a => ‖σ a‖ := funext hσ
    have e2 := (deg_lex_monomial_order.pole (T.inf v) s r b u).1 η hη (e1 ▸ hmo.inf σ)
    have eval_one_neg_three_sum_twelve : (r : ℝ) ≤ N₀ := by exact_mod_cast hrs.trans hsN
    rw [hyi]
    exact mul_le_mul_of_nonneg_left (e2.trans (by gcongr)) hχ
  · have := h_final_bound_5 (T.fin v) (D.fin v) (D.t v) (hT.fin v) (one_pos.trans_le (D.pos v)) (D.finite_homogeneous_polynomial_vanishing v)
    rw [hyf]
    simpa only [map_4, Matrix.map_apply, hι] using this

end bounded_height_framework.algebraic_independence_bounding
