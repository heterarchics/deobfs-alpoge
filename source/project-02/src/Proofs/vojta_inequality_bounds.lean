import Proofs.approximation_existence
import Proofs.main_approximation_theorem

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures
open scoped Classical

def partial_sum_bound_prop : Prop := universally_over_number_fields fun F _ _ _ => universally_over_number_fields fun E _ _ _ => ∀ (P : minkowski_data F) (T : Ext E) (D : equiv_structure F T)
  (R : FinitePlace F →₀ ℝ) (n : ℕ) (χ a : ℝ), n ≠ 0 → 0 ≤ χ → ∃ y : AbsoluteValue dual_algebraic_closure_Q ℝ → ℝ,
    (Function.support fun v => y (T.fin v)).Finite ∧ (∀ v, y (T.inf v) = a) ∧
    (∀ v, y (T.fin v) = D.t v * (R (D.fin v) * index_shift_fn (D.fin v) + χ * (P.restricted_degree (D.fin v) - Real.log (D.fin v n)))) ∧
    T.sum_phi y ≤ finrank ℚ E * ((R.sum (fun l k => k * index_shift_fn l) + χ * safe_pair_index F) / finrank ℚ F + χ * Real.log n + a)

def main_inequality_prop : Prop := ∀ g d N₀ J : ℕ, 2 ≤ g → ∃ A : ℝ, 0 ≤ A ∧ ∀ m ≥ 2, ∃ A' : ℝ, induction_on_degree fun F K _ _ _ _ _ _ C =>
  universally_over_number_fields fun E _ _ _ => ∀ (Y : Frame dual_algebraic_closure_Q K) (n₀ n₁ s r : ℕ) (b : Fin s → dual_algebraic_closure_Q) (u : Fin r → Fin s → dual_algebraic_closure_Q)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F →₀ ℝ) (f : Fin (dim g m) → K)
  (γ : InfinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E)
  (γ' : FinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E) (A₀ η ε B : ℝ), is_rational_over F ≤ is_rational_over E → finrank ℚ F ≤ d →
  genus_2 dual_algebraic_closure_Q K = g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → r ≤ s → 0 ≤ η → MainHypothesis C g n₀ n₁ N₀ Y b e A₀ →
  galois_compatible_bounded_structure F b u η → main_height_bound_property_scheme_height_bounds g n₀ n₁ N₀ J m Y b e u ε B → (∀ l, integral_approximation_valuation_approximation_2 C Y g l J (R l)) →
  Submodule.span dual_algebraic_closure_Q (.range f) = Y.R m 0 → good_reduction_structure_main_approximation_theorem C Y m f γ γ' → atom_2 γ γ' / finrank ℚ E ≤
    m * (m - 1) / 2 * ((R.sum (fun l k => k * index_shift_fn l) + (2 * g - 2) * safe_pair_index F) / finrank ℚ F + A * η) + A' + B +
      ε * (η + A * (A₀ * (C.H + 1) + safe_pair_index F + 1))

theorem partial_sum_bound_holds (pl : main_hypotheses_bundle_main_approximation_theorem) (substitution_hom : divisor_height_bound_main_approximation_theorem) : partial_sum_bound_prop := by
  intro F _ _ _ E _ _ _ P T D R n χ a hn hχ
  obtain ⟨y, parameter_y_at_least_one, y2, h_zero_set_cover, def_delta_weighted_term⟩ := substitution_hom F E P T D 0 n χ a hn hχ
  obtain ⟨z, derivation_pair_in_closure, total_scale⟩ := (pl.plain E).1 T 0 fun v => D.t v * (R (D.fin v) * index_shift_fn (D.fin v))
  have s0 : (Function.support fun l => R l * index_shift_fn l) ⊆ R.support := fun l hl =>
    Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hl)
  have pair_zero_eq_encode_decode_state := R.support.finite_toSet.subset s0
  have f1 : (Function.support fun v => z (T.fin v)).Finite :=
    (pair_zero_eq_encode_decode_state.preimage' fun w _ => D.fibre w).subset fun v frame_derivative_formula => right_ne_zero_of_mul ((total_scale v).symm.trans_ne frame_derivative_formula)
  have s1 := D.place_sum_scaling_by_degree _ pair_zero_eq_encode_decode_state
  have d0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  rw [finsum_eq_sum_of_support_subset _ s0, mul_comm, ← eq_div_iff d0.ne'] at s1
  refine ⟨y + z, (parameter_y_at_least_one.union f1).subset (Function.support_add _ _), fun v => by simp [y2, derivation_pair_in_closure],
    fun v => by simp [h_zero_set_cover, total_scale, mul_add, add_comm], ?_⟩
  simp only [Ext.sum_phi, Pi.add_apply, derivation_pair_in_closure, Pi.zero_apply, add_zero, Finsupp.sum_zero_index, zero_add] at def_delta_weighted_term ⊢
  rw [finsum_add_distrib parameter_y_at_least_one f1, ← add_assoc]
  simp only [total_scale, s1]
  refine (add_le_add_left def_delta_weighted_term _).trans_eq ?_
  rw [Finsupp.sum]
  ring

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

theorem main_inequality_holds (pl : main_hypotheses_bundle_main_approximation_theorem) (deg_lex_monomial_order : main_theorem_hypotheses_bundle_main_approximation_theorem_2) (ch : bundled_prop_structure_with_evaluation_and_reduction) (st : main_inductive_statement_main_approximation_theorem) (left : auxiliary_height_bound_main_approximation_theorem) (case_split_fn : strengthened_existence_statement)
    (psum : partial_sum_bound_prop) : main_inequality_prop := by
  intro g d N₀ J hg
  obtain ⟨approx_ring_hom_properties, lt_max_right, h_mul_le_mul_15⟩ := case_split_fn d N₀ J
  choose cover_data_lift_frame_transfer h_module_ext h_approx_bound_16 using fun s => deg_lex_monomial_order.height d s
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), cover_data_lift_frame_transfer s := Finset.sum_nonneg fun s _ => h_module_ext s
  refine ⟨approx_ring_hom_properties * (d * d + 1) + ∑ s ∈ Finset.range (N₀ + 1), cover_data_lift_frame_transfer s + (2 * g - 2) * N₀, by positivity, fun m hm => ?_⟩
  obtain ⟨vanishing_ideal_cone_geometry, hleft⟩ := left N₀ m (dim g m) (by omega)
  refine ⟨vanishing_ideal_cone_geometry + m * (m - 1) / 2 * ((2 * g - 2) * Real.log N₀.factorial + (2 * g - 2) * (N₀ * N₀)), ?_⟩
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


private theorem volume_estimate_bound_transcendence_main_implications {V M C_valuation_submodule_constructions_2 χ L f d local_chart_independence_structure η A' W V₀ approx_ring_hom_properties consistency_condition_masking_complexity_framework ε ε₁ ε₂ a H hb : ℝ} (hM : 1 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
    (hL : 0 ≤ L) (h_chart_def : 0 ≤ local_chart_independence_structure) (hH : 0 ≤ H) (hε : 0 < ε) (h1 : 0 < ε₁) (h2 : 0 < ε₂)
    (hη : η = ε₁ * (hb + 1)) (hW : hb ≤ W) (applied_3 : W ≤ a * (H + 1)) (lt_max_right : approx_ring_hom_properties ≤ consistency_condition_masking_complexity_framework)
    (e1 : local_chart_independence_structure * ε₁ * a ≤ ε / 3) (e2 : ε₂ ≤ ε / 3) (eval_one_neg_three_sum_twelve : ε₂ * (ε₁ + local_chart_independence_structure) * a ≤ ε / 3) (eval_one_plus_three_sum_twelve : ε₂ * local_chart_independence_structure * d ≤ ε)
    (h : V ≤ M * ((C_valuation_submodule_constructions_2 + χ * L) / f + local_chart_independence_structure * η) + A' + (V₀ + ε₂ * (H + 1) + approx_ring_hom_properties) + ε₂ * (η + local_chart_independence_structure * (W + L + 1))) :
    V ≤ V₀ + M * ((C_valuation_submodule_constructions_2 + (χ + ε) * L) / f + ε * H) +
      (M * (local_chart_independence_structure * ε₁ * (a + 1)) + A' + ε₂ + consistency_condition_masking_complexity_framework + ε₂ * (ε₁ + local_chart_independence_structure) * (a + 1)) := by
  have omega1_relation : 0 ≤ M := by linarith
  have exponential_size_bound : η ≤ ε₁ * (a * (H + 1) + 1) := by
    rw [hη]; exact mul_le_mul_of_nonneg_left (by linarith) h1.le
  have product_le_exponential : local_chart_independence_structure * η ≤ ε / 3 * H + local_chart_independence_structure * ε₁ * (a + 1) := by
    have := mul_le_mul_of_nonneg_left exponential_size_bound h_chart_def
    have := mul_le_mul_of_nonneg_right e1 hH
    nlinarith
  have card_le_two_pow_threshold : M * (local_chart_independence_structure * η) ≤ M * (ε / 3 * H + local_chart_independence_structure * ε₁ * (a + 1)) := mul_le_mul_of_nonneg_left product_le_exponential omega1_relation
  have complex_expression_le_bound : ε₂ * (H + 1) ≤ M * (ε / 3) * H + ε₂ := by
    have := mul_le_mul_of_nonneg_right e2 hH
    have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
    linarith
  have bound_le_two_pow_threshold : ε₂ * (η + local_chart_independence_structure * (W + 1)) ≤ M * (ε / 3) * H + ε₂ * (ε₁ + local_chart_independence_structure) * (a + 1) := by
    have c1 : local_chart_independence_structure * (W + 1) ≤ local_chart_independence_structure * (a * (H + 1) + 1) := mul_le_mul_of_nonneg_left (by linarith) h_chart_def
    have c2 : ε₂ * (η + local_chart_independence_structure * (W + 1)) ≤ ε₂ * ((ε₁ + local_chart_independence_structure) * (a * (H + 1) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h2.le
    have matrix_divisibility_implies_subspace_preservation := mul_le_mul_of_nonneg_right eval_one_neg_three_sum_twelve hH
    have four_element_fin_vector : ε / 3 * H ≤ M * (ε / 3) * H := by
      have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
      linarith
    nlinarith
  have poly_struct_invariance : ε₂ * local_chart_independence_structure * L ≤ M * (ε * L / f) := by
    have c1 : ε₂ * local_chart_independence_structure ≤ ε / f := by
      rw [le_div_iff₀ hf]
      exact (mul_le_mul_of_nonneg_left hfd (by positivity)).trans eval_one_plus_three_sum_twelve
    have c2 : ε₂ * local_chart_independence_structure * L ≤ ε * L / f := by
      have := mul_le_mul_of_nonneg_right c1 hL
      rwa [div_mul_eq_mul_div] at this
    have : 0 ≤ (M - 1) * (ε * L / f) := mul_nonneg (by linarith) (by positivity)
    linarith
  have p_adic_quotient_comp : (C_valuation_submodule_constructions_2 + (χ + ε) * L) / f = (C_valuation_submodule_constructions_2 + χ * L) / f + ε * L / f := by ring
  rw [p_adic_quotient_comp]
  nlinarith

private theorem small {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : ∃ e > 0, e * x ≤ y :=
  ⟨y / (x + 1), by positivity, by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith⟩

theorem main_theorem_result (pl : main_hypotheses_bundle_main_approximation_theorem) (deg_lex_monomial_order : finite_set_statement) (ch : bundled_prop_structure_with_evaluation_and_reduction) (core : main_inequality_prop) (ar : main_existence_statement_scheme_height_bounds) :
    main_theorem_statement_scheme_height_bounds := by
  intro g n hg
  obtain ⟨n₀, n₁, N₀, A₀, h₀, h₁, hodd, A, ball_image_subset⟩ := ar g n hg
  refine ⟨N₀, A₀, fun J d m ε hm hε => ?_⟩
  obtain ⟨local_chart_independence_structure, h_chart_def, construction_bound⟩ := core g d N₀ J hg
  obtain ⟨ε₁, p1, e1⟩ := small (x := local_chart_independence_structure * |A₀|) (y := ε / 3) (by positivity) (by positivity)
  obtain ⟨ε₂, p2, e2⟩ := small (x := (ε₁ + local_chart_independence_structure) * |A₀| + local_chart_independence_structure * d + 1) (y := ε / 3) (by positivity) (by positivity)
  choose P hP using fun s => deg_lex_monomial_order d s ε₁ p1
  obtain ⟨A', hc⟩ := construction_bound m hm
  refine ⟨m * (m - 1) / 2 * (local_chart_independence_structure * ε₁ * (|A₀| + 1)) + A' + ε₂ +
    (∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A J m s p.1 p.2 ε₂|) + ε₂ * (ε₁ + local_chart_independence_structure) * (|A₀| + 1), ?_⟩
  intro F K _ _ _ _ _ _ C hd hgen
  obtain ⟨Y, s, b, e, V, aeval_homogeneous_scaling_span_integrality_transcendence, hV, alg_hom_result⟩ := ball_image_subset F K C hgen
  refine ⟨Y, s, b, V, ⟨aeval_homogeneous_scaling_span_integrality_transcendence.branch, ⟨aeval_homogeneous_scaling_span_integrality_transcendence.branch.inj, aeval_homogeneous_scaling_span_integrality_transcendence.ne, aeval_homogeneous_scaling_span_integrality_transcendence.upper_range_set_is_closed⟩, aeval_homogeneous_scaling_span_integrality_transcendence.rat.1, aeval_homogeneous_scaling_span_integrality_transcendence.card⟩, aeval_homogeneous_scaling_span_integrality_transcendence.height, hV, ?_⟩
  intro E _ _ _ R N f γ γ' hFE hR hli homogeneous_submodule_as_span hno
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [homogeneous_submodule_as_span, ((ch K Y).1 g m hgen hg hm).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨p, hp, r, u, h_deformation, hmo⟩ := hP s F hd b ⟨aeval_homogeneous_scaling_span_integrality_transcendence.branch.inj, aeval_homogeneous_scaling_span_integrality_transcendence.ne, aeval_homogeneous_scaling_span_integrality_transcendence.upper_range_set_is_closed⟩
  have corollary_Q : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := h_deformation.1; omega)
    (by positivity) aeval_homogeneous_scaling_span_integrality_transcendence hmo (alg_hom_result J m hm r p.1 p.2 u h_deformation ε₂ p2) hR homogeneous_submodule_as_span hno
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have exponential_inverse_for_level_two : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have lt_max_right : A J m s p.1 p.2 ε₂ ≤ ∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A J m s p.1 p.2 ε₂| := by
    refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun p => |A J m s p.1 p.2 ε₂|)
      (fun _ _ => abs_nonneg _) hp).trans ?_)
    exact Finset.single_le_sum (f := fun s => ∑ p ∈ P s, |A J m s p.1 p.2 ε₂|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by have := aeval_homogeneous_scaling_span_integrality_transcendence.card; omega))
  have x1 : 0 ≤ ε₂ * (local_chart_independence_structure * d) := by positivity
  have C0prime_lower_bound : 0 ≤ ε₂ * ((ε₁ + local_chart_independence_structure) * |A₀|) := by positivity
  have fin := volume_estimate_bound_transcendence_main_implications (M := m * (m - 1) / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 h_chart_def hH hε p1 p2 rfl aeval_homogeneous_scaling_span_integrality_transcendence.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) lt_max_right (by linarith) (by linarith)
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin


end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
