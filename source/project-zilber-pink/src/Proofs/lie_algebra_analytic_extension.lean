import Proofs.symmetric_lie_extension
import Proofs.multivariate_polynomial_vanishing
import Proofs.poly_lie_span_rank
import Proofs.trace_norm_bounds

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem symmetric_matrix_block_decomposition {g₁ r₁ : ℕ} {T : triplet_structure (g₁ + g + (r₁ + r))} (h : T.IsSymm)
    (o : ∀ i j, T (box_add_rearrangement g₁ r₁ g r (.inl i)) (box_add_rearrangement g₁ r₁ g r (.inr j)) = 0) : T = combine_integrals (T.submatrix
      (box_add_rearrangement g₁ r₁ g r ∘ .inl) (box_add_rearrangement g₁ r₁ g r ∘ .inl)) (T.submatrix (box_add_rearrangement g₁ r₁ g r ∘ .inr) (box_add_rearrangement g₁ r₁ g r ∘ .inr)) := by
  have o' := fun i j => (h.apply _ _).trans (o i j)
  ext i j
  obtain ⟨i | i, rfl⟩ := (box_add_rearrangement g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (box_add_rearrangement g₁ r₁ g r).surjective j <;>
    simp [o, o', combine_integrals]
theorem diagonal_conjugation_preserves_relation {g₁ r₁ : ℕ} {κ : Type} {d : ℂ → κ → ℂ} {U : ℂ → triplet_structure (g + r)} {Δ : triplet_structure (g + r)} (h : shifted_lattice_map d U Δ)
    (s : triplet_structure (g₁ + r₁)) : shifted_lattice_map d (fun t => combine_integrals s (U t)) (combine_integrals 0 Δ) := fun P hP => by
  choose q hq using fun x => show ∃ q : MvPolynomial (κ ⊕ grid_pair (g + r)) ℂ, ∀ t T, eval (Sum.elim (d t) (eval_grid_pair T)) q =
      Sum.elim (d t) (eval_grid_pair (combine_integrals s T)) x by
    rcases x with x | ⟨i, j⟩
    · exact ⟨X (.inl x), fun _ _ => eval_X _⟩
    obtain ⟨i | i, rfl⟩ := (box_add_rearrangement g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (box_add_rearrangement g₁ r₁ g r).surjective j
    exacts [⟨.C (s i j), by simp [combine_integrals, eval_grid_pair]⟩, ⟨0, by simp [combine_integrals, eval_grid_pair]⟩, ⟨0, by simp [combine_integrals, eval_grid_pair]⟩,
      ⟨X (.inr (i, j)), by simp [combine_integrals, eval_grid_pair]⟩]
  simpa only [eval_bind_eval, hq, linear_in_first_argument] using h (bind₁ q P) fun t ht => by simpa only [eval_bind_eval, hq] using hP t ht
theorem lie_algebra_span_submodule_bound {n : ℕ} (𝔥 : Lie n) (T : triplet_structure n) :
    Submodule.span ℂ ((fun A : matrix_over n ℂ => tau_matrix T * A * extract_row_from_torus T) '' cons_bit 𝔥) ≤ idempotent_trace_decomposition 𝔥 T := by
  refine Submodule.span_le.2 (Set.image_subset_iff.2 fun A hA => ?_)
  induction hA using Submodule.span_induction with
  | mem x hx => exact hx.elim fun A h => Submodule.subset_span ⟨A, h.1, h.2 ▸ rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa [Matrix.mul_add, Matrix.add_mul] using add_mem hx hy
  | smul t x _ hx => simpa using Submodule.smul_mem _ t hx
theorem homogeneous_vanishing_membership (b : frobenius_lift_theta_axioms_bundle) {M : ℕ} {c₀ : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))} (hg : good_function_structure_probabilistic_independence_bounds g M c₀ 𝒯) {𝔲 : Sub r} {D : cell_lifting_data g r M 𝔲}
    {V : Set (triplet_structure (g + r))} (hV : F.ring_like_structure_on_relation (extended_siegel_domain g r) D.theta_specialization V) {Z : poly_degree_bound_structure g r M 𝔲} {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r)
    (h : ∀ P k, P.IsHomogeneous k → (∀ T ∈ V ∩ Z.Z, eval (co M T) P = 0) → eval (co M T) P = 0) : T ∈ V ∩ Z.Z := by
  obtain ⟨𝓕, u1, double_submodule_via_product⟩ := ((((b.transc_rank_props g r M _ _ hg 𝔲 D).2.1 ⊤).2.1 V).1 hV).1
  refine ⟨double_submodule_via_product.ge ⟨hT, fun f hf => ?_⟩, hT, funext fun i => ?_⟩
  · obtain ⟨n, P, triple_product_of_t_minus_one_is_zero, -, rfl⟩ := u1 hf
    exact h P n triple_product_of_t_minus_one_is_zero fun T hT => (double_submodule_via_product.le hT.1).2 _ hf
  · have := h _ _ ((isHomogeneous_monomial 1 (Z.deg i)).sub (isHomogeneous_monomial 1 rfl)) fun T hT => by
      rw [map_sub, ← eval_monomial_eq, ← eval_monomial_eq, hT.2.2, sub_self]
    rwa [map_sub, ← eval_monomial_eq, ← eval_monomial_eq, sub_eq_zero] at this

theorem analytic_path_existence_lie_extension_analytic (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) {M : ℕ} (M0 : 0 < M) {c₀ : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))}
    (hg : good_function_structure_probabilistic_independence_bounds g M c₀ 𝒯) {𝔲 : Sub r} {D : cell_lifting_data g r M 𝔲} (ha : D.polynomial_data_structure) {V : Set (triplet_structure (g + r))}
    (hV : F.ring_like_structure_on_relation (extended_siegel_domain g r) D.theta_specialization V) (Z : poly_degree_bound_structure g r M 𝔲) (g₁ r₁ : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (μ μ' : ℕ) :
    ∃ C : ℝ, ∀ s : triplet_structure (g₁ + r₁), bounded_element_condition c s → ∀ (k N : ℕ) (S : Finset (triplet_structure (g + r))), 1 ≤ N →
      (∀ p ∈ S, bounded_element_condition c p ∧ p ∈ V ∩ Z.Z ∧ D.good_dim (D.closure_transfer_across_spans p) = k ∧ ∃ 𝔥, good_sequence_properties 𝔥 (combine_integrals s p) ∧ spectral_gap_data 𝔥 N ∧ module_finite_bound (cons_bit 𝔥) (combine_integrals s p) = μ ∧
        bilinear_rank (cons_bit 𝔥) (combine_integrals s p) = μ' ∧ ∀ T ∈ extended_siegel_domain g r, good_sequence_properties 𝔥 (combine_integrals s T) → T ∈ D.closure_transfer_across_spans p) → C * (N : ℝ) ^ ε < S.card →
      ∃ T : ℂ → triplet_structure (g + r), T 0 ∈ S ∧ analytic_matrix_path_property T ∧ (∀ t ∈ ball (0 : ℂ) 1, T t ∈ V ∩ Z.Z) ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ T 0) ∧
        ∀ 𝔩, compatible_tau_lie 𝔩 (T 0) → (∀ t ∈ ball (0 : ℂ) 1, T t ∈ shifted_set 𝔩 (T 0)) → is_algebraically_dependent (1 + product_height (𝔩 ⊓ combined_lie_algebra 𝔲 (T 0)) (T 0)) (matrix_eq_entrywise T) := by
  classical
  obtain ⟨M', δ, β, _, m0, hf⟩ := lt_def_2 b M0 (b.ps_val_galois g r M _ _ hg) (W := V ∩ Z.Z) (fun _ h => h.2.1) g₁ r₁
  obtain ⟨L, _, R, hR⟩ := choose_bounded_ideal_data k (g₁ + g + (r₁ + r)) μ μ' (fin_g_coproduct (g₁ + g + (r₁ + r)) × fin_g_coproduct (g₁ + g + (r₁ + r)))
  obtain ⟨δ', hδ⟩ := Finite.exists_le fun i => (R i).totalDegree
  obtain ⟨e, ms⟩ := l.integral_basis (g₁ + g) (r₁ + r) c hc
  obtain ⟨rk, C₁, fiber_norm_scaling⟩ := (l.main_boundedness (g₁ + g) (r₁ + r)).imp_right (· c hc)
  obtain ⟨C, matrix_entry_bound_conjTranspose⟩ := b.hilbert_nullstellensatz_2 (g₁ + g) (r₁ + r) M' (δ + δ' + 1) c (ε / (e + 1 : ℕ)) ((fin_g_coproduct (g₁ + g + (r₁ + r)) ×
    fin_g_coproduct (g₁ + g + (r₁ + r))) × fin_g_coproduct (g₁ + g + (r₁ + r)) × fin_g_coproduct (g₁ + g + (r₁ + r))) (L ⊕ Fin (g₁ + r₁) × Fin (g + r))
    ((fin_g_coproduct (g₁ + g + (r₁ + r)) × fin_g_coproduct (g₁ + g + (r₁ + r))) ⊕ Fin (g₁ + r₁) × Fin (g + r)) β m0 hc (by positivity)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (g₁ + g + (r₁ + r) : ℕ) + (g₁ + g + (r₁ + r) : ℕ) := ⟨_, rfl⟩
  refine ⟨C * ((B * B * |C₁| + 1) * 3 ^ (e + 1)) ^ (ε / (e + 1 : ℕ)), fun s hs k N S height_bound_implications hS hC => ?_⟩
  obtain ⟨f, f1, f2, l_fixes_vector_c⟩ := hf s hs.1
  have red := fun p hp => ((l.pair_product_compat g₁ r₁ g r).1 s p).2.1 c hs (hS p hp).1
  choose! 𝔥 a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A using fun p hp => (hS p hp).2.2.2
  choose! H Λ bound_iterated k_leq_R_bound card_le_two_pow_T using fun p hp => ms _ _ N (red p hp) (a1 p hp) (a2 p hp)
  obtain ⟨Y, one_le_y_x, y2, h_zero_set_cover⟩ : ∃ Y : ℝ, 1 ≤ Y ∧ (∀ z : ℤ, |z| ≤ (N + 2) ^ e → |(z : ℝ)| ≤ Y) ∧ Y = 3 ^ (e + 1) * N ^ (e + 1) := by
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 height_bound_implications
    rw [← mul_pow]
    exact ⟨_, one_le_pow₀ (by linarith), fun z h => le_trans (by exact_mod_cast h) ((pow_le_pow_left₀ (by positivity)
      (show (N : ℝ) + 2 ≤ 3 * N by linarith) e).trans (pow_le_pow_right₀ (by linarith) e.le_succ)), rfl⟩
  have def_delta_weighted_term : Y ≤ (B * B * |C₁| + 1) * Y := le_mul_of_one_le_left (by linarith)
    (le_add_of_nonneg_left (mul_nonneg (mul_self_nonneg B) (abs_nonneg _)))
  let σ := box_add_rearrangement g₁ r₁ g r
  have pr : ∀ p, (combine_integrals s p).submatrix (σ ∘ .inr) (σ ∘ .inr) = p := fun p => by ext i j; simp [combine_integrals, σ]
  have off : ∀ p i j, eval_grid_pair (combine_integrals s p) (σ (.inl i), σ (.inr j)) = 0 := fun p i j => by simp [combine_integrals, σ, eval_grid_pair]
  have dt : ∀ p ∈ S, exists_decomposition (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) = cons_bit (𝔥 p) := fun p hp => (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans (k_leq_R_bound p hp).symm
  have hR' := fun p hp T => dt p hp ▸ hR (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) T
  have ad : ∀ p ∈ S, ∀ p' ∈ S, (∀ i, eval (Sum.elim (fun x => (H p' x.1 x.2.1 x.2.2 : ℂ)) (eval_grid_pair (combine_integrals s p))) (R i) = 0) →
      good_sequence_properties (𝔥 p') (combine_integrals s p) := fun p hp p' hp' h => ((rk _ _ (a1 p' hp')).1 _ (red p hp).1).2 (by
    rw [a3 p' hp', a_le_t_minus_invR_times_J_with_Q p' hp']; exact (hR' p' hp' _).1.1 h)
  obtain ⟨_, h1, _, h2, T, d, c1, c2, abs_le_one_cases, main_result_step_three, linear_bound_coefficient, ⟨t₀, main_result_final, main_classification_result⟩, secondary_classification_result⟩ := matrix_entry_bound_conjTranspose _ (S.image (combine_integrals s))
    (fun P x => H (P.submatrix (σ ∘ .inr) (σ ∘ .inr)) x.1 x.2.1 x.2.2) f
    (Sum.elim R fun x => X (.inr (σ (.inl x.1), σ (.inr x.2)))) (one_le_y_x.trans def_delta_weighted_term) (fun i => (f1 i).trans (by omega))
    (Sum.rec (fun i => (hδ i).trans (by omega)) fun _ => (totalDegree_X _).trans_le (by omega))
    (Finset.forall_mem_image.2 fun p hp => by
      simp only [pr, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_X, off, implies_true, and_true]
      exact ⟨red p hp, f2 p (hS p hp).2.1, (hR' p hp _).1.2 ⟨(a3 p hp).le, (a_le_t_minus_invR_times_J_with_Q p hp).le⟩,
        fun x => (y2 _ (bound_iterated p hp _ _ _).1).trans def_delta_weighted_term⟩)
    (Finset.forall_mem_image.2 fun p' hp' => ⟨Sum.elim (fun x j => Λ p' x (.inr j.2) (.inl j.1))
      fun x => Pi.single (σ (.inl x.1), σ (.inr x.2)) 1, by
        simp only [pr, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_X, trace_sum_identity, Pi.single_apply, Int.cast_ite, Int.cast_one,
          Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, (hR' p' hp' _).1]
        refine ⟨⟨fun x j => (y2 _ (bound_iterated p' hp' _ _ _).2).trans def_delta_weighted_term, fun x j => by split_ifs <;> simp <;> linarith⟩,
          fun Δ T _ _ h h' => ⟨?_, fun x => (congrArg₂ (· + ·) (h'.2 x) (h.2 x)).trans (add_zero _)⟩,
          Finset.forall_mem_image.2 fun p hp h => ⟨fun x => ?_, fun x => by rw [off, norm_zero]; linarith⟩⟩
        · obtain ⟨a, b⟩ := (rk _ _ (a1 p' hp')).2.1 T Δ ((card_le_two_pow_T p' hp' _).2 h.1)
          rw [a, b]
          exact h'.1
        obtain ⟨W, w_of_EE_identity, w_of_WEx_identity⟩ := fiber_norm_scaling _ _ (red p hp) (ad p hp p' hp' ((hR' p' hp' _).1.2 h.1))
        have := iterate_subset_prev (Y := fromBlocks 0 (combine_integrals s p) 0 0 - W) (fun i j => y2 _ (bound_iterated p' hp' x i j).2)
          fun i j => (w_of_WEx_identity i j).trans (le_abs_self _)
        rw [Matrix.mul_sub, trace_sub, (card_le_two_pow_T p' hp' W).1 w_of_EE_identity x, sub_zero, ← hB] at this
        linarith⟩) (by
      rw [Finset.card_image_of_injective (f := combine_integrals s) _ fun p q e => by rw [← pr p, e, pr], h_zero_set_cover, ← mul_assoc _ _ (_ ^ _),
        Real.mul_rpow (mul_nonneg (add_nonneg (mul_nonneg (mul_self_nonneg B) (abs_nonneg _)) zero_le_one) (by positivity))
          (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg, mul_div_cancel₀ _ (by positivity),
        ← mul_assoc]
      exact hC)
  obtain ⟨⟨p, hp, rfl⟩, p', hp', rfl⟩ := And.intro (Finset.mem_image.1 h1) (Finset.mem_image.1 h2)
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  clear matrix_entry_bound_conjTranspose ms fiber_norm_scaling hC f1 f2 hf hδ bound_iterated card_le_two_pow_T y2 def_delta_weighted_term h1 h2
  simp only [pr, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_X, Prod.forall] at main_result_step_three secondary_classification_result
  obtain ⟨U', U, h_diff_at_zero_3, complex_sum_bounded_by, derivation_six_is_zero, rfl, d1⟩ : ∃ U' U, smooth_decay_condition (matrix_eq_entrywise U') ∧ smooth_decay_condition (matrix_eq_entrywise U) ∧ U' 0 = s ∧ U 0 = p ∧
      ∀ t ∈ ball (0 : ℂ) 1, T t = combine_integrals (U' t) (U t) :=
    ⟨fun t => (T t).submatrix (σ ∘ .inl) (σ ∘ .inl), fun t => (T t).submatrix (σ ∘ .inr) (σ ∘ .inr), fun x => c1.1 (_, _),
      fun x => c1.1 (_, _), by ext i j; simp [abs_le_one_cases, combine_integrals, σ], by ext i j; simp [abs_le_one_cases, combine_integrals, σ],
      fun t ht => symmetric_matrix_block_decomposition (c1.2 t ht).1 (secondary_classification_result t ht).2.2⟩
  have d2 := fun t ht => ((l.pair_product_compat g₁ r₁ g r).1 (U' t) (U t)).1.1 (by rw [← d1 t ht]; exact c1.2 t ht)
  have d3 := fun t ht => l_fixes_vector_c _ (d2 t ht).1 _ (d2 t ht).2 (by rw [← d1 t ht]; exact (secondary_classification_result t ht).1)
  replace d1 : ∀ t ∈ ball (0 : ℂ) 1, T t = combine_integrals s (U t) := fun t ht => by
    rw [d1 t ht, constant_on_unit_ball h_diff_at_zero_3 (fun t ht => (d3 t ht).1) t ht, derivation_six_is_zero]
  refine ⟨U, hp, ⟨complex_sum_bounded_by, fun t ht => (d2 t ht).2⟩, fun t ht => homogeneous_vanishing_membership b hg hV (d2 t ht).2 (d3 t ht).2,
    ⟨t₀, main_result_final, fun h => main_classification_result (by rw [d1 t₀ main_result_final, h])⟩, fun 𝔩 e1 e2 => rank_bound_from_vanishing G c2 complex_sum_bounded_by linear_bound_coefficient (U := idempotent_trace_decomposition (𝔩 ⊓ combined_lie_algebra 𝔲 (U 0)) (U 0))
      fun Δ h => ?_⟩
  have g1 := ad _ hp p' hp' fun i => by rw [← main_result_step_three, ← abs_le_one_cases]; exact (secondary_classification_result 0 z0).2.1 i
  obtain ⟨𝔨, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := (l.pair_product_compat g₁ r₁ g r).2.2.1 _ _ _ g1
  have integer_null_vector_existence_result := cell_lifting_data.degree_plus_finrank_identity_for_torus l ha (hS _ hp).1.1
  have existence_bound_lie_auxiliary := cell_lifting_data.degree_plus_finrank_identity_for_torus l ha (hS _ hp').1.1
  rw [(hS _ hp).2.2.1] at integer_null_vector_existence_result
  rw [(hS _ hp').2.2.1] at existence_bound_lie_auxiliary
  rw [((l.orbit_topology g r _ _ e1).2.2.2.1 _ ((((l.orbit_stabilizer_axioms_2 g r).2.2 _ e1.1).2.2.2.2.2 𝔲 D.symm).1.top_divides_y0 l)).2.2.1]
  refine ⟨perturbation_in_lie_normalizer l h e1 e2, dimension_inequality_submodule G l D g2 (hS _ hp').1.1 (fun T hT => ackermann_bound_by_A p' hp' T hT.1 (eta2_over_eta3_cubed.le hT)) (existence_bound_lie_auxiliary.symm.trans integer_null_vector_existence_result)
    ((analytic_zeta_polynomial_dependence_result Δ).2 (lie_algebra_span_submodule_bound _ _ ?_))⟩
  obtain ⟨matrix_right_inverse, -, matrix_left_inverse, unit_shift_lemma⟩ := rk _ _ g1
  have := (hR' p' hp' _).2 ((le_antisymm (((rk _ _ (a1 p' hp')).1 _ g1.1).1 g1).1
    ((matrix_right_inverse _ (a1 p' hp').1).1 (a1 p' hp')).1).trans (a3 p' hp')) (combine_integrals 0 Δ) (fun i => by
      rw [← main_result_step_three]
      exact diagonal_conjugation_preserves_relation h s (R i) fun t ht => by simpa only [← d1 t ht] using (secondary_classification_result t ht).2.1 i) _ g1.2.2 matrix_left_inverse
  rwa [unit_shift_lemma, Submodule.smul_mem_iff _ (by simp)] at this
end N
end theta_series_lie_algebra
