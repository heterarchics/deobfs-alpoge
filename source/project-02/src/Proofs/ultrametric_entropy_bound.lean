import Proofs.valuation_structure_transfer

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open Module reduced_basis_valuation special_subvariety_dynamical_conjectures scheme_height_bounds morphism_structure_transfer
open scheme_height_bounds.binary_tree (valuation_to_absolute_value_valuation_norm_height_bounds)
open scoped Classical

namespace ultrametric_entropy_bounds

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {τ : Ω}

theorem support_indicator_bound (hM : integral_valuation_structure L τ) (S : Finset Ω) : generic_valuation_property fun b : ring_hom_data L τ => ∀ a ∈ S, a ≠ 0 → b.1 a = 1 := by
  refine Finset.induction_on S ⟨1, one_ne_zero, fun b _ a ha _ => by simp at ha⟩ fun c S _ ih => ?_
  have hc : generic_valuation_property fun b : ring_hom_data L τ => c ≠ 0 → b.1 c = 1 := by
    by_cases h : c = 0
    · exact ⟨1, one_ne_zero, fun _ _ h' => absurd h h'⟩
    · exact ⟨c, h, fun _ hb _ => hb⟩
  obtain ⟨w, hw, hw'⟩ := hM.both _ _ hc ih
  exact ⟨w, hw, fun b hb => (Finset.forall_mem_insert _ _ _).2 (hw' b hb)⟩

theorem log_sup_integrable (hM : integral_valuation_structure L τ) {I : Type} [Finite I] (s : I → Ω) :
    finite_dg_structure fun b : ring_hom_data L τ => Real.log (⨆ i, (b.1 (s i) : ℝ)) := by
  have := Fintype.ofFinite I
  have mem : ∀ i, s i ∈ Finset.univ.image s := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨N, -, hN, -⟩ := hM.level ⟨⊥, inferInstance⟩ (Finset.univ.image s)
  refine ⟨⟨N, fun b b' h => congrArg Real.log (iSup_congr fun i => by rw [h _ (hN _ (mem i))])⟩, ?_⟩
  obtain ⟨w, hw, hw'⟩ := support_indicator_bound hM (Finset.univ.image s)
  refine ⟨w, hw, fun b hb => ?_⟩
  show Real.log _ = 0
  rcases isEmpty_or_nonempty I with h | h
  · simp
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => (b.1 (s i) : ℝ))
    rw [← hi]
    by_cases h0 : s i = 0
    · simp [h0]
    · simp [hw' b hb _ (mem i) h0]

theorem entropy_inequality (hM : integral_valuation_structure L τ) {I J : Type} [Finite I] [Finite J] (s : I → Ω) (t : J → Ω) {c : ℝ} (hc : 0 < c)
    (f : ring_hom_data L τ → ℝ) (e : ∀ b, c * f b = Real.log (⨆ i, (b.1 (s i) : ℝ)) - Real.log (⨆ i, (b.1 (t i) : ℝ)))
    (h : 0 ≤ step_mean f) : logarithmic_supremum L τ t ≤ logarithmic_supremum L τ s := by
  have sf : finite_dg_structure f := by
    have := hM.map₂ (fun x y => c⁻¹ * (x - y)) _ _ (by simp) (log_sup_integrable hM s) (log_sup_integrable hM t)
    simpa only [← e, inv_mul_cancel_left₀ hc.ne'] using this
  have sc : finite_dg_structure (c • f) := hM.map₂ (fun x _ => c * x) f f (by simp) sf sf
  have h1 := hM.integral_axioms_2.add _ _ sc (log_sup_integrable hM t)
  have e2 : (c • f + fun b : ring_hom_data L τ => Real.log (⨆ i, (b.1 (t i) : ℝ))) =
      fun b : ring_hom_data L τ => Real.log (⨆ i, (b.1 (s i) : ℝ)) := funext fun b => by simp [e]
  rw [e2, hM.integral_axioms_2.smul _ _ sf] at h1
  unfold logarithmic_supremum
  rw [h1]
  exact le_add_of_nonneg_left (mul_nonneg hc.le h)

theorem frame_K_nonzero {c : ℕ} {ε h u : ℝ} (hε : 0 < ε) (hh : 0 ≤ h) (hu : u ≤ c * (h + 1)) :
    u / ((c * ⌈ε⁻¹⌉₊ : ℕ) + 1) ≤ ε * h + c := by
  have h1 : 1 ≤ ε * ⌈ε⁻¹⌉₊ := by
    simpa [hε.ne'] using mul_le_mul_of_nonneg_left (Nat.le_ceil ε⁻¹) hε.le
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ ⌈ε⁻¹⌉₊ := Nat.cast_nonneg _
  rw [div_le_iff₀ (by positivity)]
  push_cast
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc hh)
  have h3 := mul_nonneg hε.le hh
  have h4 := mul_nonneg hc (mul_nonneg hc hk)
  nlinarith

end ultrametric_entropy_bounds

open ultrametric_entropy_bounds in
theorem namespace_alias : lift_preserves_property_d_prop := by
  intro normalized_cross_term hP h_intro_16 D local_approx_transfer A h_measure_bound_4 hA P _ V κ _ a R h_fintype_kappa coeff_derivative_map thin f ε ⟨I, J, S, T, n, pairwise_sup_bound, hS, hT, hf⟩ cross_term_hyp
  have := hS.1.1
  have := hT.1.1
  have hQ : indexed_compatible_family V (fun π => I π ⊕ J π) fun π τ => Sum.elim (S π τ) (T π τ) := ⟨hS.1.growth_bound_finset_sum hT.1,
    A.elim (P := Σ π, I π ⊕ J π) (V := fun p => V p.1) (I := fun p => I p.1) (J := fun p => J p.1)
      (f := fun p τ => Sum.elim (S p.1 τ) (T p.1 τ)) (fun p => p.2)
      (fun _ _ ρ h_lift_extra i => A.pull (ρ := fun p => ⟨(ρ p).1, i p⟩) hS.2 (h_lift_extra.approx_pi.sigma_mk _))
      (fun _ _ ρ h_lift_extra i => A.pull (ρ := fun p => ⟨(ρ p).1, i p⟩) hT.2 (h_lift_extra.approx_pi.sigma_mk _))⟩
  obtain ⟨c, matrix_product_identity_implication, hc⟩ := hA P V κ a R h_fintype_kappa coeff_derivative_map thin _ _ hQ
  obtain ⟨C, theta_diff_in_valuation_subring, hC⟩ := h_measure_bound_4 P I J _ (fun π => c π * ⌈(ε π)⁻¹⌉₊) hS.1 hT.1 (ideal_structure_transfer D local_approx_transfer coeff_derivative_map hQ) (matrix_product_identity_implication.mul cross_term_hyp.ceil_power_op)
  refine ⟨fun π => c π + |C π|, matrix_product_identity_implication.nat_coe_real.real_add theta_diff_in_valuation_subring.real_abs, fun π hε hm σ y hy E _ _ _ X hE => ?_⟩
  have hn : (0 : ℝ) < n π + 1 := by positivity
  have eval_shifted : ∀ {k : Type} [Field k] (x : V π → k) (v v' : AbsoluteValue k ℝ), (n π + 1) * f π ⟨k, x, v⟩ =
      Real.log (⨆ i, v (S π ⟨k, x, v'⟩ i)) - Real.log (⨆ i, v (T π ⟨k, x, v'⟩ i)) := fun x v v' =>
    (hf π _).2.2.trans (congrArg₂ _ (congrArg _ (iSup_congr fun i => congrArg v (algebraic_independent_cons hS π x _ _ i)))
      (congrArg _ (iSup_congr fun i => congrArg v (algebraic_independent_cons hT π x _ _ i))))
  let s : I π → dual_algebraic_closure_Q := S π ⟨dual_algebraic_closure_Q, y, .trivial⟩
  let t : J π → dual_algebraic_closure_Q := T π ⟨dual_algebraic_closure_Q, y, .trivial⟩
  have s0 : s ≠ 0 := (hf π ⟨dual_algebraic_closure_Q, y, .trivial⟩).1
  have t0 : t ≠ 0 := (hf π ⟨dual_algebraic_closure_Q, y, .trivial⟩).2.1
  have h1 := hC π (by
    rintro L τ hτ s - t - ⟨x, hx, e⟩
    obtain rfl : s = S π ⟨ℂ, x, .trivial⟩ := funext fun i => e (.inl i)
    obtain rfl : t = T π ⟨ℂ, x, .trivial⟩ := funext fun i => e (.inr i)
    exact entropy_inequality (normalized_cross_term.mean L ℂ τ hτ) _ _ hn _ (fun b => eval_shifted x (valuation_to_absolute_value_valuation_norm_height_bounds b.1) .trivial) (hm L τ hτ x hx))
    σ s s0 t t0 ⟨σ ∘ y, hy, fun i => (morphism_structure_transfer.map hQ π σ y .trivial _ i).symm⟩
  have h0 : 0 ≤ ht (y ∘ a π) := (hP.part.1 _ _ (y ∘ a π) _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have h2 := frame_K_nonzero (u := ht (Sum.elim s t)) hε h0 (hc π σ y .trivial hy).1
  choose y₀ hy₀ using hE
  obtain rfl : y = algebraMap E dual_algebraic_closure_Q ∘ y₀ := funext fun v => (hy₀ v).symm
  obtain ⟨fs, e_image_finset⟩ := (hP.sum E X _ s fun i => ⟨_, (morphism_structure_transfer.map hS π _ y₀ .trivial _ i).symm⟩).1 s0
  obtain ⟨amf_construction, cylinder_indicator⟩ := (hP.sum E X _ t fun i => ⟨_, (morphism_structure_transfer.map hT π _ y₀ .trivial _ i).symm⟩).1 t0
  obtain ⟨-, add, smul, -⟩ := h_intro_16 E X
  obtain ⟨f1, e1⟩ := smul (fun v => Real.log (⨆ i, v (t i))) (-1) amf_construction
  obtain ⟨f2, e2, -⟩ := add (fun v => Real.log (⨆ i, v (s i))) _ fs f1
  obtain ⟨parametric_hypotheses_imply_cardinality_bound, eval_one_neg_three_sum_twelve⟩ := smul _ (n π + 1 : ℝ)⁻¹ f2
  have e : (fun v => f π ⟨dual_algebraic_closure_Q, algebraMap E dual_algebraic_closure_Q ∘ y₀, v⟩) = fun v => (n π + 1 : ℝ)⁻¹ *
      (Real.log (⨆ i, v (s i)) + -1 * Real.log (⨆ i, v (t i))) := funext fun v => by
    rw [eq_inv_mul_iff_mul_eq₀ hn.ne', eval_shifted _ v .trivial, neg_one_mul, ← sub_eq_add_neg]
  rw [e]
  refine ⟨parametric_hypotheses_imply_cardinality_bound, ?_⟩
  rw [eval_one_neg_three_sum_twelve, e2, e1, e_image_finset, cylinder_indicator, le_inv_mul_iff₀ hn]
  have hd : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  generalize ht ((algebraMap E dual_algebraic_closure_Q ∘ y₀) ∘ a π) = h at *
  have h3 : log_height_with_one t - log_height_with_one s ≤ ε π * h + (c π + |C π|) := by linarith [le_abs_self (C π)]
  have h4 := mul_le_mul_of_nonneg_left h3 hd
  have h5 : 0 ≤ n π * (finrank ℚ E * (ε π * h + (c π + |C π|))) := by positivity
  linarith

end bounded_height_framework.algebraic_independence_bounding
