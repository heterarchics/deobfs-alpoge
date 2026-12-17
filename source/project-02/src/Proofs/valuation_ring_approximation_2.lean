import Proofs.modular_form_axioms

namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
open CategoryTheory AlgebraicGeometry derivation_interpolation_data geometric_setup_field_extension_valuation IntermediateField

namespace implies_conclusion_h_statement
variable {E K : Type} [Field E] [Field K] [Algebra E K] {W W' : ValuationSubring K} {s s' : K} {a a' : E}

theorem mem_3 (o : Over E W) (h : W.valuation (s - algebraMap E K a) < 1) : s ∈ W := by
  simpa using add_mem ((W.valuation_le_one_iff _).1 h.le) (o a)

theorem mul (o : Over E W) (h : W.valuation (s - algebraMap E K a) < 1) (h' : W.valuation (s' - algebraMap E K a') < 1) :
    W.valuation (s * s' - algebraMap E K (a * a')) < 1 := by
  rw [show s * s' - algebraMap E K (a * a') = s * (s' - algebraMap E K a') + algebraMap E K a' * (s - algebraMap E K a) by
    rw [map_mul]; ring]
  refine W.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  exacts [(mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (mem_3 o h))).trans_lt h',
    (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (o _))).trans_lt h]

theorem inverse_in_W_implies_valuation_ge_one (n : s ≠ 0) (h : s⁻¹ ∈ W) : ¬ W.valuation s < 1 := fun e => by
  have := (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 h)).trans_lt e
  rw [← map_mul, inv_mul_cancel₀ n, map_one] at this
  exact this.false

theorem lower_tail_sup (o : Over E W) (h : W.valuation (s - algebraMap E K a) < 1) : W.valuation s < 1 ↔ a = 0 := by
  refine ⟨fun e => by_contra fun n => inverse_in_W_implies_valuation_ge_one (W := W) (s := algebraMap E K a) (by simpa using n)
    (by simpa using o a⁻¹) ?_, fun e => by simpa [e] using h⟩
  simpa using W.valuation.map_sub_lt e h

theorem eq (o : Over E W) (o' : Over E W') (S : Set K)
    (h : ∀ s ∈ S, ∃ a, W.valuation (s - algebraMap E K a) < 1 ∧ W'.valuation (s - algebraMap E K a) < 1)
    (l : ∀ f ∈ W', ∃ s ∈ Algebra.adjoin E S, s ≠ 0 ∧ s⁻¹ ∈ W' ∧ s * f ∈ Algebra.adjoin E S) : W = W' := by
  have H : ∀ s ∈ Algebra.adjoin E S, ∃ a, W.valuation (s - algebraMap E K a) < 1 ∧
      W'.valuation (s - algebraMap E K a) < 1 := fun s hs => by
    induction hs using Algebra.adjoin_induction with
    | mem s hs => exact h s hs
    | algebraMap a => exact ⟨a, by simp, by simp⟩
    | add s s' _ _ h h' =>
      obtain ⟨a, h1, h2⟩ := h
      obtain ⟨a', ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := h'
      refine ⟨a + a', ?_⟩
      rw [map_add, add_sub_add_comm]
      exact ⟨W.valuation.map_add_lt h1 ceiling_quotient_formula, W'.valuation.map_add_lt h2 degree_formula_local_embedding_approximation⟩
    | mul s s' _ _ h h' =>
      obtain ⟨a, h1, h2⟩ := h
      obtain ⟨a', ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := h'
      exact ⟨a * a', mul o h1 ceiling_quotient_formula, mul o' h2 degree_formula_local_embedding_approximation⟩
  have k : ∀ f ∈ W', f ∈ W ∧ (W'.valuation f < 1 → W.valuation f < 1) := fun f hf => by
    obtain ⟨s, hs, n, u, r⟩ := l f hf
    obtain ⟨a, h1, h2⟩ := H s hs
    obtain ⟨c, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := H _ r
    have e : W.valuation (s * f) = W.valuation f := by
      rw [map_mul, le_antisymm ((W.valuation_le_one_iff _).2 (mem_3 o h1))
        (le_of_not_gt fun e => inverse_in_W_implies_valuation_ge_one n u ((lower_tail_sup o' h2).2 ((lower_tail_sup o h1).1 e))), one_mul]
    rw [← W.valuation_le_one_iff, ← e, W.valuation_le_one_iff]
    refine ⟨mem_3 o ceiling_quotient_formula, fun v => (lower_tail_sup o ceiling_quotient_formula).2 ((lower_tail_sup o' degree_formula_local_embedding_approximation).1 ?_)⟩
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((W'.valuation_le_one_iff _).2 (mem_3 o' h2))).trans_lt v
  refine le_antisymm (fun g hg => by_contra fun n => ?_) fun f hf => (k f hf).1
  have g_at_base : g ≠ 0 := by rintro rfl; exact n (zero_mem _)
  refine inverse_in_W_implies_valuation_ge_one (inv_ne_zero g_at_base) (by rwa [inv_inv]) ((k _ ((W'.mem_or_inv_mem g).resolve_left n)).2 ?_)
  rw [← W'.valuation_le_one_iff, not_le] at n
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ n

end implies_conclusion_h_statement

theorem implies_conclusion_h_statement : axioms_imply_chart_completeness := by
  intro b Φ E _ _ φ
  obtain ⟨p1, p2, two_pow_le_ack_three⟩ := b.curve_over_field_axiom_2 E φ.C
  obtain ⟨r1, r2⟩ := b.iterative_approx_estimates _ _ φ.i
  obtain ⟨⟨τ, hτ, -⟩, e, he⟩ := b.valuation_local_props E φ.C
  have back : ∀ (x : φ.C.pointed_stalk_hom) W, W.toSubring = stalk_image_subring x.sequence_term → zero_preserving_map φ.q W (x.1 ≫ φ.i) := fun x W h => by
    refine ⟨fun a => h.ge (p2 a _), fun f a hf => ?_⟩
    obtain ⟨f', h1, -, -, h2⟩ := r2 x.sequence_term f (hf.imp fun _ e => e.1)
    exact ⟨f', h1, ((b.chi_norm_sq_vanishes E φ.C _ W h).1 _).1 ((two_pow_le_ack_three x f' a).1 ((h2 E x.1 a rfl).1 hf))⟩
  refine ⟨⟨by rw [Category.assoc, φ.isPullback.w, ← Category.assoc, p1], ?_, ⟨⟨τ, hτ⟩⟩, (b.smooth_point_condition_2 Φ E φ).2⟩,
    fun x y h => Subtype.ext (φ.isPullback.hom_ext h (by rw [x.2, y.2])), fun p => ⟨fun h =>
      ⟨⟨φ.isPullback.lift p (𝟙 _) (by rw [h, Category.id_comp]), φ.isPullback.lift_snd _ _ _⟩,
        φ.isPullback.lift_fst _ _ _⟩, ?_⟩, fun x W => ⟨fun h => ?_, back x W⟩⟩
  · obtain ⟨χ, hχ⟩ := Φ.elim_2 (derivative_region φ.q)
    obtain ⟨t, ρ, h⟩ := (b.mv_poly_iterated Φ E φ χ.toaffine_cover_pair).1 hχ
    rw [eq_top_iff, ← ((b.mv_poly_iterated Φ E φ χ.toaffine_cover_pair).2 t ρ h).1.2]
    exact adjoin.mono _ _ _ (by rintro _ ⟨a, rfl⟩; exact ⟨_, h.2.2 a⟩)
  · rintro ⟨x, rfl⟩
    rw [Category.assoc, φ.isPullback.w, ← Category.assoc, x.2, Category.id_comp]
  obtain ⟨χ, hχ⟩ := Φ.elim_2 (φ.i x.sequence_term)
  have g : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ χ.U := (genericPoint_specializes x.sequence_term).mem_open (φ.i ⁻¹ᵁ χ.U).2 hχ
  obtain ⟨t, ρ, k⟩ := (b.mv_poly_iterated Φ E φ χ.toaffine_cover_pair).1 (r1.symm.subst (motive := (· ∈ χ.U)) g)
  obtain ⟨-, ceiling_quotient_formula, degree_formula_local_embedding_approximation, -⟩ := (b.mv_poly_iterated Φ E φ χ.toaffine_cover_pair).2 t ρ k
  have h' := back x _ (he x.sequence_term).1
  obtain ⟨ψ, hψ, -⟩ := (b.stalk_specialization Φ.X _ φ.q).1
  have un : ∀ f z z', stalk_eval_at_point φ.q f z → stalk_eval_at_point φ.q f z' → z = z' := fun f z z' h h' =>
    ((hψ _ _).1 h).2.symm.trans ((hψ _ _).1 h').2
  rw [implies_conclusion_h_statement.eq h.1 h'.1 (Set.range ρ) ?_ fun f hf => ?_, (he _).1]
  · rintro _ ⟨c, rfl⟩
    obtain ⟨d, hd⟩ := ((b.val_ring_axioms Φ.X).2.2 _ χ.mem c _ hχ).1
    obtain ⟨w, period_matrix_col0, between_points_inequality⟩ := h.2 (χ.ι c) _ ⟨d, hd, rfl⟩
    obtain ⟨w', weight_vector_root_height_bounds_3_3, torsion_setup_w_four_eq_zero⟩ := h'.2 (χ.ι c) _ ⟨d, hd, rfl⟩
    exact ⟨_, un _ _ _ period_matrix_col0 (k.2.2 c) ▸ between_points_inequality, un _ _ _ weight_vector_root_height_bounds_3_3 (k.2.2 c) ▸ torsion_setup_w_four_eq_zero⟩
  · obtain ⟨s, s1, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains⟩ := ((b.sections' E φ.C.X φ.C.hom _ g).2.2 ceiling_quotient_formula).1 x.sequence_term hχ f ((he _).1.le hf)
    exact ⟨s, degree_formula_local_embedding_approximation.ge s1, s2, (he _).1.ge main_theorem_chain_2_main_implication_chains, degree_formula_local_embedding_approximation.ge main_theorem_chain_3_main_implication_chains⟩

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
