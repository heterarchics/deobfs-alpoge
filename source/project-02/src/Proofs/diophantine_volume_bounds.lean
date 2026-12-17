import Proofs.bounded_height_approximation
import Proofs.frame_bound_constants

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results.sieve_data_structure_sieve_approximation_bounds_3

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures main_approximation_theorem diophantine_approximation_main_3 frame_determinant_log_bound algebraic_independence_bounding
open scoped Classical

theorem diophantine_approximation_bound_diophantine_approximation_and_volume_bounds (G : diophantine_approximation_main_3.cone_hypotheses) (fn : polynomial_valuation_transfer_diophantine_approximation_main_8) (gb : linear_independence_determinant) (pi : frame_polynomial_height_bound) :
    ∃ c₀ : ℕ × ℕ × ℕ → ℝ, admissible_growth c₀ ∧ ∀ N₀ N m r : ℕ, m * N₀ ^ 2 + N₀ ≤ N → 0 < m → ∃ A : ℝ, A = c₀ (N₀, m, r) ∧
    induction_on_degree fun F K _ _ _ _ _ _ P => ∀ (X : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q) (V : ℝ),
      frame_branch_points_bound P X b N₀ → finrank dual_algebraic_closure_Q (X.R m 0) = r → bounded_by_Q X b N m V → universally_over_number_fields fun E _ _ _ =>
        ∀ (C : smooth_proper_integral_curve E) (j : C.field →+* K), canonical_submodule_pair C j → (∀ y, P.is_fixed F y → y ∈ Set.range j) →
          height_bound_property_diophantine_approximation_main_8 E (Set.range j) X m (finrank ℚ E * (V + A)) := by
  obtain ⟨c, pl, ch, dl⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨G.def_X, G.place, G.frame_extension, G.local_det_bound⟩
  obtain ⟨c₁, t₁, pi⟩ := pi
  refine ⟨fun p => Real.log p.2.2.factorial + p.2.2 * (c₁ (p.1, p.2.1 * 2) +
    (p.1 ^ 2 * p.2.1 + 1 : ℕ) * Real.log p.1.factorial), admissible_growth.real_add (admissible_growth.log_of_nat_bounded (by fun_prop))
      (admissible_growth.real_mul (by fun_prop) (admissible_growth.real_add (by fun_prop) (admissible_growth.real_mul (by fun_prop) (admissible_growth.log_of_nat_bounded (by fun_prop))))),
    fun N₀ N m r hN hm => ?_⟩
  obtain ⟨A, e₁, hA, hinf⟩ := pi N₀ (m * 2) (by omega)
  set k : ℕ := N₀ ^ 2 * m + 1 with hk
  refine ⟨Real.log r.factorial + r * (A + k * Real.log N₀.factorial), by rw [e₁], ?_⟩
  clear e₁
  rintro F K _ _ _ _ _ _ n P X s b V hP hr ⟨r₀, f₀, Z, i₀, s₀, hV⟩ E _ _ _ C j hj log_height_rational_bound r₁ f γ γ' hf
  obtain rfl : r = r₀ := by rw [← hr, ← s₀, finrank_span_eq_card i₀, Fintype.card_fin]
  obtain rfl : r = r₁ := by rw [← hr, ← hf.basis.2, finrank_span_eq_card hf.basis.1, Fintype.card_fin]
  have hmem : ∀ i, f i ∈ X.R m 0 := fun i => hf.basis.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have m₀ : ∀ i, f₀ i ∈ X.R m 0 := fun i => s₀ ▸ Submodule.subset_span ⟨i, rfl⟩
  have hsum : ∀ a : Fin r → dual_algebraic_closure_Q, ∑ i, a i • f i ∈ X.R m 0 := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i)
  choose M hM using fun i => (Submodule.mem_span_range_iff_exists_fun dual_algebraic_closure_Q).1 (s₀ ▸ hmem i)
  set D := (Matrix.of M).det with h_sigma_eval_sub
  have hD : D ≠ 0 := fun e => by
    obtain ⟨a, h0, ha⟩ := Matrix.exists_vecMul_eq_zero_iff.2 e
    refine h0 (funext (Fintype.linearIndependent_iff.1 hf.basis.1 a ?_))
    simp only [← hM, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Finset.sum_smul, show ∑ i, a i * M i l = 0 from congrFun ha l, zero_smul]
  have pd : ∀ (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (Q : Fin r → valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K), (∀ j, (Q j).upper_tail_sup 0 X.x) →
      local_weight_scheme_height_bounds v X b m f Q = v D * local_weight_scheme_height_bounds v X b m f₀ Q := fun v Q hQ => by
    rw [← linear_map_determinant_scaling c ch.eq hP.branch v hm m₀ _ hQ]
    exact congrArg (local_weight_scheme_height_bounds v X b m · Q) (funext fun i => (hM i).symm)
  obtain ⟨Z', hZ'⟩ := gb N₀ N m K X s b hP.branch hP.le hN hm r f₀ i₀ m₀
  obtain ⟨E', _, _, _, hE, morphism_evaluation_at_points⟩ := (pl.plain E).2.1 (insert D (Z ∪ Z'))
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨B⟩ := pl.below E E' T hE
  obtain ⟨g1, g2⟩ := hZ' E' fun a ha => morphism_evaluation_at_points a (by simp [ha])
  have gp : ∀ (v : AbsoluteValue E' ℝ) (v' : AbsoluteValue dual_algebraic_closure_Q ℝ), (∀ a, v' (up a) = v a) →
      0 < sup_weighted_function_def v' X b N m f₀ := fun v v' h => by
    obtain ⟨δ, hδ⟩ := g2 v
    exact pos_of_mul_pos_right (one_pos.trans_eq (hδ v' h).1.symm) (v.nonneg _)
  have choice_I2_lower_bound : ∀ v, Real.log (B.inf v (γ (B.inf v)).det) ≤ Real.log r.factorial + r * A - Real.log (T.inf v D) +
      -Real.log (sup_weighted_function_def (T.inf v) X b N m f₀) := by
    intro v
    obtain ⟨σ, hσ⟩ := hT.inf v
    have h := fun Q hQ => (dl K X s b hP.branch (T.inf v) m r f (Matrix.of fun i j => up (γ (B.inf v) i j)) (Real.exp A)
      hm (Real.exp_pos _).le hmem ?_ Q hQ).1
    · have hp := InfinitePlace.pos_iff (w := B.inf v).2 (hf.inf (B.inf v)).1
      have h' := pairwise_smul_image hp ((T.inf v).pos hD) (gp v.1 _ (T.inf_eq v)) (bounded_implies_special_bound (by positivity) (by positivity)
        fun Q hQ => (h Q hQ).trans_eq' (by rw [det_commutes_with_embedding, B.inf_eq, pd _ Q hQ, mul_assoc]))
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at h'
    intro i y hy ρ hρ hb
    simp only [Matrix.of_apply]
    set φ := ∑ j, up (γ (B.inf v) i j) • f j with hφ
    have h1 : φ ∈ Set.range j := by
      choose g hg using hf.mem
      refine ⟨∑ l, algebraMap E _ (γ (B.inf v) i l) * g l, ?_⟩
      simp only [map_sum, map_mul, hj.1, hg, hφ, Algebra.smul_def]
    have h2 := (fn E K C j hj F n P X σ m log_height_rational_bound hP.rat φ h1
      ((hf.inf _).2 i σ fun a => by rw [← hσ, B.inf_eq])).2 hm
    have h3 := hinf F K n P X X s b σ hP _ ((ch.form K X).2.1 m 2 φ (hsum _)) h2 y hy ρ hρ fun l => hσ _ ▸ hb l
    have h4 : y.upper_tail_sup 0 φ := (ch.eq K X s b hP.branch m φ (hsum _) y hy fun ⟨l, hl⟩ => by
      have := hb l
      rw [hl, sub_self, map_zero] at this
      exact absurd hρ this.not_gt).1
    rw [X.hD, one_pow, mul_one, sq, y.valuation_val_mul c.valuation_log_index_multiplicative_height_valuation_decompositio c.multiplicative_to_additive_valuation c.trivial_on_base c.val_residue_approx h4 h4, map_mul, norm_mul,
      ← hσ, pow_mul] at h3
    have h5 : 1 ≤ Real.exp A := Real.one_le_exp hA
    have reduction_coordinate_height_dichotomy : 0 ≤ T.inf v (y.val φ) * ρ ^ m := by positivity
    nlinarith
  have choice_alpha_exponential_bound : ∀ v, B.t v * Real.log (B.fin v (γ' (B.fin v)).det) ≤ -(r * k * Real.log (v (N₀.factorial : ℕ))) -
      Real.log (T.fin v D) + -Real.log (sup_weighted_function_def (T.fin v) X b N m f₀) := by
    intro v
    have h0 : 0 < T.fin v (N₀.factorial : ℕ) := (T.fin v).pos (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
    have frame_derivative_formula : T.fin v (N₀.factorial : ℕ) = v (N₀.factorial : ℕ) := by
      rw [← T.finite_homogeneous_polynomial_vanishing, up, map_natCast (algebraMap E' dual_algebraic_closure_Q)]
    obtain ⟨v', h1, h2⟩ := pl.root E (T.fin v) (B.fin v) ⟨hT.fin v, B.t v, one_pos.trans_le (B.pos v), B.finite_homogeneous_polynomial_vanishing v⟩
    have h := fun Q hQ => (dl K X s b hP.branch (T.fin v) m r f (Matrix.of fun i j => up (γ' (B.fin v) i j))
      (T.fin v (N₀.factorial : ℕ) ^ k)⁻¹ hm (by positivity) hmem ?_ Q hQ).2 (hT.fin v)
    · have hp := FinitePlace.pos_iff (w := B.fin v).2 (hf.fin (B.fin v)).1
      have h' := pairwise_smul_image (Real.rpow_pos_of_pos hp (B.t v)) ((T.fin v).pos hD) (gp v.1 _ (T.finite_homogeneous_polynomial_vanishing v))
        (bounded_implies_special_bound (by positivity) (by positivity)
          fun Q hQ => (h Q hQ).trans_eq' (by rw [det_commutes_with_embedding, B.finite_homogeneous_polynomial_vanishing, pd _ Q hQ, mul_assoc]))
      rwa [Real.log_rpow hp, Real.log_pow, Real.log_inv, Real.log_pow, frame_derivative_formula, mul_neg, ← mul_assoc] at h'
    intro i y hy ρ hρ hb
    have h3 := ch.fin K X s b hP.branch (T.fin v) N₀ m (hT.fin v) (le_self_add.trans hP.le) _
      (hsum fun l => up (γ' (B.fin v) i l)) (fun V hV => by
        obtain ⟨a, ha, u, -, hu⟩ := (hf.fin _).2 i v' V h1 fun a => (hV a).trans (h2 a).symm
        exact ⟨a, ha, u, hu⟩) y hy ρ hρ hb
    rw [← one_div, le_div_iff₀' (by positivity)]
    exact h3
  obtain ⟨D', hD'⟩ := morphism_evaluation_at_points D (Finset.mem_insert_self _ _)
  have s1 := (pl.sum E' T Unit (fun _ => D) fun _ => ⟨D', hD'⟩).1 fun e => hD (congrFun e ())
  simp only [ciSup_const] at s1
  have s1' : 0 ≤ finrank ℚ E' * log_height_with_one fun _ : Unit => D := by
    rw [← hD', ← pl.rel E' Unit fun _ => D']
    exact Height.logHeight_nonneg _
  have s2 : (Function.support fun v => -Real.log (sup_weighted_function_def (T.fin v) X b N m f₀)).Finite :=
    (g1 T).subset fun l hl e => hl (by simp only [e, Real.log_one, neg_zero])
  have main_theorem_chain_2_main_implication_chains := (pl.plain E').2.2.2.2 _ N₀.factorial_ne_zero
  have u1 : (Function.support fun l : FinitePlace E => Real.log (l (γ' l).det)).Finite :=
    hf.unit.subset fun l hl e => hl (by simp only [e, Real.log_one])
  have primrec_snd_unpair : (Function.support fun v => B.t v * Real.log (B.fin v (γ' (B.fin v)).det)).Finite :=
    (u1.biUnion fun l _ => B.fibre l).subset fun v frame_derivative_formula =>
      Set.mem_biUnion (x := B.fin v) (right_ne_zero_of_mul frame_derivative_formula) rfl
  obtain ⟨S, hS⟩ := (((primrec_snd_unpair.union s1.1).union main_theorem_chain_2_main_implication_chains.1).union s2).exists_finset_coe
  have e1 := B.place_bound_2 fun l => Real.log (l (γ l).det)
  have e2 := B.place_sum_scaling_by_degree _ u1
  have eval_one_neg_three_sum_twelve := s1.2
  have eval_one_plus_three_sum_twelve := main_theorem_chain_2_main_implication_chains.2
  have eval_zero_neg_poly_eq_t_minus_three_sq := hV E' T fun a ha => morphism_evaluation_at_points a (by simp [ha])
  rw [finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inl (Or.inl h)))] at e2
  rw [Ext.sum_phi, finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inl (Or.inr h)))] at eval_one_neg_three_sum_twelve
  rw [finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inr h))] at eval_one_plus_three_sum_twelve
  rw [Ext.sum_phi, finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inr h)] at eval_zero_neg_poly_eq_t_minus_three_sq
  have aeval_ring_hom_transcendence_composite_result := Finset.sum_le_sum (s := Finset.univ) fun v _ => mul_le_mul_of_nonneg_left (choice_I2_lower_bound v) (Nat.cast_nonneg v.mult)
  have j_cusp_form_discriminant_decay := Finset.sum_le_sum (s := S) fun v _ => choice_alpha_exponential_bound v
  have commutator_prop_imp : ∑ v : InfinitePlace E', (v.mult : ℝ) = finrank ℚ E' := by exact_mod_cast InfinitePlace.sum_mult_eq
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, commutator_prop_imp] at aeval_ring_hom_transcendence_composite_result
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, eval_one_plus_three_sum_twelve] at j_cusp_form_discriminant_decay
  have p1 : (0 : ℝ) < finrank ℚ E' := Nat.cast_pos.2 finrank_pos
  refine le_of_mul_le_mul_left ?_ p1
  rw [main_approximation_theorem.atom_2, mul_add, ← e1, ← e2, ← mul_add, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  linarith

theorem scaled_volume_membership_bound_diophantine_approximation_and_volume_bounds (G : diophantine_approximation_main_3.cone_hypotheses) (sp : ultraproduct_transfer_framework.entropy_admissibility) (pi : frame_polynomial_height_bound) (lo : extension_matrix_bound) : scaled_volume_membership_bound_main_arithmetic_geometry_results := by
  have gb := argmin_valuation_identity G.def_X G.frame_extension.eq (reduction_valuation_ring_properties G.def_X G.val) main_result_valuation_matrix_supremum_identity
  have membership_predicate_from_set_family := scheme_height_iso G.scheme_data_property
  have drop_prefix_x := transcendental_frame_coefficient G.def_X G.place G.scheme_data_property G.trans_derivation G.is_galois_extension_galois_ring_of_integers G.frame_membership G.frame_span_basis G.lie_algebra_derivation G.transcendental_derivative_prop membership_predicate_from_set_family
  have ex := multi_implication_chain_to_slice_extension_bound G.scheme_data_property G.place
  obtain ⟨c₁, t₁, lo⟩ := lo
  obtain ⟨c₂, t₂, fl⟩ := diophantine_approximation_bound_diophantine_approximation_and_volume_bounds G (scheme_chain_to_evaluation_criterion G.def_X G.scheme_data_property G.trans_derivation G.frame_integral_criterion_2 membership_predicate_from_set_family) gb pi
  obtain ⟨r₀, t₀, e₀⟩ : ∃ r₀ : ℕ × ℕ → ℕ, admissible_growth r₀ ∧ ∀ w g, r₀ (w, g) = if w = 1 then g else dim g w :=
    ⟨fun p => if p.1 = 1 then p.2 else dim p.2 p.1, admissible_growth.weight_dominate (g := fun p => p.2 + dim p.2 p.1)
      (by unfold dim; fun_prop) fun p => by split_ifs <;> omega, fun _ _ => rfl⟩
  refine ⟨fun p => max (c₁ (p.1, p.2.1, p.2.2.1, r₀ (p.2.2.1, p.2.2.2.1), p.2.2.2.2))
    (c₂ (p.1, p.2.2.1, r₀ (p.2.2.1, p.2.2.2.1))), by fun_prop, fun N₀ N w g ε hε hN hw hg => ?_⟩
  obtain ⟨A, e₁, hA⟩ := lo N₀ N w (if w = 1 then g else dim g w) ε hε hN hw
  obtain ⟨A', e₂, hA'⟩ := fl N₀ N w
    (if w = 1 then g else dim g w) hN hw
  refine ⟨max A A', by rw [e₁, e₂, ← e₀], fun F K _ _ _ _ _ _ C j hj n P X s b V hgen log_height_rational_bound hP hV => ?_⟩
  clear e₁ e₂
  have hr : finrank dual_algebraic_closure_Q (X.R w 0) = if w = 1 then g else dim g w := by
    subst hgen
    split_ifs with h
    exacts [(sp.dim dual_algebraic_closure_Q K X w hg).2.1 h, (sp.dim dual_algebraic_closure_Q K X w hg).2.2 (by omega)]
  have mul : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E], (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F :=
    fun E _ _ _ => by exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm.trans (mul_comm _ _)
  refine ⟨fun E _ _ _ C' p hp => ?_, fun h hh => ?_⟩
  · have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
    let φ : E →ₐ[F] dual_algebraic_closure_Q := IsAlgClosed.lift
    let _ : Algebra E dual_algebraic_closure_Q := φ.toRingHom.toAlgebra
    obtain ⟨j', hj', w_exists⟩ := ex F K C j hj n P log_height_rational_bound E C' p (fun a => φ.commutes a) hp
    have hF : ∀ y, P.is_fixed F y → y ∈ Set.range j' := fun y hy => (w_exists y).1 fun γ _ => hy γ fun a => γ.commutes a
    refine (drop_prefix_x E K C' j' hj' X w _ (hF _ hP.rat) hw).2 fun r f γ γ' hf =>
      (hA' F K n P X s b V hP hr hV E C' j' hj' hF r f γ γ' hf).trans ?_
    rw [← mul_assoc, ← mul E]
    exact mul_le_mul_of_nonneg_left (by linarith [le_max_right A A']) (Nat.cast_nonneg _)
  obtain ⟨r, f, Z, hf, h_deformation, hV⟩ := hV
  obtain rfl : r = if w = 1 then g else dim g w := by rw [← hr, ← h_deformation, finrank_span_eq_card hf, Fintype.card_fin]
  obtain ⟨Z', hZ'⟩ := hA F K n P X s b f hP hf h_deformation
  obtain ⟨E, _, _, _, hFE, h_pow_le_e⟩ := (G.place.plain F).2.1 (Z ∪ Z')
  obtain ⟨T, -⟩ := G.place.ext E
  obtain ⟨γ, γ', h_gamma_bound_9, ideal_restriction_norm_bound⟩ := hZ' E hFE (fun a ha => h_pow_le_e a (by simp [ha])) T
  let _ : Algebra F E := (field_lift_compat.pair_shift hFE).toAlgebra
  obtain ⟨⟨C', p, hp⟩, -⟩ := G.change F E C
  obtain ⟨j', hj', w_exists⟩ := ex F K C j hj n P log_height_rational_bound E C' p (field_lift_compat.lift_up_compat hFE) hp
  rw [show {y | P.is_fixed E y} = Set.range j' from Set.ext w_exists] at h_gamma_bound_9
  have hle := (drop_prefix_x E K C' j' hj' X w _ ((w_exists _).1 fun γ _ => hP.rat γ fun a => γ.commutes a) hw).1 (hh E C' p hp)
    _ f γ γ' h_gamma_bound_9
  have hm := mul_le_mul_of_nonneg_left (le_max_left A A') (Nat.cast_nonneg (α := ℝ) (finrank ℚ E))
  rw [hV E T fun a ha => h_pow_le_e a (by simp [ha])] at ideal_restriction_norm_bound
  rw [mul E] at ideal_restriction_norm_bound hm
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < finrank F E by exact_mod_cast Module.finrank_pos)
  linarith

end bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results.sieve_data_structure_sieve_approximation_bounds_3

namespace bounded_height_framework.algebraic_independence_bounding

open scheme_height_bounds scheme_height_bounds.diophantine_approximation_main_3

theorem implication_chain_n_holds : five_hypothesis_implication_chain_n := main_arithmetic_geometry_results.sieve_data_structure_sieve_approximation_bounds_3.scaled_volume_membership_bound_diophantine_approximation_and_volume_bounds

end bounded_height_framework.algebraic_independence_bounding
