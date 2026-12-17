import Proofs.diophantine_valuation_frame
import Proofs.laurent_series_valuation_3

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures main_approximation_theorem
open scoped Classical

namespace frame_determinant_log_bound

variable {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] {X : Frame dual_algebraic_closure_Q K} {s : ℕ} {b : Fin s → dual_algebraic_closure_Q}

def tail_span (X : Frame dual_algebraic_closure_Q K) (b : Fin s → dual_algebraic_closure_Q) (Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) (v : AbsoluteValue dual_algebraic_closure_Q ℝ) : ℝ :=
  Real.log (max 1 (⨆ l, v (Q.val X.x - b l)⁻¹))

theorem of_target (hs : 2 ≤ s) (Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) (h : Q.val X.x ∉ Set.range b) (v : AbsoluteValue dual_algebraic_closure_Q ℝ) :
    0 < ⨅ l, v (Q.val X.x - b l) ∧ -tail_span X b Q v ≤ Real.log (⨅ l, v (Q.val X.x - b l)) := by
  have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  obtain ⟨l, hl⟩ := exists_eq_ciInf_of_finite (f := fun l => v (Q.val X.x - b l))
  have h0 : 0 < v (Q.val X.x - b l) := v.pos (sub_ne_zero.2 fun e => h ⟨l, e.symm⟩)
  rw [← hl]
  refine ⟨h0, ?_⟩
  rw [neg_le, ← Real.log_inv, ← map_inv₀]
  refine Real.log_le_log (by rw [map_inv₀]; positivity) (le_max_of_le_right ?_)
  exact le_ciSup (f := fun l => v (Q.val X.x - b l)⁻¹) (Finite.bddAbove_range _) l

theorem pairwise_smul_image (hs : 2 ≤ s) {r m : ℕ} (f : Fin r → K) (Q : Fin r → valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) (h : ∀ j, (Q j).val X.x ∉ Set.range b)
    (hD : (Matrix.of fun i j => (Q j).val (f i)).det ≠ 0) (v : AbsoluteValue dual_algebraic_closure_Q ℝ) {a c : ℝ} (ha : 0 < a)
    (hc : a * local_weight_scheme_height_bounds v X b m f Q ≤ c) : Real.log a ≤ Real.log c -
      Real.log (v (Matrix.of fun i j => (Q j).val (f i)).det) + m * ∑ j, tail_span X b (Q j) v := by
  have h1 := fun j => of_target hs (Q j) (h j) v
  have h2 : 0 < ∏ j, (⨅ l, v ((Q j).val X.x - b l)) ^ m := Finset.prod_pos fun j _ => pow_pos (h1 j).1 m
  have h3 := Real.log_le_log (mul_pos ha (mul_pos (v.pos hD) h2)) hc
  rw [Real.log_mul ha.ne' (mul_pos (v.pos hD) h2).ne', Real.log_mul (v.pos hD).ne' h2.ne',
    Real.log_prod fun j _ => (pow_pos (h1 j).1 m).ne'] at h3
  have h4 : ∑ j, -(m * tail_span X b (Q j) v) ≤ ∑ j, Real.log ((⨅ l, v ((Q j).val X.x - b l)) ^ m) :=
    Finset.sum_le_sum fun j _ => by
      rw [Real.log_pow, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (h1 j).2 m.cast_nonneg
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at h4
  linarith

theorem det_commutes_with_embedding {E : Type} [Field E] [Algebra E dual_algebraic_closure_Q] {r : ℕ} (γ : Matrix (Fin r) (Fin r) E) :
    (Matrix.of fun i j => up (γ i j)).det = up γ.det := ((algebraMap E dual_algebraic_closure_Q).map_det γ).symm

end frame_determinant_log_bound

open frame_determinant_log_bound

theorem prop_chain_to_diophantine_approximation_main_8_7 : prop_chain_to_height_implication_chain := by
  intro c pl ch dl full_step_window_sub fn F K _ _ _ _ _ _ n P X s N₀ m b hP hm
  obtain ⟨A, hA, hinf⟩ := ch.inf N₀ (m * 2) (by omega)
  obtain ⟨hfin, hQ⟩ := full_step_window_sub N₀ (m * N₀ ^ 2 + N₀) m K X s b hP.branch hP.le le_rfl hm
  obtain ⟨H, hH⟩ := (hfin.image fun Q => ht fun l => (Q.val X.x - b l)⁻¹).bddAbove
  have hs := hP.branch.two
  set k : ℕ := N₀ ^ 2 * m + 1 with hk
  refine ⟨Real.log (finrank dual_algebraic_closure_Q (X.R m 0)).factorial + finrank dual_algebraic_closure_Q (X.R m 0) *
    (A + k * Real.log N₀.factorial + m * H), ?_⟩
  intro E _ _ _ C j hj log_height_rational_bound r f γ γ' hf
  have hr : finrank dual_algebraic_closure_Q (X.R m 0) = r := by
    rw [← hf.basis.2, finrank_span_eq_card hf.basis.1, Fintype.card_fin]
  rw [hr]
  have hmem : ∀ i, f i ∈ X.R m 0 := fun i => hf.basis.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have hsum : ∀ a : Fin r → dual_algebraic_closure_Q, ∑ i, a i • f i ∈ X.R m 0 := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i)
  obtain ⟨Q, hQ, hD⟩ := hQ r f hf.basis.1 hmem
  set D := (Matrix.of fun i j => (Q j).val (f i)).det with h_sigma_eval_sub
  obtain ⟨E', _, _, _, hE, morphism_evaluation_at_points⟩ := (pl.plain E).2.1
    (insert D (Finset.univ.image fun x : Fin r × Fin s => ((Q x.1).val X.x - b x.2)⁻¹))
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨B⟩ := pl.below E E' T hE
  have independent_on_Z : ∀ j, (Q j).upper_tail_sup 0 X.x := fun j => (hQ j).1.1
  have choice_I2_lower_bound : ∀ v, Real.log (B.inf v (γ (B.inf v)).det) ≤ Real.log r.factorial + r * A - Real.log (T.inf v D) +
      m * ∑ j, tail_span X b (Q j) (T.inf v) := by
    intro v
    obtain ⟨σ, hσ⟩ := hT.inf v
    have h := (dl K X s b hP.branch (T.inf v) m r f (Matrix.of fun i j => up (γ (B.inf v) i j)) (Real.exp A) hm
      (Real.exp_pos _).le hmem ?_ Q independent_on_Z).1
    · rw [det_commutes_with_embedding, B.inf_eq] at h
      have h' := pairwise_smul_image hs f Q (fun j => (hQ j).2) hD _ (InfinitePlace.pos_iff.2 (hf.inf _).1) h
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
      Real.log (T.fin v D) + m * ∑ j, tail_span X b (Q j) (T.fin v) := by
    intro v
    have h0 : 0 < T.fin v (N₀.factorial : ℕ) := (T.fin v).pos (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
    have frame_derivative_formula : T.fin v (N₀.factorial : ℕ) = v (N₀.factorial : ℕ) := by
      rw [← T.finite_homogeneous_polynomial_vanishing, up, map_natCast (algebraMap E' dual_algebraic_closure_Q)]
    obtain ⟨v', h1, h2⟩ := pl.root E (T.fin v) (B.fin v) ⟨hT.fin v, B.t v, one_pos.trans_le (B.pos v), B.finite_homogeneous_polynomial_vanishing v⟩
    have h := (dl K X s b hP.branch (T.fin v) m r f (Matrix.of fun i j => up (γ' (B.fin v) i j))
      (T.fin v (N₀.factorial : ℕ) ^ k)⁻¹ hm (by positivity) hmem ?_ Q independent_on_Z).2 (hT.fin v)
    · rw [det_commutes_with_embedding, B.finite_homogeneous_polynomial_vanishing] at h
      have hp := FinitePlace.pos_iff (w := B.fin v).2 (hf.fin (B.fin v)).1
      have h' := pairwise_smul_image hs f Q (fun j => (hQ j).2) hD _ (Real.rpow_pos_of_pos hp _) h
      rwa [Real.log_rpow hp, Real.log_pow, Real.log_inv, Real.log_pow, frame_derivative_formula, mul_neg, ← mul_assoc] at h'
    intro i y hy ρ hρ hb
    have h3 := ch.fin K X s b hP.branch (T.fin v) N₀ m (hT.fin v) (le_self_add.trans hP.le) _
      (hsum fun l => up (γ' (B.fin v) i l)) (fun V hV => by
        obtain ⟨a, ha, u, -, hu⟩ := (hf.fin _).2 i v' V h1 fun a => (hV a).trans (h2 a).symm
        exact ⟨a, ha, u, hu⟩) y hy ρ hρ hb
    rw [← one_div, le_div_iff₀' (by positivity)]
    exact h3
  obtain ⟨D', hD'⟩ := morphism_evaluation_at_points D (Finset.mem_insert_self _ _)
  have hD0 : D' ≠ 0 := fun e => hD (by rw [← hD', e, up, map_zero])
  have s1 := (pl.sum E' T Unit (fun _ => D) fun _ => ⟨D', hD'⟩).1 fun e => hD (congrFun e ())
  simp only [ciSup_const] at s1
  have s1' : 0 ≤ finrank ℚ E' * log_height_with_one fun _ : Unit => D := by
    rw [← hD', ← pl.rel E' Unit fun _ => D']
    exact Height.logHeight_nonneg _
  have s2 := fun j => (pl.sum E' T _ (fun l => ((Q j).val X.x - b l)⁻¹) fun l =>
    morphism_evaluation_at_points _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(j, l), Finset.mem_univ _, rfl⟩))).2
  have main_theorem_chain_2_main_implication_chains := (pl.plain E').2.2.2.2 _ N₀.factorial_ne_zero
  have u1 : (Function.support fun l : FinitePlace E => Real.log (l (γ' l).det)).Finite :=
    hf.unit.subset fun l hl e => hl (by simp only [e, Real.log_one])
  have primrec_snd_unpair : (Function.support fun v => B.t v * Real.log (B.fin v (γ' (B.fin v)).det)).Finite :=
    (u1.biUnion fun l _ => B.fibre l).subset fun v frame_derivative_formula =>
      Set.mem_biUnion (x := B.fin v) (right_ne_zero_of_mul frame_derivative_formula) rfl
  obtain ⟨S, hS⟩ := (((primrec_snd_unpair.union s1.1).union main_theorem_chain_2_main_implication_chains.1).union (Set.finite_iUnion fun j => (s2 j).1)).exists_finset_coe
  have e1 := B.place_bound_2 fun l => Real.log (l (γ l).det)
  have e2 := B.place_sum_scaling_by_degree _ u1
  have eval_one_neg_three_sum_twelve := s1.2
  have eval_one_plus_three_sum_twelve := main_theorem_chain_2_main_implication_chains.2
  have eval_zero_neg_poly_eq_t_minus_three_sq : ∀ j, ∑ v, v.mult * tail_span X b (Q j) (T.inf v) + ∑ v ∈ S, tail_span X b (Q j) (T.fin v) ≤ finrank ℚ E' * H := by
    intro j
    have := (s2 j).2
    rw [Ext.sum_phi, finsum_eq_sum_of_support_subset (s := S) _
      (hS ▸ fun _ h => Or.inr (Set.mem_iUnion.2 ⟨j, h⟩))] at this
    exact this.trans_le (mul_le_mul_of_nonneg_left (hH ⟨Q j, (hQ j).1, rfl⟩) (Nat.cast_nonneg _))
  rw [finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inl (Or.inl h)))] at e2
  rw [Ext.sum_phi, finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inl (Or.inr h)))] at eval_one_neg_three_sum_twelve
  rw [finsum_eq_sum_of_support_subset (s := S) _ (hS ▸ fun _ h => Or.inl (Or.inr h))] at eval_one_plus_three_sum_twelve
  have aeval_ring_hom_transcendence_composite_result := Finset.sum_le_sum (s := Finset.univ) fun v _ => mul_le_mul_of_nonneg_left (choice_I2_lower_bound v) (Nat.cast_nonneg v.mult)
  have j_cusp_form_discriminant_decay := Finset.sum_le_sum (s := S) fun v _ => choice_alpha_exponential_bound v
  have h_main_implication := Finset.sum_le_sum (s := Finset.univ) fun j _ => eval_zero_neg_poly_eq_t_minus_three_sq j
  have commutator_prop_imp : ∑ v : InfinitePlace E', (v.mult : ℝ) = finrank ℚ E' := by exact_mod_cast InfinitePlace.sum_mult_eq
  have h_exponential_bound : ∑ v : InfinitePlace E', (v.mult : ℝ) * (m * ∑ j, tail_span X b (Q j) (T.inf v)) =
      m * ∑ j, ∑ v : InfinitePlace E', v.mult * tail_span X b (Q j) (T.inf v) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum]; ring
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, commutator_prop_imp, h_exponential_bound] at aeval_ring_hom_transcendence_composite_result
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, eval_one_plus_three_sum_twelve] at j_cusp_form_discriminant_decay
  rw [Finset.sum_comm] at j_cusp_form_discriminant_decay
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_main_implication
  have h_mul_le_16 := mul_le_mul_of_nonneg_left h_main_implication (Nat.cast_nonneg (α := ℝ) m)
  have p1 : (0 : ℝ) < finrank ℚ E' := Nat.cast_pos.2 finrank_pos
  refine le_of_mul_le_mul_left ?_ p1
  rw [main_approximation_theorem.atom_2, mul_add, ← e1, ← e2, ← mul_add, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  nlinarith

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
