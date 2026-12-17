module
public import Proofs.germ_derivations_valuation
public import Proofs.mv_poly_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (MainHypothesis mv_polynomial_l1_norm_polynomial_l1_norm_height)

namespace transcendence_basis_derivations

variable {K : Type} [Field K]

section Simple

variable {R : Type} [CommRing R] [Algebra R K]

def mv_to_poly_equiv {β : Type} (y : β → K) (P : MvPolynomial (Option β) R) : Polynomial K :=
  (optionEquivLeft R β P).map (aeval y : MvPolynomial β R →ₐ[R] K).toRingHom

theorem eval_option_poly_eval_eq {β : Type} (y : β → K) (x : K) (P : MvPolynomial (Option β) R) :
    (mv_to_poly_equiv y P).eval x = aeval (fun o : Option β => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mv_to_poly_equiv]
  | add p q hp hq => simp_all [mv_to_poly_equiv]
  | mul_X p n hp => cases n <;> simp_all [mv_to_poly_equiv]

theorem equiv_pderiv_inr_none {β : Type} (y : β → K) (P : MvPolynomial (Option β) R) :
    mv_to_poly_equiv y (pderiv none P) = (mv_to_poly_equiv y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mv_to_poly_equiv]
  | add p q hp hq => simp_all [mv_to_poly_equiv]
  | mul_X p n hp => cases n <;> simp_all [mv_to_poly_equiv, Derivation.leibniz] <;> ring

theorem iterated_partial_deriv_nonvanishing [CharZero K] {β : Type} (y : β → K) (hinj : Function.Injective (aeval y : MvPolynomial β R →ₐ[R] K))
    {x : K} {P : MvPolynomial (Option β) R} (hP : P ≠ 0) (hPx : aeval (fun o : Option β => o.elim x y) P = 0) :
    ∃ m, 0 < m ∧ m ≤ P.totalDegree ∧ aeval (fun o : Option β => o.elim x y) ((pderiv none)^[m - 1] P) = 0 ∧
      aeval (fun o : Option β => o.elim x y) ((pderiv none)^[m] P) ≠ 0 := by
  set q := mv_to_poly_equiv y P with hq
  have zero_character_bounded_denominator : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr hP)
  have bounded_integral_power_and_root : q.IsRoot x := by rw [Polynomial.IsRoot, hq, eval_option_poly_eval_eq]; exact hPx
  set m := q.rootMultiplicity x with h_m_def
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos zero_character_bounded_denominator).mpr bounded_integral_power_and_root
  have kernel_nonzero : (Polynomial.derivative^[m] q).eval x ≠ 0 := by
    rw [h_m_def, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x zero_character_bounded_denominator)
  have filter_eval_clear_denominator : m ≤ P.totalDegree := by
    have total_coeff_degree : m ≤ q.natDegree := by
      by_contra h
      exact kernel_nonzero (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine total_coeff_degree.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact degreeOf_le_totalDegree P none
  have tower_growth_result : ∀ k, mv_to_poly_equiv y ((pderiv none)^[k] P) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', equiv_pderiv_inr_none, ih]
  refine ⟨m, hm, filter_eval_clear_denominator, ?_, ?_⟩
  · rw [← eval_option_poly_eval_eq, tower_growth_result]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · rw [← eval_option_poly_eval_eq, tower_growth_result]
    exact kernel_nonzero

theorem valuation_commutes_with_aeval_algebraic_independence_derivations_2 {F : Type} [Field F] (z : pointed_stalk_hom K F) {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A)
    (p : MvPolynomial ι ℤ) : z.val (aeval w p) = aeval (fun i => z.val (w i)) p := by
  let w' : ι → z.A := fun i => ⟨w i, hw i⟩
  have h1 : aeval w p = (aeval w' p : z.A) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp, w']
  have complex_sign_to_zmod2 : ∀ u : z.A, z.val u = z.φ u := fun u => by simp [pointed_stalk_hom.val, u.2]
  have h3 : z.φ (aeval w' p) = aeval (fun i => z.φ (w' i)) p := by
    simpa using AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℤ) w' z.φ.toIntAlgHom) p
  rw [h1, complex_sign_to_zmod2, h3]
  exact congrArg (fun v => aeval v p) (funext fun i => (complex_sign_to_zmod2 (w' i)).symm)

end Simple

variable [CharZero K]

theorem transcendence_basis_bot_intermediate_field {ι : Type} {v : ι → K} (frame_derivative_formula : IsTranscendenceBasis ℚ v) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) v :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).mp frame_derivative_formula

theorem exists_map_global (h_dual_derivations : dual_derivations_exist_diophantine_approximation_framework_2) {s : ℕ} {T : Fin s → K} (hT : IsTranscendenceBasis ℚ T) {ι : Type} [DecidableEq ι]
    {y : ι → K} (hy : AlgebraicIndependent ℚ y) (b : ι) :
    ∃ d : Derivation ℚ K K, ∀ c, d (y c) = if c = b then 1 else 0 := by
  classical
  obtain ⟨t, specialization_transfer_preservation_polynomial_evaluation_and_n, ht⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range y) hy.to_subtype_range
  obtain ⟨e⟩ := Cardinal.eq.1 (ht.cardinalMk_eq hT)
  obtain ⟨D, -, h_d_in_adjoin⟩ := h_dual_derivations K ⊥ s _ (transcendence_basis_bot_intermediate_field (ht.comp_equiv e.symm))
  refine ⟨D (e ⟨y b, specialization_transfer_preservation_polynomial_evaluation_and_n ⟨b, rfl⟩⟩), fun c => ?_⟩
  have h := h_d_in_adjoin (e ⟨y b, specialization_transfer_preservation_polynomial_evaluation_and_n ⟨b, rfl⟩⟩) (e ⟨y c, specialization_transfer_preservation_polynomial_evaluation_and_n ⟨c, rfl⟩⟩)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at h
  rw [h]
  by_cases hcb : c = b
  · subst hcb; simp
  · have hbc : e ⟨y b, specialization_transfer_preservation_polynomial_evaluation_and_n ⟨b, rfl⟩⟩ ≠ e ⟨y c, specialization_transfer_preservation_polynomial_evaluation_and_n ⟨c, rfl⟩⟩ := fun hbc =>
      hcb (hy.injective (congrArg Subtype.val (e.injective hbc))).symm
    simp [hbc, hcb]

theorem char_poly_eval_bound {s : ℕ} {T : Fin s → K} (hT : IsTranscendenceBasis ℚ T) {β : Type} [Fintype β]
    {y : β → K} (hy : AlgebraicIndependent ℚ y) : Fintype.card β ≤ s := by
  have h := hy.cardinalMk_le_trdeg
  rw [← hT.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_fin] at h
  exact_mod_cast h

theorem derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations {ι : Type} [Fintype ι] [DecidableEq ι] (D : Derivation ℚ K K) (x : ι → K)
    (p : MvPolynomial ι ℚ) : D (aeval x p) = ∑ l, aeval x (pderiv l p) * D (x l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using D.map_algebraMap a
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, map_add, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]


theorem exists_algebraic_element_adjoin {ι : Type} [Fintype ι] (z : ι → K) (hz : ¬ AlgebraicIndependent ℚ z) :
    ∃ (S : Finset ι) (i₀ : ι), i₀ ∉ S ∧ AlgebraicIndepOn ℚ z S ∧ IsAlgebraic (Algebra.adjoin ℚ (z '' S)) (z i₀) := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun S : Finset ι => AlgebraicIndepOn ℚ z S) Finset.card
    ⟨∅, by simpa [AlgebraicIndepOn] using (algebraMap ℚ K).injective⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ S := by
    by_contra h
    push Not at h
    exact hz (hS.comp (fun i => ⟨i, h i⟩) fun i j hij => congrArg Subtype.val hij)
  refine ⟨S, i₀, hi₀, hS, ?_⟩
  by_contra pred_trace
  have h_algebraic_indep : AlgebraicIndepOn ℚ z (insert i₀ S : Finset ι) := by
    rw [Finset.coe_insert, AlgebraicIndepOn.insert_iff (by simpa using hi₀)]
    exact ⟨hS, pred_trace⟩
  have := hmax _ h_algebraic_indep
  rw [Finset.card_insert_of_notMem hi₀] at this
  omega

theorem size_monotone_inductive_step_arithmetic {n n' : ℕ} (h : n ≤ n') : size n ≤ size n' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem size_succ_succ_eq_pow4 (n : ℕ) : size (n + 2) = size n ^ 4 := by
  simp only [size, pow_add, ← pow_mul]
  norm_num

theorem property_monotone_in_b {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (hb : b ≤ b') (hP : MainHypothesis X b P) :
    MainHypothesis X b' P :=
  ⟨hP.1.trans hb, hP.2.trans (Nat.pow_le_pow_right hX hb)⟩

theorem iterated_derivative {X n k : ℕ} {σ : Type} (i : σ) {P : MvPolynomial σ ℤ} (hX : 2 ≤ X)
    (hP : MainHypothesis X (size n) P) (hk : k ≤ size n) : MainHypothesis X (size (n + 2)) ((pderiv i)^[k] P) := by
  rw [size_succ_succ_eq_pow4]
  set b := size n
  have tower_growth_result : ∀ j, ((pderiv i)^[j] P).totalDegree ≤ b ∧ mv_polynomial_l1_norm_polynomial_l1_norm_height ((pderiv i)^[j] P) ≤ b ^ j * X ^ b := by
    intro j
    induction j with
    | zero => exact ⟨hP.1, by simpa using hP.2⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.pderiv_total_degree_le_sub_one _ i).trans ih.1,
        (bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.l1_norm_and_coefficient_bounds.max_coeff_pderiv_le _ i).trans ?_⟩
      calc _ ≤ b * (b ^ j * X ^ b) := Nat.mul_le_mul ih.1 ih.2
        _ = b ^ (j + 1) * X ^ b := by ring
  have hb2 : 2 ≤ b := Nat.one_lt_two_pow (by positivity)
  have b_bound : b ≤ X ^ b := b.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b)
  have h_place_height_2 : 2 * b ≤ b * b := Nat.mul_le_mul_right b hb2
  have h_vanishing_lift_2 : b * b + b ≤ b ^ 4 := by
    have h4 : b ^ 4 = (b * b) * (b * b) := by ring
    have blocks_eq : 2 * (b * b) ≤ (b * b) * (b * b) := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨(tower_growth_result k).1.trans (by omega), (tower_growth_result k).2.trans ?_⟩
  calc b ^ k * X ^ b ≤ (X ^ b) ^ b * X ^ b :=
        Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left b_bound k).trans (Nat.pow_le_pow_right (by positivity) hk))
    _ = X ^ (b * b + b) := by rw [← pow_mul, ← pow_add]
    _ ≤ X ^ (b ^ 4) := Nat.pow_le_pow_right (by omega) h_vanishing_lift_2

end transcendence_basis_derivations

open transcendence_basis_derivations in
theorem main_theorem_height_bound_roth_theorem_3 : transcendence_basis_derivations := by
  intro h_dual_derivations h_intro_60 field_ext_intro F _ _ 𝒢 β _ y
  classical
  have hrep := (field_ext_intro F 𝒢 0 0 0).2.2.1
  refine ⟨⟨fun hy => ?_, fun h_linear_map_2 => ?_⟩, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg b
    have hgi : ∀ i, ∑ c, g c * 𝒢.D i (y c) = 0 := fun i => by simpa using congrFun hg i
    obtain ⟨d, hd⟩ := exists_map_global h_dual_derivations 𝒢.basis hy b
    have hdy : ∀ c, d (y c) = ∑ i, d (𝒢.T i) * 𝒢.D i (y c) := fun c => by
      conv_lhs => rw [hrep d]
      simp
    calc g b = ∑ c, g c * d (y c) := by simp [hd]
      _ = ∑ c, ∑ i, g c * (d (𝒢.T i) * 𝒢.D i (y c)) := by simp_rw [hdy, Finset.mul_sum]
      _ = ∑ i, d (𝒢.T i) * ∑ c, g c * 𝒢.D i (y c) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      _ = 0 := by simp [hgi]
  · by_contra not_indep_x
    obtain ⟨S, i₀, hi₀, hS, halg⟩ := exists_algebraic_element_adjoin y not_indep_x
    set Y_sum_component : S → 𝒢.K := fun s => y s
    set w : Option S → 𝒢.K := fun o => o.elim (y i₀) Y_sum_component
    have hnot : ¬ AlgebraicIndependent ℚ w := by
      change ¬ AlgebraicIndependent ℚ (fun o : Option S => o.elim (y i₀) Y_sum_component)
      rw [AlgebraicIndependent.option_iff_transcendental (x := Y_sum_component) hS (y i₀), Transcendental, not_not]
      have hr : Set.range Y_sum_component = y '' S := (Set.image_eq_range _ _).symm
      rw [hr]
      exact halg
    simp only [algebraicIndependent_iff, not_forall] at hnot
    obtain ⟨P, hPz, hP0⟩ := hnot
    obtain ⟨m, hm0, -, hQ, hQ'⟩ := iterated_partial_deriv_nonvanishing Y_sum_component (algebraicIndependent_iff_injective_aeval.mp hS) hP0 hPz
    set Q := (pderiv none)^[m - 1] P
    have h_pderiv_ne_zero : aeval w (pderiv none Q) ≠ 0 := by
      rw [← Function.iterate_succ_apply' (pderiv none), Nat.succ_eq_add_one, Nat.sub_add_cancel hm0]
      exact hQ'
    set f : Option S → β := fun o => o.elim i₀ Subtype.val
    have hf : Function.Injective f := by
      rintro (_ | ⟨s, hs⟩) (_ | ⟨s', hs'⟩) h
      · rfl
      · simp only [f, Option.elim_none, Option.elim_some] at h
        exact absurd (h ▸ hs') hi₀
      · simp only [f, Option.elim_none, Option.elim_some] at h
        exact absurd (h ▸ hs) hi₀
      · simp only [f, Option.elim_some] at h
        subst h
        rfl
    have hyf : ∀ o, y (f o) = w o := by rintro (_ | _) <;> rfl
    have hcomp := Fintype.linearIndependent_iff.mp (h_linear_map_2.comp f hf) (fun o => aeval w (pderiv o Q)) (by
      funext i
      have h := derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations (𝒢.D i) w Q
      rw [hQ, map_zero] at h
      simpa [hyf, mul_comm] using h.symm) none
    exact h_pderiv_ne_zero hcomp
  · intro a X L f h_index_var hy hyR hfR h_forall_b_y
    obtain ⟨hsa, h_a_le_l, hX, hH⟩ := h_index_var
    have hcard : Fintype.card β ≤ 𝒢.s := char_poly_eval_bound 𝒢.basis hy
    have w_card_bound : Fintype.card β ≤ 2 ^ a := (hcard.trans hsa).trans a.lt_two_pow_self.le
    have card_bound_13 : Fintype.card (Option β) ≤ 2 ^ a := by
      rw [Fintype.card_option]
      have := Nat.lt_two_pow_self (n := a)
      have h2 : a + 1 ≤ 2 ^ a := this
      omega
    have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) f := by
      by_contra pred_trace
      have hind : AlgebraicIndependent ℚ (fun o : Option β => o.elim f y) :=
        (hy.option_iff_transcendental f).mpr pred_trace
      obtain ⟨d, hd⟩ := exists_map_global h_dual_derivations 𝒢.basis hind none
      have h1 := hd none
      have h0 := h_forall_b_y d fun b => by simpa using hd (some b)
      simp only [Option.elim_none, ite_true] at h1
      exact zero_ne_one (h0.symm.trans h1)
    obtain ⟨P, hP0, hPs, hPz⟩ := (h_intro_60 a X L 𝒢.s 𝒢.K β 𝒢.T y 𝒢.basis hsa h_a_le_l hX w_card_bound
      fun l => (hyR l).2).2 f hfR.2 hy halg
    have hinj : Function.Injective (aeval y : MvPolynomial β ℤ →ₐ[ℤ] 𝒢.K) :=
      algebraicIndependent_iff_injective_aeval.mp (hy.restrictScalars (K := ℚ) Int.cast_injective)
    obtain ⟨m, hm0, h_half_dim, hQ, hQ'⟩ := iterated_partial_deriv_nonvanishing y hinj hP0 hPz
    have hb : m ≤ size (L + threshold_power a 1) := h_half_dim.trans hPs.1
    have h_smooth_cover_2 := iterated_derivative none hX hPs (k := m - 1) (by omega)
    have aeval_homogeneous_scaling_span_integrality_transcendence := iterated_derivative none hX hPs hb
    have hc : 2 * threshold_power a 1 + 3 ≤ threshold_power a 2 := by
      have h1 : 1000 ≤ threshold_power a 1 := by
        show 1000 ≤ (1000 * (a + 1)) ^ 1
        rw [pow_one]
        omega
      have h2 : threshold_power a 2 = threshold_power a 1 * threshold_power a 1 := by
        show (1000 * (a + 1)) ^ 2 = (1000 * (a + 1)) ^ 1 * (1000 * (a + 1)) ^ 1
        ring
      have h3 : 1000 * threshold_power a 1 ≤ threshold_power a 1 * threshold_power a 1 := Nat.mul_le_mul_right _ h1
      omega
    have hc0 : threshold_power a 0 = 1 := pow_zero _
    refine ⟨(pderiv none)^[m - 1] P, property_monotone_in_b (by omega) (size_monotone_inductive_step_arithmetic (by omega)) h_smooth_cover_2, hQ, ?_⟩
    set w : Option β → 𝒢.K := fun o => o.elim f y
    set L₂ := L + threshold_power a 1 + 2
    have hw : ∀ o, 𝒢.is_wth_power_form X L₂ (w o) := by
      rintro (_ | b)
      · exact (field_ext_intro F 𝒢 a X L).1 X L₂ f (by omega) le_rfl (by omega) hfR
      · exact (field_ext_intro F 𝒢 a X L).1 X L₂ (y b) (by omega) le_rfl (by omega) (hyR b)
    have h_witness_10 : 𝒢.is_wth_power_form X (L₂ + threshold_power a 1) (aeval w ((pderiv none)^[m] P)) :=
      (field_ext_intro F 𝒢 a X L₂).2.2.2.1 (Option β) w _ hsa (by omega) hX card_bound_13 hw aeval_homogeneous_scaling_span_integrality_transcendence
    have h_has_fderiv : 𝒢.valuation_compatibility_state_machine_expansion a X (L₂ + threshold_power a 1) 0 :=
      ⟨hsa, by omega, hX, fun H h_alg_indep_apply hHs => hH H h_alg_indep_apply (property_monotone_in_b (by omega) (size_monotone_inductive_step_arithmetic (by omega)) hHs)⟩
    have frame_derivative_formula := ((field_ext_intro F 𝒢 a X (L₂ + threshold_power a 1)).2.2.2.2.1 _ h_has_fderiv h_witness_10).1 hQ'
    rw [valuation_commutes_with_aeval_algebraic_independence_derivations_2 𝒢.z w fun o => (hw o).1] at frame_derivative_formula
    rw [← Function.iterate_succ_apply' (pderiv none), Nat.succ_eq_add_one, Nat.sub_add_cancel hm0]
    exact frame_derivative_formula

end bounded_height_framework.V.height_bound_roth_theorem
