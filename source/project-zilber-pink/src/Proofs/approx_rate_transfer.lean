import Mathlib
import Proofs.cont_diff_pullback
import Proofs.bounded_smooth_functions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K.approximation_transfer_2

open Metric Set Module Filter Topology smoothness_algebra cont_diff_preservation bounded_function_algebra

theorem scalar_approx_composition {X Y : Type} {C : matrix_inverse_data X} {D : matrix_inverse_data Y} (φ : Y → X) (e : ℕ)
    (hG : ∀ h ∈ D.G, ∃ f, hermitian_complex_structure C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) {d : ℕ} {h : Y → ℝ} (hh : hermitian_complex_structure D d h) :
    ∃ f, hermitian_complex_structure C (e * d) f ∧ ∀ y ∈ D.U, h y = f (φ y) := by
  induction hh with
  | const c => exact ⟨_, .const c, fun _ _ => rfl⟩
  | gen hg => rw [mul_one]; exact hG _ hg
  | add _ _ h1 h2 =>
    obtain ⟨f, hf, e1⟩ := h1
    obtain ⟨g, hg, e2⟩ := h2
    exact ⟨_, .add hf hg, fun y hy => by simp only [e1 y hy, e2 y hy]⟩
  | mul _ _ h1 h2 =>
    obtain ⟨f, hf, e1⟩ := h1
    obtain ⟨g, hg, e2⟩ := h2
    exact ⟨_, .mono (by rw [mul_add]) (.mul hf hg), fun y hy => by simp only [e1 y hy, e2 y hy]⟩
  | mono hle _ h1 =>
    obtain ⟨f, hf, e1⟩ := h1
    exact ⟨f, .mono (Nat.mul_le_mul_left _ hle) hf, e1⟩
  | congr he _ h1 =>
    obtain ⟨f, hf, e1⟩ := h1
    exact ⟨f, hf, fun y hy => (he y hy).trans (e1 y hy)⟩

theorem vector_approx_composition {X Y V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {C : matrix_inverse_data X} {D : matrix_inverse_data Y} (φ : Y → X) (e : ℕ)
    (hG : ∀ h ∈ D.G, ∃ f, hermitian_complex_structure C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) {d : ℕ} {F : Y → V} (hF : weakly_constructible D d F) :
    ∃ F', weakly_constructible C (e * d) F' ∧ ∀ y ∈ D.U, F y = F' (φ y) := by
  let B := Module.finBasis ℝ V
  choose f hf he using fun i => scalar_approx_composition φ e hG (hF (co B i))
  refine ⟨fun x => ∑ i, f i x • B i, fun l => ?_, fun y hy => ?_⟩
  · refine .congr (fun x _ => ?_) (poly_eval_coeff_decomposition Finset.univ fun i => bounded_scalar_mult_bounded_function_algebra (hf i) (l (B i)))
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  · conv_lhs => rw [← B.sum_repr (F y)]
    exact Finset.sum_congr rfl fun i _ => by rw [← he i y hy]; rfl

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ Y] in
theorem approx_pullback_diffeomorphism {C : matrix_inverse_data X} {D : matrix_inverse_data Y} (φ : Y → X) (e d n : ℕ) (hC : smooth_homogeneous C) (hD : IsOpen D.U)
    (hm : MapsTo φ D.U C.U) (hi : InjOn φ D.U)
    (hφ : ∀ y ∈ D.U, DifferentiableAt ℝ φ y ∧ Function.Bijective (fderiv ℝ φ y))
    (hG : ∀ h ∈ D.G, ∃ f, hermitian_complex_structure C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) (h : nat_le_mul_bound C (e * d) n) : nat_le_mul_bound D d n := by
  classical
  intro V _ _ _ F hF Z one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨F', hF', he⟩ := vector_approx_composition φ e hG hF
  rw [← Finset.card_image_of_injOn (f := φ) fun a ha b hb => hi (one_point_weighted_sum_probabilistic_independence_bounds a ha).1 (one_point_weighted_sum_probabilistic_independence_bounds b hb).1]
  refine h V F' hF' _ fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨h1, h2, h3⟩ := one_point_weighted_sum_probabilistic_independence_bounds y hy
  refine ⟨hm h1, (he y h1).symm.trans h2, ?_⟩
  have e1 := (((smooth_implies_differentiable_smoothness_algebra threshold_at_least_one_lift_frame_transfer hC hF' (hm h1)).hasFDerivAt.comp y
    (hφ y h1).1.hasFDerivAt).congr_of_eventuallyEq (f₁ := F) (mem_of_superset (hD.mem_nhds h1) he)).fderiv
  rw [e1] at h3
  exact (Function.Bijective.of_comp_iff (⇑(fderiv ℝ F' (φ y))) (hφ y h1).2).1 h3

theorem approx_extension_preservation {X W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {C : matrix_inverse_data X} {d : ℕ} {f : X → ℝ}
    (h : hermitian_complex_structure C d f) : hermitian_complex_structure (C.ext W) d (fun p => f p.1) :=
  pullback_preserves_approximation (C := C) (D := C.ext W) Prod.fst (fun _ hp => hp.1) (fun g hg => Or.inl ⟨g, hg, rfl⟩) h

theorem approx_rate_composition {C : matrix_inverse_data X} {D : matrix_inverse_data Y} {b : ℕ → ℕ} (φ : Y → X) (e : ℕ) (he : 1 ≤ e) (hC : smooth_homogeneous C)
    (hD : IsOpen D.U) (hm : MapsTo φ D.U C.U) (hi : InjOn φ D.U)
    (hφ : ∀ y ∈ D.U, DifferentiableAt ℝ φ y ∧ Function.Bijective (fderiv ℝ φ y))
    (hG : ∀ h ∈ D.G, ∃ f, hermitian_complex_structure C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) (h : uniform_zero_bound C b) :
    uniform_zero_bound D (fun M => b (e * M)) := by
  intro M W _ _ _ hM
  rcases D.U.eq_empty_or_nonempty with h0 | ⟨y₀, hy₀⟩
  · intro V _ _ _ F _ Z one_point_weighted_sum_probabilistic_independence_bounds
    rw [Finset.eq_empty_of_forall_notMem (s := Z) fun x hx => by
      have := (one_point_weighted_sum_probabilistic_independence_bounds x hx).1.1; rw [h0] at this; exact this]
    exact Nat.zero_le _
  have hd : finrank ℝ Y = finrank ℝ X :=
    (LinearEquiv.ofBijective (fderiv ℝ φ y₀).toLinearMap (hφ y₀ hy₀).2).finrank_eq
  refine approx_pullback_diffeomorphism (C := C.ext W) (D := D.ext W) (Prod.map φ id) e M _ (cont_diff_on_ext hC)
    (hD.prod isOpen_univ) (fun p hp => ⟨hm hp.1, mem_univ _⟩)
    (fun p hp q hq hpq => Prod.ext (hi hp.1 hq.1 (congrArg Prod.fst hpq)) (Prod.ext_iff.1 hpq).2)
    (fun p hp => ?_) ?_ (h (e * M) W (by nlinarith))
  · have := (hφ p.1 hp.1).1.hasFDerivAt.prodMap p (hasFDerivAt_id p.2)
    refine ⟨this.differentiableAt, ?_⟩
    rw [this.fderiv]
    exact (hφ p.1 hp.1).2.prodMap Function.bijective_id
  · rintro _ (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
    · obtain ⟨f, hf, e1⟩ := hG g hg
      exact ⟨_, approx_extension_preservation hf, fun p hp => e1 _ hp.1⟩
    · exact ⟨_, .mono he (.gen (Or.inr ⟨l, rfl⟩)), fun _ _ => rfl⟩

theorem approx_rate_extension {C : matrix_inverse_data X} {b : ℕ → ℕ} (hC : smooth_homogeneous C) (h : uniform_zero_bound C b) : uniform_zero_bound (C.ext Y) b := by
  intro M W _ _ _ hM
  let φ := ContinuousLinearEquiv.prodAssoc ℝ X Y W
  refine approx_pullback_diffeomorphism (C := C.ext (Y × W)) (D := (C.ext Y).ext W) φ 1 M _ (cont_diff_on_ext hC)
    (cont_diff_on_ext (cont_diff_on_ext hC)).1 (fun p hp => ⟨hp.1.1, mem_univ _⟩) φ.injective.injOn
    (fun p _ => ⟨φ.differentiableAt, by rw [φ.fderiv]; exact φ.bijective⟩) ?_ ?_
  · rintro _ (⟨_, (⟨g, hg, rfl⟩ | ⟨l, rfl⟩), rfl⟩ | ⟨l, rfl⟩)
    · exact ⟨_, .gen (Or.inl ⟨g, hg, rfl⟩), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr ⟨l.comp (.fst ℝ Y W), rfl⟩), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr ⟨l.comp (.snd ℝ Y W), rfl⟩), fun _ _ => rfl⟩
  · rw [one_mul]
    exact h M (Y × W) (by rw [finrank_prod] at hM ⊢; omega)

theorem approx_rate_to_order {C : matrix_inverse_data X} {b : ℕ → ℕ} (hC : smooth_homogeneous C) (h : uniform_zero_bound C b) (M : ℕ) (hM : finrank ℝ X ≤ M) :
    nat_le_mul_bound C M (b M) := by
  let φ := ContinuousLinearMap.inl ℝ X (Fin 0 → ℝ)
  have hb : Function.Bijective φ :=
    ⟨fun _ _ h => congrArg Prod.fst h, fun p => ⟨p.1, Prod.ext rfl (Subsingleton.elim _ _)⟩⟩
  refine approx_pullback_diffeomorphism (C := C.ext (Fin 0 → ℝ)) (D := C) φ 1 M _ (cont_diff_on_ext hC) hC.1
    (fun p hp => ⟨hp, mem_univ _⟩) hb.1.injOn
    (fun p _ => ⟨φ.differentiableAt, by rw [φ.fderiv]; exact hb⟩)
    (fun g hg => ⟨_, .gen (Or.inl ⟨g, hg, rfl⟩), fun _ _ => rfl⟩) ?_
  rw [one_mul]
  exact h M _ (by simpa using hM)

omit [FiniteDimensional ℝ X] in
theorem approx_rate_subset_generators {C D : matrix_inverse_data X} {b : ℕ → ℕ} (hU : D.U = C.U) (hG : D.G ⊆ C.G) (h : uniform_zero_bound C b) : uniform_zero_bound D b := by
  intro M W _ _ _ hM V _ _ _ F hF Z one_point_weighted_sum_probabilistic_independence_bounds
  refine h M W hM V F (fun l => property_monotone_in_cover (C := D.ext W) (C' := C.ext W)
    (fun p hp => ⟨hU ▸ hp.1, hp.2⟩) ?_ (hF l)) Z fun x hx =>
      ⟨⟨hU ▸ (one_point_weighted_sum_probabilistic_independence_bounds x hx).1.1, mem_univ _⟩, (one_point_weighted_sum_probabilistic_independence_bounds x hx).2⟩
  rintro _ (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
  · exact Or.inl ⟨g, hG hg, rfl⟩
  · exact Or.inr ⟨l, rfl⟩

omit [FiniteDimensional ℝ X] in
theorem approx_rate_local_to_global {C : matrix_inverse_data X} {b : ℕ → ℕ} (n : ℕ) (O : Fin n → Set X) (hO : C.U ⊆ ⋃ i, O i)
    (h : ∀ i, uniform_zero_bound ⟨C.U ∩ O i, C.G⟩ b) : uniform_zero_bound C (fun M => n * b M) := by
  classical
  intro M W _ _ _ hM V _ _ _ F hF Z one_point_weighted_sum_probabilistic_independence_bounds
  have hsub : Z ⊆ Finset.univ.biUnion fun i => Z.filter fun p => p.1 ∈ O i := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hO (one_point_weighted_sum_probabilistic_independence_bounds p hp).1.1)
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hp, hi⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc _ ≤ ∑ _i : Fin n, b M := Finset.sum_le_sum fun i _ =>
        h i M W hM V F (fun l => property_monotone_in_cover (C := C.ext W) (C' := (⟨C.U ∩ O i, C.G⟩ : matrix_inverse_data X).ext W)
          (fun p hp => ⟨hp.1.1, hp.2⟩) (fun _ hg => hg) (hF l)) _ fun p hp =>
          ⟨⟨⟨(one_point_weighted_sum_probabilistic_independence_bounds p (Finset.mem_filter.1 hp).1).1.1, (Finset.mem_filter.1 hp).2⟩, mem_univ _⟩,
            (one_point_weighted_sum_probabilistic_independence_bounds p (Finset.mem_filter.1 hp).1).2⟩
    _ = _ := by simp

theorem subst {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {C : matrix_inverse_data X}
    (r : X → ℂ) {e : ℕ} {F : X → V} (hF : weakly_constructible (C.val_adjugate r) e F) :
    ∃ F' : X × ℂ → V, weakly_constructible (C.ext ℂ) e F' ∧ ∀ x ∈ C.U, F x = F' (x, r x) := by
  have := vector_approx_composition (C := C.ext ℂ) (D := C.val_adjugate r) (fun x => (x, r x)) 1 (by
    rintro g (rfl | rfl | hg)
    · exact ⟨_, .gen (Or.inr ⟨Complex.reCLM, rfl⟩), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr ⟨Complex.imCLM, rfl⟩), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inl ⟨g, hg, rfl⟩), fun _ _ => rfl⟩) hF
  rwa [one_mul] at this

theorem countable_adjoin {C : matrix_inverse_data X} {d n : ℕ} (hC : smooth_homogeneous C) (r : X → ℂ) (p : X × ℂ → ℂ)
    (hr : ∀ x ∈ C.U, DifferentiableAt ℝ r x) (hp : weakly_constructible (C.ext ℂ) d p)
    (hpr : ∀ x ∈ C.U, p (x, r x) = 0 ∧ Function.Bijective (fderiv ℝ (fun y => p (x, y)) (r x)))
    (h : nat_le_mul_bound (C.ext ℂ) d n) : nat_le_mul_bound (C.val_adjugate r) d n := by
  classical
  intro V _ _ _ F hF Z one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨F', hF', he⟩ := subst r hF
  rw [← Finset.card_image_of_injective Z (f := fun x => (x, r x)) fun _ _ h => congrArg Prod.fst h]
  refine h (V × ℂ) _ (pair_vector_smoothness hF' hp) _ fun q hq => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨h1, h2, h3⟩ := one_point_weighted_sum_probabilistic_independence_bounds x hx
  have hU : (x, r x) ∈ (C.ext ℂ).U := ⟨h1, mem_univ _⟩
  refine ⟨hU, Prod.ext ((he x h1).symm.trans h2) (hpr x h1).1, ?_⟩
  have vec_val_fin_to_nat_valued := (smooth_implies_differentiable_smoothness_algebra threshold_at_least_one_lift_frame_transfer (cont_diff_on_ext hC) hF' hU).hasFDerivAt
  have dp := (smooth_implies_differentiable_smoothness_algebra threshold_at_least_one_lift_frame_transfer (cont_diff_on_ext hC) hp hU).hasFDerivAt
  have decidable_eq : HasFDerivAt (fun x => (x, r x)) ((ContinuousLinearMap.id ℝ X).prod (fderiv ℝ r x)) x :=
    (hasFDerivAt_id x).prodMk (hr x h1).hasFDerivAt
  have aux_result := hC.1.mem_nhds h1
  have e1 := ((vec_val_fin_to_nat_valued.comp x decidable_eq).congr_of_eventuallyEq (f₁ := F) (mem_of_superset aux_result he)).fderiv
  have e2 := ((dp.comp x decidable_eq).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℂ))
    (mem_of_superset aux_result fun y hy => (hpr y hy).1.symm)).unique (hasFDerivAt_const 0 x)
  have g_inverse_lipschitz : fderiv ℝ (fun y => p (x, y)) (r x) = _ :=
    (HasFDerivAt.comp (r x) (f := fun y : ℂ => (x, y)) dp (hasFDerivAt_prodMk_right x _)).fderiv
  have hinj : Function.Injective (fderiv ℝ (fun q => (F' q, p q)) (x, r x)) := by
    rw [(vec_val_fin_to_nat_valued.prodMk dp).fderiv, injective_iff_map_eq_zero]
    rintro ⟨z, y⟩ hζ
    have matrix_right_inverse : fderiv ℝ p (x, r x) (z, fderiv ℝ r x z) = 0 := DFunLike.congr_fun e2 z
    have matrix_left_inverse : fderiv ℝ p (x, r x) (z, y) = 0 := congrArg Prod.snd hζ
    rw [show (z, y) = (z, fderiv ℝ r x z) + (0, y - fderiv ℝ r x z) by simp, map_add, matrix_right_inverse,
      zero_add] at matrix_left_inverse
    have pair_four_eq_neg_2 : y = fderiv ℝ r x z := sub_eq_zero.1 ((hpr x h1).2.1 (by rw [g_inverse_lipschitz, map_zero]; exact matrix_left_inverse))
    have K_difference_in_span : z = 0 := h3.1 (by
      rw [e1, map_zero]
      have := congrArg Prod.fst hζ
      rw [pair_four_eq_neg_2] at this
      exact this)
    rw [pair_four_eq_neg_2, K_difference_in_span, map_zero]; rfl
  have hV : finrank ℝ X = finrank ℝ V :=
    (LinearEquiv.ofBijective (fderiv ℝ F x).toLinearMap h3).finrank_eq
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (fun q => (F' q, p q)) (x, r x)).toLinearMap)
    (by rw [finrank_prod, finrank_prod, hV])).1 hinj⟩

theorem implicit_function_preserves_growth_bound {C : matrix_inverse_data X} {b : ℕ → ℕ} {e : ℕ} (hC : smooth_homogeneous C) (r : X → ℂ) (p : X × ℂ → ℂ)
    (hr : ContDiffOn ℝ 1 r C.U) (hp : weakly_constructible (C.ext ℂ) e p)
    (hpr : ∀ x ∈ C.U, p (x, r x) = 0 ∧ Function.Bijective (fderiv ℝ (fun y => p (x, y)) (r x)))
    (h : uniform_zero_bound C b) : uniform_zero_bound (C.val_adjugate r) (fun M => b (M + e + 2)) := by
  intro M W _ _ _ hM V _ _ _ F hF Z one_point_weighted_sum_probabilistic_independence_bounds
  refine countable_adjoin (C := C.ext W) (d := M + e + 2) (cont_diff_on_ext hC) (fun q => r q.1)
    (fun q => p (q.1.1, q.2)) (fun q hq => ((hr.differentiableOn one_ne_zero).differentiableAt
      (hC.1.mem_nhds hq.1)).comp q differentiableAt_fst) (fun l => .mono (d := e) (by omega) ?_)
    (fun q hq => hpr q.1 hq.1) (approx_rate_extension hC h _ ℂ (by
      rw [finrank_prod, Complex.finrank_real_complex]; omega)) V F (fun l => .mono (d := M) (by omega) ?_) Z one_point_weighted_sum_probabilistic_independence_bounds
  · refine pullback_preserves_approximation (C := C.ext ℂ) (D := (C.ext W).ext ℂ) (fun q => (q.1.1, q.2))
      (fun q hq => ⟨hq.1.1, mem_univ _⟩) ?_ (hp l)
    rintro _ (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl ⟨_, Or.inl ⟨g, hg, rfl⟩, rfl⟩
    · exact Or.inr ⟨l, rfl⟩
  · refine property_monotone_in_cover (C := (C.val_adjugate r).ext W) (C' := (C.ext W).val_adjugate fun q => r q.1) (fun _ hq => hq) ?_ (hF l)
    rintro _ (⟨_, (rfl | rfl | hg), rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨_, hg, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))

theorem nonzero_derivative_implies_bijective_fderiv {f : ℂ → ℂ} {w y : ℂ} (h : HasDerivAt f w y) (hw : w ≠ 0) :
    Function.Bijective (fderiv ℝ f y) := by
  have : ⇑(fderiv ℝ f y) = fun z => z * w := by
    rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]; funext z; simp
  rw [this]
  exact (Equiv.mulRight₀ w hw).bijective

theorem real_reparam_preserves_growth_bound {C : matrix_inverse_data X} {b : ℕ → ℕ} {e : ℕ} (hC : smooth_homogeneous C) {g : X → ℝ} (hg : hermitian_complex_structure C e g)
    (h : uniform_zero_bound C b) : uniform_zero_bound (C.unit_avoidance_subset g) (fun M => b (M + e + 3)) := by
  have hL := cont_diff_on_mul_smooth hC (bounded_implies_contdiff hC hg)
  let congruent_mod_n : matrix_inverse_data X := ⟨(C.unit_avoidance_subset g).U, C.G⟩
  have hS : smooth_homogeneous congruent_mod_n := ⟨hL.1, fun f hf => hL.2 f (Or.inr hf)⟩
  have h1 : uniform_zero_bound congruent_mod_n (fun M => b (1 * M)) := approx_rate_composition (C := C) (D := congruent_mod_n) id 1 le_rfl hC hL.1
    (fun _ hx => hx.1) (injOn_id _)
    (fun y _ => ⟨differentiableAt_id, by rw [fderiv_id]; exact Function.bijective_id⟩)
    (fun f hf => ⟨f, .gen hf, fun _ _ => rfl⟩) h
  have hg' : hermitian_complex_structure (congruent_mod_n.ext ℂ) e (fun q => g q.1) :=
    approx_extension_preservation (property_monotone_in_cover (C := C) (C' := congruent_mod_n) (fun _ hx => hx.1) (fun _ hf => hf) hg)
  have h2 := implicit_function_preserves_growth_bound (e := e + 1) hS (fun x => (((g x)⁻¹ : ℝ) : ℂ)) (fun q => (g q.1 : ℂ) * q.2 - 1)
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hL.2 _ (Or.inl rfl)))
    ((complex_degree_iff_real_imag_parts _ _).2 ⟨.congr (fun q _ => by simp [sub_eq_add_neg])
        (.add (.mul hg' (.gen (Or.inr ⟨Complex.reCLM, rfl⟩))) (.mono (Nat.zero_le _) (.const (-1)))),
      .congr (fun q _ => by simp) (.mul hg' (.gen (Or.inr ⟨Complex.imCLM, rfl⟩)))⟩)
    (fun x hx => by
      have hx' : (g x : ℂ) ≠ 0 := by exact_mod_cast hx.2
      refine ⟨by simp [hx'], nonzero_derivative_implies_bijective_fderiv (w := g x) ?_ hx'⟩
      exact (((hasDerivAt_id _).const_mul (g x : ℂ)).sub_const 1).congr_deriv (mul_one _)) h1
  have e1 : (fun M => b (M + e + 3)) = fun M => b (1 * (M + (e + 1) + 2)) := by
    funext M; congr 1; omega
  rw [e1]
  refine approx_rate_subset_generators (C := congruent_mod_n.val_adjugate fun x => (((g x)⁻¹ : ℝ) : ℂ)) rfl ?_ h2
  rintro f (rfl | hf)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr hf)

end bounded_height_finiteness.K.approximation_transfer_2

namespace bounded_height_finiteness.K

open approximation_transfer_2

theorem laplacian_properties_instance_lift_frame_transfer : zero_bound_transfer := fun _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun φ e he hC hD hm hi hφ hG h => approx_rate_composition φ e he hC hD hm hi hφ hG h, approx_rate_extension, approx_rate_to_order, approx_rate_local_to_global⟩

theorem implicit_function_zero_count_bound : implicit_function_bound := fun _ _ _ _ _ _ _ hC =>
  ⟨fun r p hr hp hpr h => implicit_function_preserves_growth_bound hC r p hr hp hpr h, fun _ hg h => real_reparam_preserves_growth_bound hC hg h,
    fun r _ _ _ _ _ hF => subst r hF⟩

end bounded_height_finiteness.K
