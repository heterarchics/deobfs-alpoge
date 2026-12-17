import Mathlib
import Proofs.complex_test_function_map

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K.test_function_smoothness

open Metric Set Module smoothness_algebra cont_diff_preservation bounded_function_algebra approximation_transfer_2 zero_count_main

theorem inverse_extension_preserves_properties {X I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {C : auxiliary_sequence_data X} {b : ℕ → ℕ} (hC : smooth_homogeneous C) (h : uniform_zero_bound C b) (g : I → X → ℝ) (hg : ∀ i, hermitian_complex_structure C 2 (g i))
    (h0 : ∀ i, ∀ x ∈ C.U, g i x ≠ 0) (T : Finset I) :
    smooth_homogeneous ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ ∧
      uniform_zero_bound ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ (fun M => b (M + 5 * T.card)) := by
  classical
  have hS : ∀ T : Finset I, smooth_homogeneous ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ := fun T =>
    ⟨hC.1, by
      rintro f (hf | ⟨i, -, rfl⟩)
      · exact hC.2 f hf
      · exact (bounded_implies_contdiff hC (hg i)).inv (h0 i)⟩
  refine ⟨hS T, ?_⟩
  induction T using Finset.induction_on with
  | empty => exact approx_rate_subset_generators (C := C) rfl (by rintro f (hf | ⟨i, hi, -⟩); exacts [hf, by simp at hi]) h
  | insert a T ha ih =>
    have := real_reparam_preserves_growth_bound (hS T) (property_monotone_in_cover (C := C) (C' := ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩)
      (fun _ hx => hx) (fun _ hf => Or.inl hf) (hg a)) ih
    refine monotone_bound_preserves_property (b := fun M => b (M + 2 + 3 + 5 * T.card))
      (fun M => le_of_eq (by rw [Finset.card_insert_of_notMem ha]; congr 1; ring)) (approx_rate_subset_generators ?_ ?_ this)
    · ext x
      exact ⟨fun hx => ⟨hx, h0 a x hx⟩, fun hx => hx.1⟩
    · rintro f (hf | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inl hf)
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)

variable {ι : Type}

def def_weighted_class (L : List (expressible_with_equality_constraint ι)) : auxiliary_sequence_data (ι → ℝ) := ⟨univ, range (fun (i : ι) (x : ι → ℝ) => x i) ∪ {f | f ∈ L}⟩

theorem one_in_weighted_class (L : List (expressible_with_equality_constraint ι)) : (1 : expressible_with_equality_constraint ι) ∈ W L := Submodule.subset_span (Or.inl (Or.inl rfl))

theorem W_monotone (L : List (expressible_with_equality_constraint ι)) {d e : ℕ} (h : d ≤ e) {f : expressible_with_equality_constraint ι} (hf : f ∈ W L ^ d) : f ∈ W L ^ e := by
  induction e, h using Nat.le_induction with
  | base => exact hf
  | succ e _ ih => rw [pow_succ, ← mul_one f]; exact Submodule.mul_mem_mul ih (one_in_weighted_class L)

theorem implies_power_membership {L : List (expressible_with_equality_constraint ι)} {d : ℕ} {f : expressible_with_equality_constraint ι} (h : hermitian_complex_structure (def_weighted_class L) d f) : f ∈ W L ^ d := by
  induction h with
  | const c => rw [pow_zero]; exact Submodule.mem_one.2 ⟨c, rfl⟩
  | gen hg =>
    rw [pow_one]
    exact Submodule.subset_span (hg.elim (fun h => Or.inl (Or.inr h)) Or.inr)
  | add _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | mul _ _ h1 h2 => rw [pow_add]; exact Submodule.mul_mem_mul h1 h2
  | mono hle _ h1 => exact W_monotone L hle h1
  | congr he _ h1 => rwa [funext fun x => he x (mem_univ x)]

theorem power_membership_implies {L : List (expressible_with_equality_constraint ι)} (d : ℕ) : ∀ f ∈ W L ^ d, hermitian_complex_structure (def_weighted_class L) d f := by
  have h1 : ∀ f ∈ W L, hermitian_complex_structure (def_weighted_class L) 1 f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      rcases hf with (rfl | hf) | hf
      exacts [.mono (by omega) (.const 1), .gen (Or.inl hf), .gen (Or.inr hf)]
    | zero => exact .mono (by omega) (.const 0)
    | add _ _ _ _ a b => exact .add a b
    | smul c _ _ a => exact bounded_scalar_mult_bounded_function_algebra a c
  induction d with
  | zero =>
    intro f hf
    rw [pow_zero] at hf
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hf
    exact .const c
  | succ d ih =>
    intro f hf
    rw [pow_succ] at hf
    exact Submodule.mul_induction_on hf (fun m hm n hn => .mul (ih m hm) (h1 n hn)) fun _ _ a b => .add a b

theorem evaluation_in_range_test_function_smoothness {ν : Type} (e₁ e₂ : ν → ι) (x : ι → ℝ) (n : ν) : eval_at_fin_sum_equiv e₁ e₂ x n ∈ abc_analytic_foundation.upper_half_plane_abc_analytic_foundation :=
  lt_trans (by norm_num) (map_range_bounds _ _).2

def list_characterized_by_evaluation {ν : Type} (e₁ e₂ : ν → ι) (L : List (expressible_with_equality_constraint ι)) : Prop :=
  ∀ φ, φ ∈ L ↔ ∃ n, ∃ h ∈ algebraic_group_decomposition, φ = fun x => h (eval_at_fin_sum_equiv e₁ e₂ x n)

theorem composition_preserves_test_function_smoothness {ν : Type} {e₁ e₂ : ν → ι} {L : List (expressible_with_equality_constraint ι)} (hL : list_characterized_by_evaluation e₁ e₂ L) (n : ν) {d : ℕ} {f : ℂ → ℝ}
    (h : hermitian_complex_structure D_at_least_one d f) : hermitian_complex_structure (def_weighted_class L) d (fun x => f (eval_at_fin_sum_equiv e₁ e₂ x n)) :=
  pullback_preserves_approximation (C := D_at_least_one) (D := def_weighted_class L) (fun x => eval_at_fin_sum_equiv e₁ e₂ x n) (fun x _ => evaluation_in_range_test_function_smoothness e₁ e₂ x n)
    (fun g hg => Or.inr ((hL _).2 ⟨n, g, hg, rfl⟩)) h

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem evaluation_smooth {ν : Type} (e₁ e₂ : ν → ι) (n : ν) (k : ℕ) : ContDiff ℝ k (fun x => eval_at_fin_sum_equiv e₁ e₂ x n) :=
  (map_smooth k).comp (f := fun x : ι → ℝ => (x (e₁ n), x (e₂ n))) (by fun_prop)

omit [DecidableEq ι] in
theorem sum_is_type_fn (ring_int_embedding : eisenstein_lambert_series) {ν : Type} {e₁ e₂ : ν → ι} {L : List (expressible_with_equality_constraint ι)} (hL : list_characterized_by_evaluation e₁ e₂ L) {φ : expressible_with_equality_constraint ι}
    (hφ : φ ∈ L) (k : ℕ) : ContDiff ℝ k φ := by
  obtain ⟨n, h, hh, rfl⟩ := (hL φ).1 hφ
  exact (test_functions_cont_diff ring_int_embedding hh k).comp_contDiff (evaluation_smooth e₁ e₂ n k) fun x => evaluation_in_range_test_function_smoothness e₁ e₂ x n

theorem partial_in_weierstrass (ring_int_embedding : eisenstein_lambert_series) {ν : Type} {e₁ e₂ : ν → ι} {L : List (expressible_with_equality_constraint ι)} (hL : list_characterized_by_evaluation e₁ e₂ L) {S : ℕ}
    (hS : 16 ≤ S) : list_is_alpha_good S L := by
  intro φ hφ
  refine ⟨sum_is_type_fn ring_int_embedding hL hφ, fun j => ?_⟩
  obtain ⟨n, h, hh, rfl⟩ := (hL φ).1 hφ
  have field_extension_valuation_closure : hermitian_complex_structure D_at_least_one 2 (fun z => 1 + (-1) * (z.re * z.re)) :=
    linear_combination_preserves_smoothness (.mono (by omega) (.const 1)) (.mul pre pre) _
  refine W_monotone L (d := 8) (by omega) (implies_power_membership (.congr (fun x _ => ?_) (composition_preserves_test_function_smoothness hL n (.add
    (bounded_scalar_mult_bounded_function_algebra (.mul (.mul (.mul field_extension_valuation_closure field_extension_valuation_closure) is_order_1_smooth) (fderiv_third_order_bound ring_int_embedding hh 1)) ((Pi.single j 1 : ι → ℝ) (e₁ n)))
    (bounded_scalar_mult_bounded_function_algebra (.mono (by omega) (.mul (.mul (.mul shifted_im_is_order_1_smooth shifted_im_is_order_1_smooth) inverse_shifted_imag_sq_is_order_1_smooth) (fderiv_third_order_bound ring_int_embedding hh Complex.I)))
      ((Pi.single j 1 : ι → ℝ) (e₂ n)))))))
  have d1 := Complex.ofRealCLM.hasFDerivAt.comp x ((tanh_properties (x (e₁ n))).2.2.comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜 := ℝ) (e₁ n) x))
  have d2 := Complex.ofRealCLM.hasFDerivAt.comp x ((coth_properties (x (e₂ n))).2.2.comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜 := ℝ) (e₂ n) x))
  have d3 : HasFDerivAt (fun x => eval_at_fin_sum_equiv e₁ e₂ x n) _ x := d1.add ((d2.const_add (3 / 4)).mul_const Complex.I)
  have two_le_W3_two_pow_2 := ((((test_functions_cont_diff ring_int_embedding hh 1).differentiableOn (by simp)).differentiableAt
    (upper_half_plane_is_open_abc_covering_taylor.mem_nhds (evaluation_in_range_test_function_smoothness e₁ e₂ x n))).hasFDerivAt.comp x d3).fderiv
  show fderiv ℝ (h ∘ fun x => eval_at_fin_sum_equiv e₁ e₂ x n) x _ = _
  rw [two_le_W3_two_pow_2]
  have lin : ∀ (l : ℂ →L[ℝ] ℝ) (a b : ℝ), l ((a : ℂ) + Complex.I * b) = a * l 1 + b * l Complex.I := by
    intro l a b
    rw [show (a : ℂ) + Complex.I * b = a • (1 : ℂ) + b • Complex.I by simp [mul_comm], map_add,
      map_smul, map_smul]; rfl
  refine (lin _ (_ * (Pi.single j 1 : ι → ℝ) (e₁ n)) (_ * (Pi.single j 1 : ι → ℝ) (e₂ n))).trans ?_
  have r1 : (eval_at_fin_sum_equiv e₁ e₂ x n).re = real_part (x (e₁ n)) := map_re_equals_tanh _ _
  have r2 : (eval_at_fin_sum_equiv e₁ e₂ x n).im - 3 / 4 = imag_part (x (e₂ n)) := by rw [eval_at_fin_sum_equiv, map_im_equals_three_fourths_plus_coth]; ring
  simp only [pair_height, two_pow_le_T_function, r1, r2]
  ring

theorem eval_split_head_tail (k x : ℕ) : zero_count_main.iterated_power_tower_bounded_height_finiteness k x = bounded_height_finiteness.iterated_power_tower_bounded_height_finiteness k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [bounded_height_finiteness.tower_succ_recurrence, ← ih]; rfl

theorem homogeneous_independent_count_bound (ring_int_embedding : eisenstein_lambert_series) (left_kernel_of_one_minus_eps : product_growth_bound_lift_frame_transfer) {ν : Type} [Fintype ν] {e₁ e₂ : ν → ι} {L : List (expressible_with_equality_constraint ι)}
    (he : Function.Injective (Sum.elim e₁ e₂)) (hL : list_characterized_by_evaluation e₁ e₂ L) {S : ℕ} (hS : 16 ≤ S)
    (hι : Fintype.card ι ≤ S) : bounded_zero_count (def_weighted_class L) S (bounded_height_finiteness.iterated_power_tower_bounded_height_finiteness 8 S) := by
  classical
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ν
  let κ := {i // ¬ i ∈ range (Sum.elim e₁ e₂)}
  have hc : Fintype.card ι = N * 2 + Fintype.card κ := by
    have a1 := Fintype.card_subtype_compl (fun i => i ∈ range (Sum.elim e₁ e₂))
    have a2 := Set.card_range_of_injective he
    have a3 := Fintype.card_subtype_le (fun i => i ∈ range (Sum.elim e₁ e₂))
    rw [Fintype.card_sum, Fintype.card_congr e, Fintype.card_fin] at a2
    have a_le_t_minus_invR_times_J_with_Q : Fintype.card {i // i ∈ range (Sum.elim e₁ e₂)} = N + N := by convert a2
    have iterated_double_bound_ackermann_five : Fintype.card κ = Fintype.card ι - (N + N) := by rw [← a_le_t_minus_invR_times_J_with_Q]; convert a1
    omega
  have hfr : finrank ℝ (Fin N → ℂ) = N * 2 := by rw [Module.finrank_pi_fintype]; simp
  have hgen : ∀ m, ∀ f ∈ mobius_transformations_list, (fun z : Fin N → ℂ => (f (z m)).re) ∈ (product_domain N).G ∧
      (fun z : Fin N → ℂ => (f (z m)).im) ∈ (product_domain N).G := fun m f hf =>
    ⟨⟨m, f, mem_core_function_list_iff.1 hf, Or.inl rfl⟩, ⟨m, f, mem_core_function_list_iff.1 hf, Or.inr rfl⟩⟩
  have h_smooth_perturbation : smooth_homogeneous (product_domain N) := by
    refine ⟨?_, ?_⟩
    · show IsOpen {z : Fin N → ℂ | ∀ i, |(z i).re| < 1 ∧ 3 / 4 < (z i).im}
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt (f := fun z : Fin N → ℂ => |(z i).re|) (by fun_prop) continuous_const).inter
          (isOpen_lt (g := fun z : Fin N → ℂ => (z i).im) continuous_const (by fun_prop))
    · rintro h ⟨i, f, hf, hh⟩
      have : ContDiffOn ℝ 1 (fun z : Fin N → ℂ => f (z i)) (product_domain N).U :=
        (core_functions_cont_diff ring_int_embedding (mem_core_function_list_iff.2 hf) 1).comp (contDiff_apply ℝ ℂ i).contDiffOn
          fun z hz => lt_trans (by norm_num) (hz i).2
      rcases hh with rfl | rfl
      · exact Complex.reCLM.contDiff.comp_contDiffOn this
      · exact Complex.imCLM.contDiff.comp_contDiffOn this
  have iterated_ratio_product : ∀ m, hermitian_complex_structure (product_domain N) 1 (fun z => (z m).re) := fun m => .gen (hgen m id (mem_core_function_list_iff.2 (Or.inl rfl))).1
  have left_cancel_J_mul_Jprime : ∀ m, hermitian_complex_structure (product_domain N) 1 (fun z => (z m).im - 3 / 4) := fun m =>
    .congr (fun z _ => sub_eq_add_neg _ _) (.add (.gen (hgen m id (mem_core_function_list_iff.2 (Or.inl rfl))).2)
      (.mono (by omega) (.const (-(3 / 4)))))
  have c1 : hermitian_complex_structure (product_domain N) 2 (fun _ => (1 : ℝ)) := .mono (by omega) (.const 1)
  let g : Fin N × Fin 4 → (Fin N → ℂ) → ℝ := fun i z =>
    ![1 - (z i.1).re * (z i.1).re, (z i.1).im - 3 / 4, 1 + (z i.1).re * (z i.1).re,
      1 + ((z i.1).im - 3 / 4) * ((z i.1).im - 3 / 4)] i.2
  obtain ⟨hS2, hK2⟩ := inverse_extension_preserves_properties h_smooth_perturbation (left_kernel_of_one_minus_eps N) g (by
      rintro ⟨m, k⟩
      fin_cases k
      · exact .congr (fun z _ => by simp [g, sub_eq_add_neg]) (linear_combination_preserves_smoothness c1 (.mul (iterated_ratio_product m) (iterated_ratio_product m)) (-1))
      · exact .mono (by omega) (left_cancel_J_mul_Jprime m)
      · exact .add c1 (.mul (iterated_ratio_product m) (iterated_ratio_product m))
      · exact .add c1 (.mul (left_cancel_J_mul_Jprime m) (left_cancel_J_mul_Jprime m)))
    (by
      rintro ⟨m, k⟩ z hz
      have a1 := (sq_lt_one_iff_abs_lt_one _).2 (hz m).1
      have a2 := (hz m).2
      fin_cases k
      · show 1 - (z m).re * (z m).re ≠ 0; nlinarith
      · show (z m).im - 3 / 4 ≠ 0; linarith
      · show 1 + (z m).re * (z m).re ≠ 0; nlinarith [mul_self_nonneg (z m).re]
      · show 1 + ((z m).im - 3 / 4) * ((z m).im - 3 / 4) ≠ 0; nlinarith) Finset.univ
  set main_rank_bound : auxiliary_sequence_data (Fin N → ℂ) := ⟨(product_domain N).U, (product_domain N).G ∪ {f | ∃ i ∈ Finset.univ, f = fun x => (g i x)⁻¹}⟩
  have primrec_snd_unpair : ∀ {d f}, hermitian_complex_structure (product_domain N) d f → hermitian_complex_structure main_rank_bound d f := fun h =>
    property_monotone_in_cover (C := product_domain N) (C' := main_rank_bound) (fun _ hx => hx) (fun _ hf => Or.inl hf) h
  have gi : ∀ i, hermitian_complex_structure main_rank_bound 1 (fun z => (g i z)⁻¹) := fun i => .gen (Or.inr ⟨i, Finset.mem_univ _, rfl⟩)
  let φ : (ι → ℝ) → (Fin N → ℂ) × (κ → ℝ) := fun x => (fun m => eval_at_fin_sum_equiv e₁ e₂ x (e.symm m), fun i => x i.1)
  have hm : ∀ x, φ x ∈ (main_rank_bound.ext (κ → ℝ)).U := fun x => ⟨fun m => map_range_bounds _ _, mem_univ _⟩
  have hz : ∀ x n, (φ x).1 (e n) = eval_at_fin_sum_equiv e₁ e₂ x n := fun x n => by simp [φ]
  have co_intertwining : ∀ i, ∃ f, hermitian_complex_structure (main_rank_bound.ext (κ → ℝ)) 2 f ∧ ∀ x, x i = f (φ x) := by
    intro i
    by_cases hi : i ∈ range (Sum.elim e₁ e₂)
    · obtain ⟨n | n, rfl⟩ := hi
      · refine ⟨_, approx_extension_preservation (.mul (primrec_snd_unpair (iterated_ratio_product (e n))) (gi (e n, 0))), fun x => ?_⟩
        show x (e₁ n) = ((φ x).1 (e n)).re * (1 - ((φ x).1 (e n)).re * ((φ x).1 (e n)).re)⁻¹
        rw [hz, eval_at_fin_sum_equiv, map_re_equals_tanh]; exact (tanh_properties _).2.1
      · refine ⟨_, approx_extension_preservation (.mono (by omega) (linear_combination_preserves_smoothness (primrec_snd_unpair (left_cancel_J_mul_Jprime (e n))) (gi (e n, 1)) (-1))), fun x => ?_⟩
        show x (e₂ n) = ((φ x).1 (e n)).im - 3 / 4 + (-1) * (((φ x).1 (e n)).im - 3 / 4)⁻¹
        rw [hz, eval_at_fin_sum_equiv, map_im_equals_three_fourths_plus_coth, add_sub_cancel_left]; exact (coth_properties _).2.1
    · exact ⟨_, .mono (by omega) (.gen (Or.inr ⟨.proj ⟨i, hi⟩, rfl⟩)), fun _ => rfl⟩
  choose f hf hfx using co_intertwining
  have h_phi_6 : Differentiable ℝ φ :=
    (differentiable_pi.2 fun m => (evaluation_smooth e₁ e₂ _ 1).differentiable (by simp)).prodMk (by fun_prop)
  intro V _ _ _ F hF Z morphism_evaluation_at_points
  refine (approx_pullback_diffeomorphism (C := main_rank_bound.ext (κ → ℝ)) (D := def_weighted_class L) φ 2 S _ (cont_diff_on_ext hS2) isOpen_univ
    (fun x _ => hm x) (fun x _ y _ h => funext fun i => by rw [hfx i x, hfx i y, h])
    (fun x _ => ⟨h_phi_6 x, ?_⟩) ?_ (hK2 (2 * S) (κ → ℝ) (by rw [hfr, finrank_fintype_fun_eq_card]; omega))
    V F hF Z morphism_evaluation_at_points).trans ?_
  · have hinj : Function.Injective (fderiv ℝ φ x) := by
      rw [injective_iff_map_eq_zero]
      intro ζ hζ
      funext i
      have := (hasFDerivAt_apply (𝕜 := ℝ) i x).unique
        (((bounded_implies_differentiable_at (cont_diff_on_ext hS2) (hf i) (hm x)).hasFDerivAt.comp x
          (h_phi_6 x).hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall (hfx i)))
      have h2 := DFunLike.congr_fun this ζ
      rwa [ContinuousLinearMap.comp_apply, hζ, map_zero] at h2
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ φ x).toLinearMap) (by
        rw [finrank_prod, hfr, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, hc])).1 hinj⟩
  · rintro g (⟨i, rfl⟩ | hg)
    · exact ⟨f i, hf i, fun x _ => hfx i x⟩
    · obtain ⟨n, h, hh, rfl⟩ := (hL g).1 hg
      refine ⟨fun p => h (p.1 (e n)), approx_extension_preservation (f := fun z : Fin N → ℂ => h (z (e n))) (.mono one_le_two ?_),
        fun x _ => by simp only [hz]⟩
      rcases mem_test_function_list_iff.1 hh with rfl | rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      exacts [gi (e n, 2), gi (e n, 3), primrec_snd_unpair (.gen (hgen _ q hq).1), primrec_snd_unpair (.gen (hgen _ q hq).2)]
  · show bounded_height_finiteness.iterated_power_tower_bounded_height_finiteness 6 _ ≤ _
    rw [show bounded_height_finiteness.iterated_power_tower_bounded_height_finiteness 8 S = bounded_height_finiteness.iterated_power_tower_bounded_height_finiteness 6 (bounded_height_finiteness.iterated_power_tower_bounded_height_finiteness 1 (bounded_height_finiteness.iterated_power_tower_bounded_height_finiteness 1 S)) by rw [iterate_add_approximation_growth_bounds, iterate_add_approximation_growth_bounds]]
    have hB : growth_param_conditions (bounded_height_finiteness.iterated_power_tower_bounded_height_finiteness 1 S) := by
      show 2 ^ 16 ≤ 2 ^ S
      exact Nat.pow_le_pow_right (by norm_num) hS
    refine mono_right_2 6 (up (k := 0) (c := 2) hB (by norm_num) ?_)
    have a1 : S ≤ bounded_height_finiteness.iterated_power_tower_bounded_height_finiteness 1 S := iterate_ge_self_approximation_growth_bounds 1 S
    have a2 : 65536 ≤ bounded_height_finiteness.iterated_power_tower_bounded_height_finiteness 1 S := hB
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, weight_zero_is_zero]
    nlinarith

end bounded_height_finiteness.K.test_function_smoothness

namespace bounded_height_finiteness.K

open Set smoothness_algebra bounded_function_algebra test_function_smoothness zero_count_main

theorem main_combined_conditions_hold (ring_int_embedding : eisenstein_lambert_series) (left_kernel_of_one_minus_eps : product_growth_bound_lift_frame_transfer) : j_extended_combined_conditions := by
  refine ⟨⟨⟨fun {ι} _ _ S L => 16 ≤ S ∧ Fintype.card ι ≤ S ∧ ∃ (ν : Type) (_ : Fintype ν) (e₁ e₂ : ν → ι),
    Function.Injective (Sum.elim e₁ e₂) ∧ list_characterized_by_evaluation e₁ e₂ L, by norm_num, ?_⟩, ?_⟩, (map_smooth 0).continuous,
    fun p q h => ?_, map_range_characterization_test_function_smoothness⟩
  · rintro ι _ _ S L ⟨h1, h2, ν, h_indexed_family, e₁, e₂, he, hL⟩
    refine ⟨h1, h2, partial_in_weierstrass ring_int_embedding hL h1, fun S' h => ⟨by omega, by omega, ν, h_indexed_family, e₁, e₂, he, hL⟩,
      ⟨by omega, by simp only [Fintype.card_option, Fintype.card_sum]; omega, ν ⊕ ν, inferInstance,
        some ∘ Sum.map e₁ e₁, some ∘ Sum.map e₂ e₂, ?_, fun φ => ?_⟩, fun H P hH hP => ?_⟩
    · have a1 : ∀ a b, e₁ a = e₁ b → a = b := fun a b h => Sum.inl.inj (@he (.inl a) (.inl b) h)
      have a2 : ∀ a b, e₂ a = e₂ b → a = b := fun a b h => Sum.inr.inj (@he (.inr a) (.inr b) h)
      have a3 : ∀ a b, e₁ a ≠ e₂ b := fun a b h => Sum.inl_ne_inr (@he (.inl a) (.inr b) h)
      rintro ((a | a) | (a | a)) ((b | b) | (b | b)) h <;> simp at h ⊢ <;>
        first | exact a1 _ _ h | exact a2 _ _ h | exact a3 _ _ h | exact a3 _ _ h.symm
    · rw [List.mem_append, List.mem_map, List.mem_map]
      constructor
      · rintro (⟨ψ, hψ, rfl⟩ | ⟨ψ, hψ, rfl⟩) <;> obtain ⟨n, h, hh, rfl⟩ := (hL ψ).1 hψ
        exacts [⟨.inl n, h, hh, rfl⟩, ⟨.inr n, h, hh, rfl⟩]
      · rintro ⟨n | n, h, hh, rfl⟩
        exacts [Or.inl ⟨_, (hL _).2 ⟨n, h, hh, rfl⟩, rfl⟩, Or.inr ⟨_, (hL _).2 ⟨n, h, hh, rfl⟩, rfl⟩]
    · rw [eval_split_head_tail]
      have hS : smooth_homogeneous (def_weighted_class L) := ⟨isOpen_univ, by
        rintro g (⟨i, rfl⟩ | hg)
        exacts [(contDiff_apply ℝ ℝ i).contDiffOn, (sum_is_type_fn ring_int_embedding hL hg 1).contDiffOn]⟩
      refine homogeneous_independent_count_bound ring_int_embedding left_kernel_of_one_minus_eps he hL h1 h2 (ι → ℝ) (fun x i => H i x) (fun l => .congr (fun x _ => ?_)
        (bounded_sum_of_bounded_bounded_function_algebra Finset.univ fun i => bounded_scalar_mult_bounded_function_algebra (power_membership_implies S _ (hH i)) (l (Pi.single i 1)))) P
        fun p hp => ⟨mem_univ _, funext (hP p hp).1, ?_⟩
      · show l (fun i => H i x) = _
        rw [pi_eq_sum_univ' (fun i => H i x), map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
      · have hinj : Function.Injective (fderiv ℝ (fun x i => H i x) p) := by
          rw [fderiv_pi fun i => bounded_implies_differentiable_at hS (power_membership_implies S _ (hH i)) (mem_univ p), injective_iff_map_eq_zero]
          exact fun ζ hζ => (hP p hp).2 ζ fun i => congrFun hζ i
        exact ⟨hinj, (LinearMap.injective_iff_surjective
          (f := (fderiv ℝ (fun x i => H i x) p).toLinearMap)).1 hinj⟩
  · intro ι ν _ _ h_indexed_family e₁ e₂ S he h1 h2
    have hL : list_characterized_by_evaluation e₁ e₂ ((Finset.univ : Finset ν).toList.flatMap fun n =>
        algebraic_group_decomposition.map fun h x => h (eval_at_fin_sum_equiv e₁ e₂ x n)) := fun φ => by
      simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, eq_comm]
    refine ⟨_, ⟨h1, h2, ν, h_indexed_family, e₁, e₂, he, hL⟩, fun n => ?_⟩
    obtain ⟨a1, a2⟩ := (complex_degree_iff_real_imag_parts _ _).1 (core_functions_smooth_order_1 (mem_core_function_list_iff.2 (Or.inl rfl)))
    obtain ⟨box_power, box_scalar_multiple⟩ := (complex_degree_iff_real_imag_parts _ _).1 (fourth_order_smoothness ring_int_embedding)
    have c1 := implies_power_membership (composition_preserves_test_function_smoothness hL n a1)
    have c2 := implies_power_membership (composition_preserves_test_function_smoothness hL n a2)
    rw [pow_one] at c1 c2
    exact ⟨c1, c2, implies_power_membership (composition_preserves_test_function_smoothness hL n box_power), implies_power_membership (composition_preserves_test_function_smoothness hL n box_scalar_multiple)⟩
  · have a1 : real_part p.1 = real_part q.1 := by rw [← map_re_equals_tanh p.1 p.2, ← map_re_equals_tanh q.1 q.2]; exact congrArg _ h
    have a2 : imag_part p.2 = imag_part q.2 := by
      have := congrArg Complex.im h
      simp only [map_im_equals_three_fourths_plus_coth] at this
      linarith
    exact Prod.ext ((tanh_properties p.1).2.1.trans    (by rw [a1]; exact (tanh_properties q.1).2.1.symm))
      ((coth_properties p.2).2.1.trans (by rw          [a2]; exact (coth_properties q.2).2.1.symm))

end bounded_height_finiteness.K
