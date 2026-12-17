import Mathlib
import Proofs.curve_decomposition_monotone

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K.cont_diff_preservation

open Metric Set Module Filter Topology smoothness_algebra

theorem pullback_preserves_approximation {X Y : Type} {C : matrix_inverse_data X} {D : matrix_inverse_data Y} (φ : Y → X) (hU : MapsTo φ D.U C.U)
    (hG : ∀ g ∈ C.G, (fun y => g (φ y)) ∈ D.G) {d : ℕ} {f : X → ℝ} (h : hermitian_complex_structure C d f) :
    hermitian_complex_structure D d (fun y => f (φ y)) := by
  induction h with
  | const c => exact .const c
  | gen hg => exact .gen (hG _ hg)
  | add _ _ h1 h2 => exact .add h1 h2
  | mul _ _ h1 h2 => exact .mul h1 h2
  | mono hle _ h1 => exact .mono hle h1
  | congr he _ h1 => exact .congr (fun x hx => he _ (hU hx)) h1

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem cont_diff_on_comp {C : matrix_inverse_data X} {D : matrix_inverse_data Y} (hC : smooth_homogeneous C) (hD : smooth_homogeneous D) : smooth_homogeneous (C.height_prod_le D) := by
  refine ⟨hC.1.prod hD.1, ?_⟩
  rintro h (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
  · exact (hC.2 g hg).comp contDiff_fst.contDiffOn fun p hp => hp.1
  · exact (hD.2 g hg).comp contDiff_snd.contDiffOn fun p hp => hp.2

theorem cont_diff_on_ext {C : matrix_inverse_data X} (hC : smooth_homogeneous C) : smooth_homogeneous (C.ext Y) := by
  refine ⟨hC.1.prod isOpen_univ, ?_⟩
  rintro h (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
  · exact (hC.2 g hg).comp contDiff_fst.contDiffOn fun p hp => hp.1
  · exact (l.contDiff.comp contDiff_snd).contDiffOn

theorem cont_diff_on_mul_smooth {C : matrix_inverse_data X} (hC : smooth_homogeneous C) {g : X → ℝ} (hg : ContDiffOn ℝ 1 g C.U) :
    smooth_homogeneous (C.unit_avoidance_subset g) := by
  refine ⟨hg.continuousOn.isOpen_inter_preimage hC.1 (isOpen_compl_singleton (x := (0 : ℝ))), ?_⟩
  rintro h (rfl | hh)
  · exact (hg.mono fun x hx => hx.1).inv fun x hx => hx.2
  · exact (hC.2 h hh).mono fun x hx => hx.1

theorem cont_diff_on_mono {C : matrix_inverse_data X} {α α' K : ℕ} {ξ : X → X →L[ℝ] X} {c : X → ℂ} (h : complex_factorization C α ξ K c)
    (hα : α ≤ α') : complex_factorization C α' ξ K c := by
  obtain ⟨μ, A, k, g, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := h.ex
  exact ⟨h.diff, μ, A, k, g, h1.trans hα, h2, h3, fun e => vector_smoothness_degree_monotone (h4 e) hα,
    fun i => ⟨.mono hα (h5 i).1, (h5 i).2⟩, reduction_coordinate_height_dichotomy⟩

def swap_flag (X W : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ((X × W) × (ℂ × ℂ)) ≃L[ℝ] (((X × ℂ) × W) × ℂ) where
  toFun p := (((p.1.1, p.2.1), p.1.2), p.2.2)
  invFun q := ((q.1.1.1, q.1.2), (q.1.1.2, q.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end bounded_height_finiteness.K.cont_diff_preservation

namespace bounded_height_finiteness.K

open Metric Set Module Filter Topology smoothness_algebra cont_diff_preservation

theorem eight_dim_index_conclusion (h1 : adjoin_range_T) (h_abs_bound_3 : zero_bound_transfer) (h2b : implicit_function_bound) (c_lt_two_pow : frame_transfer_lift_frame_transfer) (h7 : ackermann_lower_bound_7) : eight_dim_index := by
  classical
  intro X _ _ _ C D K b ξ η r g c hK hb hN hD hr hg h_param_bound_5 hFI hc h_uniform_zero_bound M W _ _ _ hM V _ _ _ F hF Z one_point_weighted_sum_probabilistic_independence_bounds
  set Dg : matrix_inverse_data (ℂ × ℂ) := ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).unit_avoidance_subset g).G⟩ with h_valuation_bound_5
  have hSP := cont_diff_on_comp hN.smooth hD
  have hS0 : smooth_homogeneous ((C.height_prod_le D).ext W) := cont_diff_on_ext hSP
  have hS1 : smooth_homogeneous (((C.height_prod_le D).ext W).ext ℂ) := cont_diff_on_ext hS0
  have hK0 : uniform_zero_bound ((C.height_prod_le D).ext W) b := (h_abs_bound_3 _ W (C.height_prod_le D) ⟨univ, ∅⟩ b).2.1 hSP h_uniform_zero_bound
  have hK1 : uniform_zero_bound (((C.height_prod_le D).ext W).ext ℂ) b := (h_abs_bound_3 _ ℂ _ D b).2.1 hS0 hK0
  have hg1 : hermitian_complex_structure (((C.height_prod_le D).ext W).ext ℂ) 2 (fun q => g (q.1.1.2, q.2)) := by
    refine pullback_preserves_approximation (C := D.ext ℂ) (D := ((C.height_prod_le D).ext W).ext ℂ) (fun q : ((X × ℂ) × W) × ℂ => (q.1.1.2, q.2))
      (fun q hq => ⟨hq.1.1.2, mem_univ _⟩) ?_ hg
    rintro h (⟨f, hf, rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl ⟨_, Or.inl ⟨_, Or.inr ⟨f, hf, rfl⟩, rfl⟩, rfl⟩
    · exact Or.inr ⟨l, rfl⟩
  have hK2 := (h2b _ _ b 2 hS1).2.1 _ hg1 hK1
  have hS2 := cont_diff_on_mul_smooth hS1 ((h1 _ _).1 hS1 ℝ 2 _ (scalar_smooth_implies_vector_smooth h1 hg1))
  have h_cross_ratio := (c_lt_two_pow X W C 30 ξ (by norm_num) hN).2.1
  obtain ⟨hN', hn_bound⟩ := (c_lt_two_pow _ _ (C.ext W) 30 _ (by norm_num) h_cross_ratio).2.2 Dg η h_param_bound_5
  have hK' : uniform_zero_bound ((C.ext W).height_prod_le Dg) (fun m => b (1 * m + 2 + 3)) := by
    refine (h_abs_bound_3 _ _ _ ((C.ext W).height_prod_le Dg) _).1 (swap_flag X W) 1 le_rfl hS2 hN'.smooth.1
      (fun p hp => ⟨⟨⟨⟨hp.1.1, hp.2.1⟩, mem_univ _⟩, mem_univ _⟩, hp.2.2.ne'⟩)
      (swap_flag X W).injective.injOn (fun p _ => ⟨(swap_flag X W).differentiableAt, by
        rw [(swap_flag X W).fderiv]; exact (swap_flag X W).bijective⟩) ?_ hK2
    rintro h (⟨_, (⟨f, hf, rfl⟩ | ⟨l, rfl⟩), rfl⟩ | ⟨_, (rfl | ⟨f, hf, rfl⟩ | ⟨l, rfl⟩), rfl⟩)
    · exact ⟨_, .gen (Or.inr (Or.inl ⟨_, Or.inl ⟨_, Or.inl ⟨f, hf, rfl⟩, rfl⟩, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr (Or.inl ⟨_, Or.inr ⟨l, rfl⟩, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inl rfl), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr (Or.inl ⟨_, Or.inl ⟨_, Or.inr ⟨f, hf, rfl⟩, rfl⟩, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr (Or.inr ⟨l, rfl⟩)), fun _ _ => rfl⟩
  have spectrum_map_composition : weakly_constructible (((C.height_prod_le D).ext W).val_adjugate fun x => r x.1.2) M F := by
    intro l
    refine property_monotone_in_cover (C := (C.height_prod_le (D.val_adjugate r)).ext W)
      (C' := ((C.height_prod_le D).ext W).val_adjugate fun x => r x.1.2) (fun x hx => hx) ?_ (hF l)
    rintro h (⟨_, (⟨f, hf, rfl⟩ | ⟨_, (rfl | rfl | hf), rfl⟩), rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, Or.inl ⟨f, hf, rfl⟩, rfl⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨_, Or.inr ⟨_, hf, rfl⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))
  obtain ⟨F', hF', h_le_hi⟩ := (h2b _ _ b M hS0).2.2 _ V F spectrum_map_composition
  have h_weakly_constructible_2 : weakly_constructible ((C.ext W).height_prod_le Dg) (M + 30) (fun p => F' (swap_flag X W p)) := by
    intro l
    refine .mono (by omega) (pullback_preserves_approximation (C := ((C.height_prod_le D).ext W).ext ℂ) (D := (C.ext W).height_prod_le Dg) (swap_flag X W)
      (fun p hp => ⟨⟨⟨hp.1.1, hp.2.1⟩, mem_univ _⟩, mem_univ _⟩) ?_ (hF' l))
    rintro h (⟨_, (⟨_, (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩), rfl⟩ | ⟨l, rfl⟩), rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl ⟨_, Or.inl ⟨f, hf, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, Or.inr (Or.inl ⟨f, hf, rfl⟩), rfl⟩
    · exact Or.inl ⟨_, Or.inr ⟨l, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, Or.inr (Or.inr ⟨l, rfl⟩), rfl⟩
  set ι : (X × ℂ) × W → (X × W) × (ℂ × ℂ) := fun x => (swap_flag X W).symm (x, r x.1.2) with hι
  have h_injective_8 : Function.Injective ι := fun x y h =>
    congrArg Prod.fst ((swap_flag X W).symm.injective h)
  have hfr : finrank ℝ ((X × W) × (ℂ × ℂ)) = finrank ℝ ((X × ℂ) × W) + 2 := by
    simp only [finrank_prod, Complex.finrank_real_complex]; omega
  have hres := h7 _ V ((C.ext W).height_prod_le Dg) (M + 30) K _ _ (fun p => c p.2) (fun p => F' (swap_flag X W p))
    (Z.image ι) (by omega) hK (by rw [hfr, finrank_prod]; omega) (fun _ _ h => hb (by omega)) hK'
    (condition_monotone_in_alpha hN' (by omega)) (cont_diff_on_mono (hn_bound K c hFI) (by omega)) h_weakly_constructible_2 ?_
  · rw [Finset.card_image_of_injective _ h_injective_8] at hres
    refine hres.trans (Nat.mul_le_mul_left _ (hb ?_))
    have eval_sum_result : 1 ≤ (M + 30) ^ 10 := Nat.one_le_pow _ _ (by omega)
    have : 30 * (M + 30) ^ 10 ≤ (M + 30) ^ 11 := by
      rw [pow_succ' (M + 30) 10]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  intro p hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨hxU, hx0, hxb⟩ := one_point_weighted_sum_probabilistic_independence_bounds x hx
  have hxu_2 : x ∈ ((C.height_prod_le D).ext W).U := hxU
  have hz : x.1.2 ∈ D.U := hxU.1.2
  have hpU : ι x ∈ ((C.ext W).height_prod_le Dg).U := ⟨⟨hxU.1.1, mem_univ _⟩, hz, (hc _ hz).1⟩
  refine ⟨hpU, Prod.ext ((h_le_hi x hxu_2).symm.trans hx0) (hc _ hz).2.1, ?_⟩
  have vec_val_fin_to_nat_valued := (smooth_implies_differentiable_smoothness_algebra h1 hN'.smooth h_weakly_constructible_2 hpU).hasFDerivAt
  have col_dot_symm : DifferentiableAt ℝ (fun p : (X × W) × (ℂ × ℂ) => c p.2) (ι x) :=
    ((hn_bound K c hFI).diff.differentiableOn one_ne_zero).differentiableAt (hN'.smooth.1.mem_nhds hpU)
  have height_data_distance : DifferentiableAt ℝ (fun y : (X × ℂ) × W => r y.1.2) x :=
    ((hr.differentiableOn one_ne_zero).differentiableAt (hD.1.mem_nhds hz)).comp x (by fun_prop)
  have decidable_eq : HasFDerivAt ι (((swap_flag X W).symm : _ →L[ℝ] _).comp ((ContinuousLinearMap.id ℝ _).prod
      (fderiv ℝ (fun y : (X × ℂ) × W => r y.1.2) x))) x :=
    (swap_flag X W).symm.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk height_data_distance.hasFDerivAt)
  have aux_result := hS0.1.mem_nhds hxu_2
  have e1 := ((vec_val_fin_to_nat_valued.comp x decidable_eq).congr_of_eventuallyEq (f₁ := F)
    (mem_of_superset aux_result fun y hy => h_le_hi y hy)).fderiv
  have e2 := ((col_dot_symm.hasFDerivAt.comp x decidable_eq).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℂ))
    (mem_of_superset aux_result fun y hy => (hc _ hy.1.2).2.1.symm)).unique (hasFDerivAt_const 0 x)
  have disjoint_complement_and_subgroup : HasFDerivAt (fun y : ℂ => (swap_flag X W).symm (x, y)) (((swap_flag X W).symm : _ →L[ℝ] _).comp
      (ContinuousLinearMap.inr ℝ ((X × ℂ) × W) ℂ)) (r x.1.2) :=
    (swap_flag X W).symm.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right x _)
  have g_inverse_lipschitz : fderiv ℝ (fun y => c (x.1.2, y)) (r x.1.2) = _ :=
    (HasFDerivAt.comp (r x.1.2) (f := fun y : ℂ => (swap_flag X W).symm (x, y)) col_dot_symm.hasFDerivAt disjoint_complement_and_subgroup).fderiv
  have hinj : Function.Injective
      (fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => (F' (swap_flag X W p), c p.2)) (ι x)) := by
    rw [(vec_val_fin_to_nat_valued.prodMk col_dot_symm.hasFDerivAt).fderiv, injective_iff_map_eq_zero]
    intro ζ hζ
    obtain ⟨⟨z, y⟩, rfl⟩ := (swap_flag X W).symm.surjective ζ
    set y' := fderiv ℝ (fun y : (X × ℂ) × W => r y.1.2) x z with hy'
    have h_frobenius_defect_eq : (swap_flag X W).symm (z, y) = (swap_flag X W).symm (z, y') + (swap_flag X W).symm (0, y - y') := by
      rw [← map_add]; simp
    have matrix_right_inverse : fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => c p.2) (ι x) ((swap_flag X W).symm (z, y')) = 0 :=
      DFunLike.congr_fun e2 z
    have matrix_left_inverse : fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => c p.2) (ι x) ((swap_flag X W).symm (z, y)) = 0 :=
      congrArg Prod.snd hζ
    rw [h_frobenius_defect_eq, map_add, matrix_right_inverse, zero_add] at matrix_left_inverse
    have unit_shift_lemma : y - y' = 0 := (hc _ hz).2.2.1 (by rw [g_inverse_lipschitz, map_zero]; exact matrix_left_inverse)
    have pair_four_eq_neg_2 : y = y' := sub_eq_zero.1 unit_shift_lemma
    have K_difference_in_span : z = 0 := hxb.1 (by
      rw [e1, map_zero]
      have := congrArg Prod.fst hζ
      rw [pair_four_eq_neg_2] at this
      exact this)
    rw [pair_four_eq_neg_2, hy', K_difference_in_span, map_zero]
    exact map_zero _
  have hV : finrank ℝ ((X × ℂ) × W) = finrank ℝ V :=
    (LinearEquiv.ofBijective (fderiv ℝ F x).toLinearMap hxb).finrank_eq
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => (F' (swap_flag X W p), c p.2)) (ι x)).toLinearMap)
    (by rw [hfr, hV, finrank_prod, Complex.finrank_real_complex])).1 hinj⟩

end bounded_height_finiteness.K
