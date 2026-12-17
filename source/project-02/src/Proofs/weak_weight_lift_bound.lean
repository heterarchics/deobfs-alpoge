module

public import Auxiliary.multilinear_expansion_distance

@[expose] public section

open Finset cone_color_count place_type_measure_minkowski_constructions

namespace entropy_decomposition_determinant.main_implication_framework

set_option linter.unusedSectionVars false

variable {K V J : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J] [DecidableEq J]

structure weak_weight_structure (φ : poly_functional K V → ℝ) (𝒲 : Set (poly_functional K (V ⊕ J) × ℝ)) : Prop where
  one : (1, 1) ∈ 𝒲
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, (w.1 * w'.1, w.2 * w'.2) ∈ 𝒲
  pos : ∀ w ∈ 𝒲, 0 < w.2
  le : ∀ w ∈ 𝒲, ∀ f, φ (pairwise_sup_bound (multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 f w.1.f)) ≤ w.2

noncomputable def lift (φ : poly_functional K V → ℝ) (𝒲 : Set (poly_functional K (V ⊕ J) × ℝ)) (U : poly_functional K (V ⊕ J)) : ℝ :=
  sSup {r | ∃ w ∈ 𝒲, ∃ f, r = φ (pairwise_sup_bound (multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 f (add_params U.f w.1.f))) / w.2}

variable {φ : poly_functional K V → ℝ} {𝒲 : Set (poly_functional K (V ⊕ J) × ℝ)}

theorem weak_weight_structure.small (hw : weak_weight_structure φ 𝒲) (h : multiplicative_submultiplicative φ) (U : poly_functional K (V ⊕ J)) (hU : U ≼ 1) {w} (hm : w ∈ 𝒲) (f) :
    φ (pairwise_sup_bound (multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 f (add_params U.f w.1.f))) ≤ w.2 := by
  obtain ⟨f', hf⟩ := preserves_relation_under_expansion ((hU.mul (approximation_data_structure_inner_product_convergence.id_2 w.1.f)).trans (approximation_data_structure_inner_product_convergence.sub' (fun _ s => s.2) fun x => one_mul _)) f
  exact (h.residue_map_abbrev hf).trans (hw.le w hm f')

theorem weak_weight_structure.lift_bound (hw : weak_weight_structure φ 𝒲) (h : multiplicative_submultiplicative φ) (U : poly_functional K (V ⊕ J)) {w} (hm : w ∈ 𝒲) (f) :
    φ (pairwise_sup_bound (multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 f (add_params U.f w.1.f))) ≤ lift φ 𝒲 U * w.2 := by
  classical
  rw [← div_le_iff₀ (hw.pos w hm)]
  refine le_csSup ⟨Fintype.card (V ⊕ J → U.X), ?_⟩ ⟨w, hm, f, rfl⟩
  rintro _ ⟨w, hm, f, rfl⟩
  rw [div_le_iff₀ (hw.pos w hm)]
  refine h.norm_sum_le_sup (fun y => multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 f (add_params (fun x => if x = y then U.f y else 0) w.1.f)) (fun x => ?_)
    fun y => hw.small h (pairwise_sup_bound fun x => if x = y then U.f y else 0) ?_ hm f
  · simp only [multilinear_expansion_multilinear_expansion_and_weighted_bounds_2, add_params]
    rw [sum_comm]
    simp
  · convert indicator_relation U.f y (1 : poly_functional K (V ⊕ J)).f (fun _ => ()) one_ne_zero

theorem weak_weight_structure.lift_le_of_bound (hw : weak_weight_structure φ 𝒲) (U : poly_functional K (V ⊕ J)) {b : ℝ}
    (H : ∀ w ∈ 𝒲, ∀ f, φ (pairwise_sup_bound (multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 f (add_params U.f w.1.f))) ≤ b * w.2) : lift φ 𝒲 U ≤ b := by
  refine csSup_le ⟨_, _, hw.one, 0, rfl⟩ ?_
  rintro _ ⟨w, hm, f, rfl⟩
  rw [div_le_iff₀ (hw.pos w hm)]
  exact H w hm f

theorem weak_weight_structure.norm_closure (hw : weak_weight_structure φ 𝒲) (h : multiplicative_submultiplicative φ) : subadditive_monotone_functional (lift φ 𝒲) where
  mono S T H := hw.lift_le_of_bound _ fun w hm f => by
    obtain ⟨f', hf⟩ := preserves_relation_under_expansion (H.mul (approximation_data_structure_inner_product_convergence.id_2 w.1.f)) f
    exact (h.residue_map_abbrev hf).trans (hw.lift_bound h T hm f')
  add X _ F G := hw.lift_le_of_bound _ fun w hm f => by
    have : multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 f (add_params (F + G) w.1.f) = multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 f (add_params F w.1.f) + multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 f (add_params G w.1.f) :=
      funext fun x => by simp [multilinear_expansion_multilinear_expansion_and_weighted_bounds_2, add_params, add_mul, mul_add, sum_add_distrib]
    refine le_trans (le_of_eq (congrArg (fun t => φ (pairwise_sup_bound t)) this)) ((h.add _ _ _).trans ?_)
    linarith [hw.lift_bound h (pairwise_sup_bound F) hm f, hw.lift_bound h (pairwise_sup_bound G) hm f]
  zero X _ := by
    refine le_antisymm (hw.lift_le_of_bound _ fun w hm f => ?_) ?_
    · have : multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 f (add_params (0 : (V ⊕ J → X) → K) w.1.f) = 0 := funext fun x => by simp [multilinear_expansion_multilinear_expansion_and_weighted_bounds_2, add_params]
      exact le_trans (le_of_eq (congrArg (fun t => φ (pairwise_sup_bound t)) this)) (by simp [h.zero])
    · simpa using (h.nonneg_order_subring _).trans (hw.lift_bound h _ hw.one 0)

theorem weak_weight_structure.lift_one_is_one (hw : weak_weight_structure φ 𝒲) (h : multiplicative_submultiplicative φ) : lift φ 𝒲 1 = 1 := by
  refine le_antisymm (hw.lift_le_of_bound _ fun w hm f => by simpa using hw.small h 1 (approximation_data_structure_inner_product_convergence.id_2 _) hm f) ?_
  have := hw.lift_bound h 1 hw.one fun _ _ => 1
  rw [mul_one] at this
  refine (h.lam_ge_1 _ (fun _ => ((), ())) ?_).trans this
  show (∑ t : J → Unit × Unit, (∏ j, 1 : K) * (1 * 1)) ≠ 0
  simp

theorem weak_weight_structure.lift_mul_le (hw : weak_weight_structure φ 𝒲) (h : multiplicative_submultiplicative φ) {w} (hm : w ∈ 𝒲) (U : poly_functional K (V ⊕ J)) :
    lift φ 𝒲 (w.1 * U) ≤ w.2 * lift φ 𝒲 (1 * U) := by
  refine hw.lift_le_of_bound _ fun w' hm' f => ?_
  obtain ⟨f', hf⟩ := preserves_relation_under_expansion (S := add_params (add_params w.1.f U.f) w'.1.f)
    (T := add_params (add_params (1 : poly_functional K (V ⊕ J)).f U.f) (add_params w.1.f w'.1.f))
    (approximation_data_structure_inner_product_convergence.sub' (fun _ s => (((), s.1.2), s.1.1, s.2)) fun x => by
      show _ * _ * _ = 1 * _ * (_ * _)
      ring) f
  refine (h.residue_map_abbrev hf).trans ((hw.lift_bound h (1 * U) (hw.mul w hm w' hm') f').trans (le_of_eq ?_))
  ring

theorem weak_weight_structure.lift_inclusion_le (hw : weak_weight_structure φ 𝒲) (h : multiplicative_submultiplicative φ) (T : poly_functional K V) (U : poly_functional K (V ⊕ J)) :
    lift φ 𝒲 (pairwise_sup_bound (restrict_to_left_component J T.f) * U) ≤ φ T * lift φ 𝒲 (1 * U) := by
  refine hw.lift_le_of_bound _ fun w hm f => ?_
  obtain ⟨f', hf⟩ := preserves_relation_under_expansion (T := add_params (restrict_to_left_component J T.f) (add_params (1 * U).f w.1.f)) (S := add_params (add_params (restrict_to_left_component J T.f) U.f) w.1.f)
    (approximation_data_structure_inner_product_convergence.sub' (fun _ s => (s.1.1, ((), s.1.2), s.2)) fun x => by
      show _ * _ * _ = _ * (1 * _ * _)
      rw [one_mul, mul_assoc]) f
  refine (h.residue_map_abbrev hf).trans ?_
  rw [expansion_restriction_commute, h.mul', mul_assoc]
  exact mul_le_mul_of_nonneg_left (hw.lift_bound h _ hm _) (h.nonneg_order_subring _)

theorem weak_weight_structure.lift_inclusion_ge (hw : weak_weight_structure φ 𝒲) (h : multiplicative_submultiplicative φ) (T : poly_functional K V) (U : poly_functional K (V ⊕ J)) :
    φ T * lift φ 𝒲 (1 * U) ≤ lift φ 𝒲 (pairwise_sup_bound (restrict_to_left_component J T.f) * U) := by
  classical
  rcases (h.nonneg_order_subring T).eq_or_lt with h0 | h0
  · simpa [← h0] using (hw.norm_closure h).nonneg_order_subring _
  have hT : T.f ≠ 0 := fun e => by
    have : φ T = 0 := (congrArg (fun t => φ (pairwise_sup_bound t)) e).trans (h.zero _)
    exact h0.ne' this
  obtain ⟨t, -⟩ := Function.ne_iff.1 hT
  rw [← le_div_iff₀' h0]
  refine hw.lift_le_of_bound _ fun w hm f => ?_
  obtain ⟨f', hf⟩ := preserves_relation_under_expansion (S := add_params (restrict_to_left_component J T.f) (add_params (1 * U).f w.1.f)) (T := add_params (add_params (restrict_to_left_component J T.f) U.f) w.1.f)
    (approximation_data_structure_inner_product_convergence.sub' (fun _ s => ((s.1, s.2.1.2), s.2.2)) fun x => by
      show _ * (1 * _ * _) = _ * _ * _
      rw [one_mul, mul_assoc]) fun j s => if s.1 = t default then f j s.2 else 0
  have := (h.residue_map_abbrev hf).trans (hw.lift_bound h (pairwise_sup_bound (restrict_to_left_component J T.f) * U) hm f')
  rw [expansion_restriction_commute, h.mul'] at this
  rw [div_mul_eq_mul_div, le_div_iff₀' h0]
  simpa using this

theorem weak_weight_structure.extension_exists (hw : weak_weight_structure φ 𝒲) (h : multiplicative_submultiplicative φ) : ∃ φ' : poly_functional K (V ⊕ J) → ℝ, multiplicative_submultiplicative φ' ∧
    (∀ w ∈ 𝒲, φ' w.1 ≤ w.2) ∧ ∀ T : poly_functional K V, φ' (pairwise_sup_bound (restrict_to_left_component J T.f)) = φ T := by
  obtain ⟨φ', h', H⟩ := (hw.norm_closure h).span_scaled_image (hw.lift_one_is_one h)
    {r | (∃ w ∈ 𝒲, r = (1, w.1, w.2, 1)) ∨ ∃ T : poly_functional K V, r = (φ T, 1, 1, pairwise_sup_bound (restrict_to_left_component J T.f)) ∨
      r = (1, pairwise_sup_bound (restrict_to_left_component J T.f), φ T, 1)} (by
      rintro _ (⟨w, hm, rfl⟩ | ⟨T, rfl | rfl⟩) U <;> rw [one_mul]
      exacts [hw.lift_mul_le h hm U, hw.lift_inclusion_ge h T U, hw.lift_inclusion_le h T U])
  refine ⟨φ', h', fun w hm => by simpa [h'.one] using H _ (.inl ⟨w, hm, rfl⟩), fun T => le_antisymm ?_ ?_⟩
  · simpa [h'.one] using H _ (.inr ⟨T, .inr rfl⟩)
  · simpa [h'.one] using H _ (.inr ⟨T, .inl rfl⟩)

theorem finite_type_weighted_sum_property {X : Type} [Fintype X] (f : J → X → K) (W : (V ⊕ J → X) → K) : approximation_data_structure_inner_product_convergence (restrict_to_left_component J (multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 f W)) W := by
  classical
  refine ⟨fun v a b => v.elim (fun _ => if b = a then 1 else 0) fun j => f j b, fun x => ?_⟩
  rw [← (Equiv.sumArrowEquivProdArrow V J X).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_single fun v => x (.inl v)]
  · refine sum_congr rfl fun t _ => ?_
    rw [Fintype.prod_sum_type]
    show _ = (∏ v, if x (.inl v) = x (.inl v) then 1 else 0) * (∏ j, f j (t j)) *
      W (Sum.elim (fun v => x (.inl v)) t)
    simp
  · intro y hy
    obtain ⟨v, frame_derivative_formula⟩ := Function.ne_iff.1 hy
    refine sum_eq_zero fun t _ => ?_
    rw [prod_eq_zero (mem_univ (Sum.inl v)) (ite_eq_right frame_derivative_formula), zero_mul]

end entropy_decomposition_determinant.main_implication_framework
