import Proofs.number_field_root_counting

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.valuation_compatible_data
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem swap_preserves_root_multiplicity {L : Type} [Field L] (G : L[X][X]) (n : ℕ) : ∀ v, fundamental_strip G n v → fundamental_strip (swap G) n v := by
  induction n with
  | zero => exact fun v _ => iterated_splitting_base _ v
  | succ n ih =>
    intro v h
    rw [iterated_splitting_succ] at h ⊢
    rw [Bivariate.swap_swap_apply]
    exact ⟨h.2.1, h.1, fun r hr => ih r (h.2.2.2 r hr), fun r hr => ih r (h.2.2.1 r hr)⟩

private theorem ev_multiplicative {L : Type} [Field L] {G H : L[X][X]} (h : G ∣ H) {z : L × L} (hz : ev G z = 0) : ev H z = 0 := by
  obtain ⟨R, rfl⟩ := h
  unfold ev at hz ⊢
  rw [evalEval_mul, hz, zero_mul]

theorem bilinear_vanishing_main_implication : place_weight_symmetry → box_properties → monomial_decomposition → weighted_finsupp_sum_def → no_good_approximation_exists → bilinear_vanishing_from_condition := by
  intro place_weight_sym box_properties_2 main_classification_result e1 opaque_ten_hypothesis_implication_chain K L _ _ _ _ S relation_data_fast_growing_bounds_algebraic height_product_bound
  have one : ∀ (S : mirror_pair_structure K L) (relation_data_fast_growing_bounds_algebraic product_finite_type : L[X][X]), S.exact_normal_structure relation_data_fast_growing_bounds_algebraic → S.factor_with_large_zero_set relation_data_fast_growing_bounds_algebraic product_finite_type → bivariate_swap_nat_degree product_finite_type = 1 := by
    intro S relation_data_fast_growing_bounds_algebraic product_finite_type hp hh
    obtain ⟨ρ, hρ⟩ := e1 K L S relation_data_fast_growing_bounds_algebraic product_finite_type hp.1 hh
    by_contra h
    exact opaque_ten_hypothesis_implication_chain K L S relation_data_fast_growing_bounds_algebraic product_finite_type product_finite_type ρ ρ ⟨hp, hh, hh, hρ, hρ, le_rfl, (mul_comm _ _).le, fun h' => h h'.1⟩
  have swap_flag := fun G : L[X][X] => box_properties_2 L S.P.m S.P.m 0 0 G 0
  have lie_tangent_space : ∀ (G : L[X][X]) (x y : L), ev (swap G) (y, x) = ev G (x, y) := fun G x y => (swap_flag G).2.2.2.2.2.2.1 (x, y)
  obtain ⟨Λ', hΛ⟩ := place_weight_sym K L S.s S.s' S.P.p₀ S.Λ
  let S' : mirror_pair_structure K L := ⟨S.P, S.U, S.s', S.s, Λ', S.A', S.A, S.X, S.t, S.hD, S.hU, hΛ ▸ S.hwt, S.hX, S.fits', S.structure_property_gamma⟩
  have h_exact_normal : S'.exact_normal_structure (swap relation_data_fast_growing_bounds_algebraic) :=
    ⟨⟨by simpa using height_product_bound.1.1, (swap_flag relation_data_fast_growing_bounds_algebraic).2.2.2.1.1 height_product_bound.1.2.1, fun x hx =>
      ⟨(lie_tangent_space relation_data_fast_growing_bounds_algebraic _ _).trans (height_product_bound.1.2.2 x hx).1, (lie_tangent_space relation_data_fast_growing_bounds_algebraic _ _).trans (height_product_bound.1.2.2 x hx).2⟩⟩,
      fun x hx => ⟨swap_preserves_root_multiplicity _ _ _ (height_product_bound.2 x hx).2, swap_preserves_root_multiplicity _ _ _ (height_product_bound.2 x hx).1⟩⟩
  have one' : ∀ product_finite_type, S.factor_with_large_zero_set relation_data_fast_growing_bounds_algebraic product_finite_type → bivariate_nat_degree product_finite_type = 1 := by
    intro product_finite_type hh
    rw [← (swap_flag product_finite_type).2.2.2.2.2.2.2.1]
    refine one S' (swap relation_data_fast_growing_bounds_algebraic) (swap product_finite_type) h_exact_normal ⟨(swap_flag product_finite_type).2.2.2.2.2.2.2.2.2.1 _ hh.1, _root_.map_dvd swap hh.2.1, ?_⟩
    refine hh.2.2.trans_le (card_le_card fun x hx => ?_)
    exact mem_filter.2 ⟨(mem_filter.1 hx).1, (lie_tangent_space product_finite_type _ _).trans (mem_filter.1 hx).2⟩
  have assoc : ∀ O₁ O₂, S.factor_with_large_zero_set relation_data_fast_growing_bounds_algebraic O₁ → S.factor_with_large_zero_set relation_data_fast_growing_bounds_algebraic O₂ → Associated O₁ O₂ := by
    intro O₁ O₂ h₁ h₂
    obtain ⟨ρ₁, r₁⟩ := e1 K L S relation_data_fast_growing_bounds_algebraic O₁ height_product_bound.1 h₁
    obtain ⟨ρ₂, r₂⟩ := e1 K L S relation_data_fast_growing_bounds_algebraic O₂ height_product_bound.1 h₂
    have a₁ := one S relation_data_fast_growing_bounds_algebraic O₁ height_product_bound h₁
    have a₂ := one S relation_data_fast_growing_bounds_algebraic O₂ height_product_bound h₂
    have b₁ := one' O₁ h₁
    have b₂ := one' O₂ h₂
    by_contra h
    rcases le_total ρ₁ ρ₂ with r | r
    · exact opaque_ten_hypothesis_implication_chain K L S relation_data_fast_growing_bounds_algebraic O₁ O₂ ρ₁ ρ₂ ⟨height_product_bound, h₁, h₂, r₁, r₂, r, by rw [a₁, a₂, b₁, b₂], fun h' => h h'.2⟩
    · exact opaque_ten_hypothesis_implication_chain K L S relation_data_fast_growing_bounds_algebraic O₂ O₁ ρ₂ ρ₁ ⟨height_product_bound, h₂, h₁, r₂, r₁, r, by rw [a₁, a₂, b₁, b₂], fun h' => h h'.2.symm⟩
  obtain ⟨F, hF, cover, hfac⟩ := (main_classification_result L S.P.m relation_data_fast_growing_bounds_algebraic height_product_bound.1.1 height_product_bound.1.2.1).1
  have hm := S.P.m_ge_three
  have hN : S.P.m ≤ S.P.N := by
    have hM' : 0 < S.P.M' := lt_of_lt_of_le (by have := S.P.hQ; have := S.P.hD; positivity) S.P.hM'
    refine le_trans ?_ S.P.hN
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    have : S.P.m ≤ S.P.m ^ 3 := Nat.le_self_pow three_ne_zero _
    omega
  have local_factor_ld : ((F.filter fun product_finite_type => ¬ S.factor_with_large_zero_set relation_data_fast_growing_bounds_algebraic product_finite_type).biUnion S.on).card ≤ 2 * S.P.m * S.P.N := by
    refine (card_biUnion_le_card_mul _ _ S.P.N fun product_finite_type hO => ?_).trans
      (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hF))
    obtain ⟨hO, hn⟩ := mem_filter.1 hO
    by_contra hc
    push Not at hc
    have inj : Function.Injective S.bound_sum_involving_T6 := fun a b h => S.s.injective (congrArg Prod.fst h)
    refine hn ⟨(hfac product_finite_type hO).2 ((S.on product_finite_type).image S.bound_sum_involving_T6) ?_ ?_ ?_ ?_, (hfac product_finite_type hO).1, hc⟩
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact (mem_filter.1 hx).2
    · intro z hz z' hz' h
      obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_coe.1 hz)
      obtain ⟨x', -, rfl⟩ := mem_image.1 (mem_coe.1 hz')
      rw [S.s.injective h]
    · intro z hz z' hz' h
      obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_coe.1 hz)
      obtain ⟨x', -, rfl⟩ := mem_image.1 (mem_coe.1 hz')
      rw [S.s'.injective h]
    · rw [card_image_of_injective _ inj]; omega
  have homogeneous_independent_count_bound : ∀ X' : Finset K, (∀ product_finite_type, S.factor_with_large_zero_set relation_data_fast_growing_bounds_algebraic product_finite_type → S.on product_finite_type ⊆ X') → S.X.card ≤ X'.card + 2 * S.P.m * S.P.N := by
    intro X' h
    refine le_trans (card_le_card fun x hx => ?_) ((card_union_le X' _).trans (Nat.add_le_add_left local_factor_ld _))
    obtain ⟨product_finite_type, hO, hz⟩ := cover _ (height_product_bound.1.2.2 x hx).1
    have hon : x ∈ S.on product_finite_type := mem_filter.2 ⟨hx, hz⟩
    by_cases hh : S.factor_with_large_zero_set relation_data_fast_growing_bounds_algebraic product_finite_type
    · exact mem_union_left _ (h product_finite_type hh hon)
    · exact mem_union_right _ (mem_biUnion.2 ⟨product_finite_type, mem_filter.2 ⟨hO, hh⟩, hon⟩)
  by_cases hex : ∃ product_finite_type, S.factor_with_large_zero_set relation_data_fast_growing_bounds_algebraic product_finite_type
  · obtain ⟨product_finite_type, hO⟩ := hex
    obtain ⟨imaginary_part_det, dX⟩ := (box_properties_2 L 1 1 0 0 product_finite_type 0).2.2.2.2.2.1.1 ⟨(one S relation_data_fast_growing_bounds_algebraic product_finite_type height_product_bound hO).le, (one' product_finite_type hO).le⟩
    have e : product_finite_type = C (C ((product_finite_type.coeff 1).coeff 1) * X + C ((product_finite_type.coeff 1).coeff 0)) * X +
        C (C ((product_finite_type.coeff 0).coeff 1) * X + C ((product_finite_type.coeff 0).coeff 0)) := by
      rw [← eq_X_add_C_of_natDegree_le_one (dX 1), ← eq_X_add_C_of_natDegree_le_one (dX 0)]
      exact eq_X_add_C_of_natDegree_le_one imaginary_part_det
    refine ⟨(product_finite_type.coeff 1).coeff 1, (product_finite_type.coeff 0).coeff 1, (product_finite_type.coeff 1).coeff 0, (product_finite_type.coeff 0).coeff 0, ?_, S.on product_finite_type,
      filter_subset _ _, homogeneous_independent_count_bound _ fun O h x hx => mem_filter.2 ⟨(mem_filter.1 hx).1,
        ev_multiplicative (assoc O product_finite_type h hO).dvd (mem_filter.1 hx).2⟩, fun x hx => ?_⟩
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      rw [h₁, h₂, h₃, h₄] at e
      exact hO.1.1.ne_zero (by simpa using e)
    · have h := (mem_filter.1 hx).2
      rw [e] at h
      simp only [ev, mirror_pair_structure.bound_sum_involving_T6, evalEval_add, evalEval_mul, evalEval_C, evalEval_X, eval_add, eval_mul, eval_C,
        eval_X] at h
      linear_combination h
  · exact ⟨1, 0, 0, 0, fun h => one_ne_zero h.1, ∅, empty_subset _, homogeneous_independent_count_bound _ fun O h => absurd ⟨O, h⟩ hex,
      fun x hx => absurd hx (notMem_empty x)⟩

end height_comparison_framework.valuation_compatible_data
