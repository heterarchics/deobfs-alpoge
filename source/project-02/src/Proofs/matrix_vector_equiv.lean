import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

namespace symmetry_data_matrix_quadratic_forms_3

def vec_mul_equiv (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) : (Fin ρ → Ω) ≃ₗ[Ω] (Fin ρ → Ω) :=
  { Matrix.vecMulLinear m with
    invFun := (· ᵥ* m⁻¹)
    left_inv := fun v => by
      simp [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hm)]
    right_inv := fun v => by
      simp [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hm)] }

theorem vec_mul_equiv_apply (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (v : Fin ρ → Ω) :
    vec_mul_equiv m hm v = v ᵥ* m := rfl

theorem vec_mul_equiv_symm_apply (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (v : Fin ρ → Ω) :
    (vec_mul_equiv m hm).symm v = v ᵥ* m⁻¹ := rfl

theorem card_image_eq_card (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (ExtData Ω F ρ)) :
    value_group_s (d.image (ExtData.matrix_action m)) = value_group_s d := by
  funext V; simp [value_group_s, Finset.sup_image, Function.comp_def, ExtData.matrix_action]

theorem card_preserved_under_matrix_transform (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (ExtData Ω F ρ)) :
    sign_of_bool (d.image (ExtData.matrix_action m)) = sign_of_bool d := by
  funext V; simp [sign_of_bool, Finset.sup_image, Function.comp_def, ExtData.matrix_action]

theorem vector_set_commutes_with_matrix_transform (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (ExtData Ω F ρ)) :
    e_image_finset (d.image (ExtData.matrix_action m)) = (e_image_finset d).image (· ᵥ* m) := by
  simp [e_image_finset, Finset.image_image, Function.comp_def, ExtData.matrix_action]

theorem pair_set_commutes_with_matrix_transform (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (ExtData Ω F ρ)) :
    g_image_finset (d.image (ExtData.matrix_action m)) = (g_image_finset d).image fun g => (g.1 ᵥ* m.map (algebraMap Ω F), g.2) := by
  simp [g_image_finset, Finset.image_image, Function.comp_def, ExtData.matrix_action]

theorem valuation_image_commutes_with_matrix_mult (b : Valuation Ω ℝ≥0) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (d : Finset (ExtData Ω F ρ)) : bounded_degree_set b (d.image (ExtData.matrix_action m)) = (· ᵥ* m) '' bounded_degree_set b d := by
  have hs : Submodule.span b.integer (e_image_finset (d.image (ExtData.matrix_action m)) : Set (Fin ρ → Ω)) =
      (Submodule.span b.integer (e_image_finset d : Set (Fin ρ → Ω))).map
        (((vec_mul_equiv m hm).restrictScalars b.integer : (Fin ρ → Ω) ≃ₗ[b.integer] (Fin ρ → Ω)) :
          (Fin ρ → Ω) →ₗ[b.integer] (Fin ρ → Ω)) := by
    rw [← Submodule.span_image, vector_set_commutes_with_matrix_transform, Finset.coe_image]; rfl
  ext v
  simp only [bounded_degree_set, Set.mem_ofPred_eq, Set.mem_image, Finset.forall_mem_image, hs, Submodule.mem_map_equiv]
  constructor
  · intro h
    refine ⟨v ᵥ* m⁻¹, fun i hi => ?_, ?_⟩
    · simpa [ExtData.matrix_action, LinearEquiv.restrictScalars_symm_apply, vec_mul_equiv_symm_apply, Matrix.smul_vecMul]
        using h hi
    · simp [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hm)]
  · rintro ⟨w, hw, rfl⟩ i hi
    simpa [ExtData.matrix_action, vec_mul_equiv_symm_apply, Matrix.smul_vecMul, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hm)] using hw i hi

theorem ext_basis_transform_consistency (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (V : ValuationSubring F) :
    (E.matrix_action m).place_product_bound V ᵥ* m.map (algebraMap Ω F) = E.place_product_bound V := by
  by_cases hx : E.X.x ∈ V
  · have h1 : (E.matrix_action m).place_product_bound V = 0 := funext fun j => by simp [Ext.place_product_bound, Ext.matrix_action, hx]
    have h2 : E.place_product_bound V = 0 := funext fun j => by simp [Ext.place_product_bound, hx]
    rw [h1, h2, Matrix.zero_vecMul]
  · have h1 : (E.matrix_action m).place_product_bound V = E.h ᵥ* m⁻¹.map (algebraMap Ω F) := funext fun j => by simp [Ext.place_product_bound, Ext.matrix_action, hx]
    have h2 : E.place_product_bound V = E.h := funext fun j => by simp [Ext.place_product_bound, hx]
    rw [h1, h2, Matrix.vecMul_vecMul, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hm),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.vecMul_one]

theorem preserved_under_transform_matrix_transform_valuation_preservation_2 (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (n : ℕ)
    (d : Finset (ExtData Ω F ρ)) (h : ext_is_good (E.matrix_action m) n d) : ext_is_good E n (d.image (ExtData.matrix_action m)) := by
  obtain ⟨⟨⟨i, hi, hc⟩, h_deformation⟩, cone_witt_cond⟩ := h
  refine ⟨⟨⟨ExtData.matrix_action m i, Finset.mem_image_of_mem _ hi, hc⟩, ?_⟩, fun V hV => ?_⟩
  · have e : ((· ᵥ* m) '' (e_image_finset d : Set (Fin ρ → Ω))) =
        ((vec_mul_equiv m hm : (Fin ρ → Ω) →ₗ[Ω] (Fin ρ → Ω)) '' (e_image_finset d : Set (Fin ρ → Ω))) := rfl
    rw [vector_set_commutes_with_matrix_transform, Finset.coe_image, e, Submodule.span_image, h_deformation, Submodule.map_top, LinearEquiv.range]
  obtain ⟨h1, h2, h3⟩ := cone_witt_cond V hV
  refine ⟨by rw [card_image_eq_card]; exact h1, by rw [card_preserved_under_matrix_transform]; exact h2, ?_⟩
  rw [Finset.forall_mem_image]
  intro i hi j
  rw [card_image_eq_card]
  have hw : ∀ k, V.valuation (i.g.1 k - i.g.2 * (E.matrix_action m).place_product_bound V k) ≤ value_group_s d V := h3 i hi
  have key : (ExtData.matrix_action m i).g.1 j - (ExtData.matrix_action m i).g.2 * E.place_product_bound V j =
      ∑ k, (i.g.1 k - i.g.2 * (E.matrix_action m).place_product_bound V k) * algebraMap Ω F (m k j) := by
    rw [← ext_basis_transform_consistency E m hm V]
    simp only [ExtData.matrix_action, Matrix.vecMul, dotProduct, Matrix.map_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [key]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [map_mul]
  calc _ ≤ value_group_s d V * 1 := mul_le_mul' (hw k) ((V.valuation_le_one_iff _).2 (hV _))
    _ = value_group_s d V := mul_one _

theorem matrix_action_identity_matrix_transform_valuation_preservation (κ : Fin ρ → Ω) (m : Matrix (Fin ρ) (Fin ρ) Ω) (g : multiplicative_submultiplicative F ρ) :
    valuation_subring_ring_hom_quadratic_adjoin_valuation κ (g.1 ᵥ* m.map (algebraMap Ω F), g.2) = valuation_subring_ring_hom_quadratic_adjoin_valuation (m *ᵥ κ) g := by
  simp only [valuation_subring_ring_hom_quadratic_adjoin_valuation, Prod.mk.injEq, and_true]
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Algebra.smul_def, map_mul]
  ring

theorem preserved_under_matrix_transform (m : Matrix (Fin ρ) (Fin ρ) Ω) (E P : Set (Fin ρ → Ω)) (G : Set (multiplicative_submultiplicative F ρ))
    (V : ValuationSubring F) (u x σ : F) (h : hyperbolic_graph_data E P G V u x σ) :
    hyperbolic_graph_data ((· ᵥ* m) '' E) ((· ᵥ* m) '' P)
      ((fun g : multiplicative_submultiplicative F ρ => (g.1 ᵥ* m.map (algebraMap Ω F), g.2)) '' G) V u x σ := by
  obtain ⟨p, hp, ⟨c, p₀, hp₀, rfl⟩, w, hw⟩ := h
  let T₀ : multiplicative_submultiplicative F ρ →ₗ[F] multiplicative_submultiplicative F ρ := (Matrix.vecMulLinear (m.map (algebraMap Ω F))).prodMap LinearMap.id
  let T : multiplicative_submultiplicative F ρ →ₗ[V] multiplicative_submultiplicative F ρ := T₀.restrictScalars V
  have hT : ∀ (w : Fin ρ → F) (σ : F), T (w, σ) = (w ᵥ* m.map (algebraMap Ω F), σ) := fun _ _ => rfl
  have h_mem_filter : ∀ (u : F) (g : multiplicative_submultiplicative F ρ), T (u • g) = u • T g := fun u g => T₀.map_smul u g
  have bound_monotone_exponent : ∀ e : Fin ρ → Ω, T (up F e) = up F (e ᵥ* m) := by
    intro e
    rw [up, hT]
    simp only [up, Prod.mk.injEq, and_true]
    funext j
    simp [Matrix.vecMul, dotProduct, map_sum, map_mul]
  refine ⟨(c • p₀) ᵥ* m, Set.mem_image_of_mem _ hp,
    ⟨c, p₀ ᵥ* m, Set.mem_image_of_mem _ hp₀, Matrix.smul_vecMul _ _ _⟩, w ᵥ* m.map (algebraMap Ω F), ?_⟩
  have e1 : (fun g : multiplicative_submultiplicative F ρ => (g.1 ᵥ* m.map (algebraMap Ω F), g.2)) '' G = T '' G := rfl
  have e2 : T '' ((fun e => u • up F e) '' E ∪ {(u / x) • up F (c • p₀), (w, σ)}) =
      (fun e => u • up F e) '' ((· ᵥ* m) '' E) ∪
        {(u / x) • up F ((c • p₀) ᵥ* m), (w ᵥ* m.map (algebraMap Ω F), σ)} := by
    rw [Set.image_union, Set.image_insert_eq, Set.image_singleton, Set.image_image, Set.image_image, h_mem_filter, bound_monotone_exponent, hT]
    congr 1
    exact Set.image_congr fun e _ => by rw [h_mem_filter, bound_monotone_exponent]
  rw [e1, Submodule.span_image, hw, ← Submodule.span_image, e2]

theorem equivalence_on_finset (t : Ω) (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (b : Valuation Ω ℝ≥0) (d : Finset (ExtData Ω F ρ)) (V : ValuationSubring F) (h : approximation_conditions_one_point_action_gl_transform t (E.matrix_action m) b d V) :
    approximation_conditions_one_point_action_gl_transform t E b (d.image (ExtData.matrix_action m)) V := by
  obtain ⟨u, x, σ, hu, hx, hσ, transcendence_basis_implies_intermediate_field_generation, hxV, hS, heq⟩ := h
  refine ⟨u, x, σ, hu, hx, hσ, by rw [card_image_eq_card]; exact transcendence_basis_implies_intermediate_field_generation, hxV, ?_, heq⟩
  rw [valuation_image_commutes_with_matrix_mult b m hm, vector_set_commutes_with_matrix_transform, pair_set_commutes_with_matrix_transform]
  simp only [Finset.coe_image]
  exact preserved_under_matrix_transform m _ _ _ V u x σ hS

theorem preserved_under_transform_matrix_transform_valuation_preservation_4 (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (ExtData Ω F ρ))
    (V : ValuationSubring F) (h : ext_kappa_in_span (E.matrix_action m) d V) : ext_kappa_in_span E (d.image (ExtData.matrix_action m)) V := by
  rw [ext_kappa_in_span, Finset.forall_mem_image]
  intro i hi
  have e : valuation_subring_ring_hom_quadratic_adjoin_valuation E.κ (ExtData.matrix_action m i).g = valuation_subring_ring_hom_quadratic_adjoin_valuation (E.matrix_action m).κ i.g := matrix_action_identity_matrix_transform_valuation_preservation E.κ m i.g
  rw [e]
  refine Submodule.span_mono ?_ (h i hi)
  rintro ω ⟨i', hi', i'', hi'', rfl⟩
  exact ⟨ExtData.matrix_action m i', Finset.mem_image_of_mem _ hi', ExtData.matrix_action m i'', Finset.mem_image_of_mem _ hi'', rfl⟩

theorem valuation_bound_preserved_under_transform (t : Ω) (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (b : Valuation Ω ℝ≥0) (d : Finset (ExtData Ω F ρ))
    (h : ∃ c : L, ∀ v ∈ bounded_degree_set b d, b ((E.matrix_action m).κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1) :
    ∃ c : L, ∀ v ∈ bounded_degree_set b (d.image (ExtData.matrix_action m)), b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1 := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  rw [valuation_image_commutes_with_matrix_mult b m hm]
  rintro _ ⟨v, frame_derivative_formula, rfl⟩
  have e : E.κ ⬝ᵥ (v ᵥ* m) = (E.matrix_action m).κ ⬝ᵥ v := by
    show E.κ ⬝ᵥ (v ᵥ* m) = (m *ᵥ E.κ) ⬝ᵥ v
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]
    exact dotProduct_comm _ _
  rw [e]
  exact hc v frame_derivative_formula

theorem det_nonzero_from_span_condition (O : Subring Ω) (mm m' : Matrix (Fin ρ) (Fin ρ) Ω)
    (h : ∀ j, m' j ∈ Submodule.span O (Set.range mm)) (h' : m'.det ≠ 0) : mm.det ≠ 0 := by
  have hc : ∀ j, ∃ c : Fin ρ → Ω, ∑ k, c k • mm k = m' j := by
    intro j
    have hj : m' j ∈ Submodule.span Ω (Set.range mm) :=
      (Submodule.span_le (p := (Submodule.span Ω (Set.range mm)).restrictScalars O)).2
        Submodule.subset_span (h j)
    exact (Submodule.mem_span_range_iff_exists_fun _).1 hj
  choose C hC using hc
  have e : m' = Matrix.of C * mm := by
    ext j k
    rw [← hC j]
    simp [Matrix.mul_apply, Finset.sum_apply]
  intro h0
  apply h'
  rw [e, Matrix.det_mul, h0, mul_zero]

theorem log_mul_nonneg (b : Valuation Ω ℝ≥0) {x c : Ω} (hx : x ≠ 0) (hc : c ≠ 0) :
    neg_log (b (x * c)) = neg_log (b x) + neg_log (b c) := by
  simp only [neg_log, map_mul, NNReal.coe_mul]
  rw [Real.log_mul (NNReal.coe_ne_zero.2 ((Valuation.ne_zero_iff b).2 hx))
    (NNReal.coe_ne_zero.2 ((Valuation.ne_zero_iff b).2 hc))]
  ring

theorem preserved_under_transform_matrix_transform_valuation_preservation_5 (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (b : Valuation Ω ℝ≥0) (d : Finset (ExtData Ω F ρ)) (z y : ℝ) (h : ext_is_approximable (E.matrix_action m) b d z y) :
    ext_is_approximable E b (d.image (ExtData.matrix_action m)) z y := by
  obtain ⟨mm, m', h1, h2, h3, h4⟩ := h
  have hmm : mm.det ≠ 0 := det_nonzero_from_span_condition b.integer mm m' (fun j => h1 _ (h2 j).1) h3
  let f : (Fin ρ → Ω) →ₗ[b.integer] (Fin ρ → Ω) := (Matrix.vecMulLinear m).restrictScalars b.integer
  refine ⟨mm * m, m' * m, ?_, fun j => ⟨?_, fun a => ?_⟩, ?_, ?_⟩
  · rw [valuation_image_commutes_with_matrix_mult b m hm]
    rintro _ ⟨v, frame_derivative_formula, rfl⟩
    have hr : Set.range (fun j => (mm * m) j) = f '' Set.range mm := by
      ext v
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨mm j, ⟨j, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, rfl⟩
    rw [hr, Submodule.span_image]
    exact Submodule.mem_map_of_mem (h1 v frame_derivative_formula)
  · rw [valuation_image_commutes_with_matrix_mult b m hm]
    exact ⟨m' j, (h2 j).1, rfl⟩
  · have e : E.Ξ *ᵥ (m' * m) j = (E.matrix_action m).Ξ *ᵥ m' j := by
      show E.Ξ *ᵥ (m' j ᵥ* m) = (E.Ξ * mᵀ) *ᵥ m' j
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
    rw [e]
    exact (h2 j).2 a
  · rw [Matrix.det_mul]
    exact mul_ne_zero h3 hm
  · rw [Matrix.det_mul, Matrix.det_mul, log_mul_nonneg b h3 hm, log_mul_nonneg b hmm hm]
    linarith

theorem preserved_under_transform_matrix_transform_valuation_preservation_6 (t : Ω) (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (n : ℕ) (b : Valuation Ω ℝ≥0)
    (d : Finset (ExtData Ω F ρ)) (μ : valuation_subring_data_reduced_basis_valuation Ω F → ℝ) (𝒱 : Finset (ValuationSubring F)) (z : ℝ)
    (h : bounded_depth_valuation_condition t (E.matrix_action m) n b d μ 𝒱 z) : bounded_depth_valuation_condition t E n b (d.image (ExtData.matrix_action m)) μ 𝒱 z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, ?_, ?_, ?_, h5⟩
  · unfold ext_is_bounded_by_mu
    rw [card_image_eq_card, card_preserved_under_matrix_transform]
    exact h2
  · rw [card_preserved_under_matrix_transform]
    exact h3
  · rw [card_image_eq_card]
    exact h4

end symmetry_data_matrix_quadratic_forms_3

open symmetry_data_matrix_quadratic_forms_3 in
theorem instance_extended_scheme_cofinal_bounds_3 : extended_scheme_implies_holomorphic_change := by
  intro _ L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE m hm n b d y hG
  obtain ⟨⟨hadm, h_move_eq_2, nonvanishing_log_representation, log_e_eq_bx⟩, z, μ, 𝒱, hP, hC⟩ := hG
  exact ⟨⟨preserved_under_transform_matrix_transform_valuation_preservation_2 E m hm n d hadm, fun V hV => equivalence_on_finset t E m hm b.1 d V (h_move_eq_2 V hV),
    fun V hV => preserved_under_transform_matrix_transform_valuation_preservation_4 E m d V (nonvanishing_log_representation V hV), valuation_bound_preserved_under_transform t E m hm b.1 d log_e_eq_bx⟩,
    z, μ, 𝒱, preserved_under_transform_matrix_transform_valuation_preservation_5 E m hm b.1 d z y hP, preserved_under_transform_matrix_transform_valuation_preservation_6 t E m n b.1 d μ 𝒱 z hC⟩

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
