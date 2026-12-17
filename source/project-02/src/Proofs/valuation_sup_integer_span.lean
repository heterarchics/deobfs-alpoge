import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.integer_span_valuation

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ : ℕ}

theorem sup_mul_distributes (V : ValuationSubring F) {α β : Type} (s : Finset α) (u : Finset β) (f : α → F) (g : β → F) :
    (s ×ˢ u).sup (fun p => V.valuation (f p.1 * g p.2)) =
      s.sup (fun i => V.valuation (f i)) * u.sup (fun j => V.valuation (g j)) := by
  rw [Finset.sup_product_left]
  have h : ∀ x : V.ValueGroup, u.sup (fun j => x * V.valuation (g j)) = x * u.sup (fun j => V.valuation (g j)) :=
    fun x => (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun y => x * y) (fun _ _ h => by dsimp only; gcongr)
      (by simp [bot_eq_zero])).symm
  simp only [map_mul, h]
  exact (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun y => y * u.sup (fun j => V.valuation (g j)))
    (fun _ _ h => by dsimp only; gcongr) (by simp [bot_eq_zero])).symm

theorem exists_integral_finset_witnessing_valuation_bound (hs : ultraproduct_transfer_framework) (G H : Finset F)
    (term_fmemnl : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → H.sup V.valuation ≤ G.sup V.valuation) :
    ∃ A : Finset Ω, ∀ V : ValuationSubring F, (∀ a ∈ A, algebraMap Ω F a ∈ V) →
      H.sup V.valuation ≤ G.sup V.valuation := by
  have key : ∀ w ∈ H, ∃ A : Finset Ω, ∀ (V : ValuationSubring F) (c : F), c ∈ V →
      (∀ a ∈ A, c * algebraMap Ω F a ∈ V) → c • w ∈ energy_vector G V := fun w hw =>
    hs Ω F F G w fun V hV => (mem_valuation_ideal_iff V G w).2 ((Finset.le_sup hw).trans (term_fmemnl V hV))
  choose A hA using key
  refine ⟨H.attach.biUnion fun w => A w.1 w.2, fun V hV => Finset.sup_le fun w hw => ?_⟩
  have := hA w hw V 1 V.one_mem fun a ha => by
    rw [one_mul]
    exact hV a (Finset.mem_biUnion.2 ⟨⟨w, hw⟩, Finset.mem_attach _ _, ha⟩)
  rw [one_smul] at this
  exact (mem_valuation_ideal_iff V G w).1 this

theorem span_integer_charmemembership (b : Valuation Ω ℝ≥0) (s : Finset (Fin ρ → Ω)) (f : Fin ρ → (Fin ρ → Ω) → Ω)
    (hf : ∀ j, ∑ e ∈ s, f j e • e = Pi.single j 1) (hs : ∀ e ∈ s, ∀ j, b (e j) ≤ 1)
    (hfb : ∀ j, ∀ e ∈ s, b (f j e) ≤ 1) (v : Fin ρ → Ω) :
    v ∈ Submodule.span b.integer (s : Set (Fin ρ → Ω)) ↔ ∀ j, b (v j) ≤ 1 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact hs x hx
    | zero => simp
    | add x y _ _ hx hy => exact fun j => (b.map_add _ _).trans (max_le (hx j) (hy j))
    | smul c x _ hx =>
      intro j
      change b ((c : Ω) * x j) ≤ 1
      rw [map_mul]
      exact mul_le_one' c.2 (hx j)
  · intro frame_derivative_formula
    have e : v = ∑ j, ∑ e ∈ s, (v j * f j e) • e := by
      simp_rw [mul_smul, ← Finset.smul_sum, hf]
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e]
    refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun x hx => ?_
    have hc : v j * f j x ∈ b.integer := by
      rw [Valuation.mem_integer_iff, map_mul]
      exact mul_le_one' (frame_derivative_formula j) (hfb j x hx)
    exact Submodule.smul_mem _ (⟨_, hc⟩ : b.integer) (Submodule.subset_span hx)

theorem unit_vector_in_integer_span (b : Valuation Ω ℝ≥0) {v : Fin ρ → Ω} (frame_derivative_formula : ∀ j, b (v j) ≤ 1) :
    v ∈ Submodule.span b.integer (Set.range (1 : Matrix (Fin ρ) (Fin ρ) Ω)) := by
  have e : v = ∑ j, v j • (1 : Matrix (Fin ρ) (Fin ρ) Ω) j := by
    ext k
    simp [Finset.sum_apply, Matrix.one_apply]
  rw [e]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ (⟨v j, (Valuation.mem_integer_iff _ _).2 (frame_derivative_formula j)⟩ : b.integer)
      (Submodule.subset_span ⟨j, rfl⟩)

theorem valuation_dot_product_le_one (b : Valuation Ω ℝ≥0) {x y : Fin ρ → Ω} (hx : ∀ j, b (x j) ≤ 1) (hy : ∀ j, b (y j) ≤ 1) :
    b (x ⬝ᵥ y) ≤ 1 :=
  b.map_sum_le fun j _ => by
    rw [map_mul]
    exact mul_le_one' (hx j) (hy j)

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.integer_span_valuation

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions integer_span_valuation
open scoped NNReal Classical Matrix

theorem opaque_implication_chain_theorem_extended_scheme_cofinal_bounds : prop_implication_extended_scheme_cofinal_bounds_3 := by
  intro k valuation_extension_property_via_adjoin neg_low_s L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE n d hd
  have extended_model := k.local_existence_main hB
  have hC := k.def_X
  obtain ⟨-, hd'⟩ := neg_low_s L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := hd' n d hd
  have hf : ∀ j : Fin ρ, ∃ f : (Fin ρ → Ω) → Ω, ∑ e ∈ e_image_finset d, f e • e = Pi.single j 1 := fun j => by
    have : Pi.single j (1 : Ω) ∈ Submodule.span Ω (e_image_finset d : Set (Fin ρ → Ω)) := by rw [hd.base.2]; trivial
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 this
    exact ⟨f, hf⟩
  choose f hf using hf
  let valuation_power_algebraic : Finset F := (d ×ˢ (d ×ˢ d)).image fun p => p.1.g.2 * (p.2.1.g.2 * p.2.2.g.2)
  let ideal_generation_bounds : Finset F := ((d ×ˢ (d ×ˢ d)) ×ˢ E.l).image fun p => p.1.1.s * (p.1.2.1.s * p.1.2.2.s) * p.2
  have h_sup_eq_sign : ∀ V : ValuationSubring F, valuation_power_algebraic.sup V.valuation = sign_of_bool d V ^ 3 := fun V => by
    have h1 := sup_mul_distributes V d (d ×ˢ d) (fun i : ExtData Ω F ρ => i.g.2) (fun q : ExtData Ω F ρ × ExtData Ω F ρ => q.1.g.2 * q.2.g.2)
    have h2 := sup_mul_distributes V d d (fun i : ExtData Ω F ρ => i.g.2) (fun i : ExtData Ω F ρ => i.g.2)
    simp only at h1 h2
    simp only [valuation_power_algebraic, Finset.sup_image, Function.comp_def]
    rw [h1, h2, sign_of_bool, pow_three]
  have h_sup_eq_cube_times_sup : ∀ V : ValuationSubring F, ideal_generation_bounds.sup V.valuation = value_group_s d V ^ 3 * E.l.sup V.valuation := fun V => by
    have h0 := sup_mul_distributes V (d ×ˢ (d ×ˢ d)) E.l (fun q : ExtData Ω F ρ × ExtData Ω F ρ × ExtData Ω F ρ => q.1.s * (q.2.1.s * q.2.2.s))
      (fun q : F => q)
    have h1 := sup_mul_distributes V d (d ×ˢ d) (fun i : ExtData Ω F ρ => i.s) (fun q : ExtData Ω F ρ × ExtData Ω F ρ => q.1.s * q.2.s)
    have h2 := sup_mul_distributes V d d (fun i : ExtData Ω F ρ => i.s) (fun i : ExtData Ω F ρ => i.s)
    simp only at h0 h1 h2
    simp only [ideal_generation_bounds, Finset.sup_image, Function.comp_def]
    rw [h0, h1, h2, value_group_s, pow_three]
  have term_fmemnl : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → valuation_power_algebraic.sup V.valuation = ideal_generation_bounds.sup V.valuation :=
    fun V hV => by
      obtain ⟨h1, h2, -⟩ := hd.sec V hV
      rw [h_sup_eq_sign, h_sup_eq_cube_times_sup, h1, h2, pow_succ]
  obtain ⟨A1, hA1⟩ := exists_integral_finset_witnessing_valuation_bound valuation_extension_property_via_adjoin.lift_to_QD valuation_power_algebraic ideal_generation_bounds fun V hV => (term_fmemnl V hV).ge
  obtain ⟨A2, hA2⟩ := exists_integral_finset_witnessing_valuation_bound valuation_extension_property_via_adjoin.lift_to_QD ideal_generation_bounds valuation_power_algebraic fun V hV => (term_fmemnl V hV).le
  have a1 := valuation_bound_on_transcendental extended_model {t}
  have a2 := valuation_bound_on_transcendental extended_model (Finset.univ.image E.κ)
  have a3 := valuation_bound_on_transcendental extended_model ((Finset.univ ×ˢ Finset.univ).image fun p : Fin r × Fin ρ => E.Ξ p.1 p.2)
  have a_le_t_minus_invR_times_J_with_Q := valuation_bound_on_transcendental extended_model (d.image ExtData.c)
  have ackermann_bound_by_A := valuation_bound_on_transcendental extended_model ((e_image_finset d ×ˢ Finset.univ).image fun p : (Fin ρ → Ω) × Fin ρ => p.1 p.2)
  have iterate_ack_four_le_ack_six := valuation_bound_on_transcendental extended_model ((Finset.univ ×ˢ e_image_finset d).image fun p : Fin ρ × (Fin ρ → Ω) => f p.1 p.2)
  have a7 := valuation_bound_on_transcendental extended_model (A1 ∪ A2)
  refine nonempty_prop_monotone (extended_model.both _ _ a1 (extended_model.both _ _ a2 (extended_model.both _ _ a3 (extended_model.both _ _ a_le_t_minus_invR_times_J_with_Q (extended_model.both _ _ ackermann_bound_by_A
    (extended_model.both _ _ iterate_ack_four_le_ack_six a7)))))) fun b ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ => ?_
  have ht : b.1 t ≤ 1 := (h1 t (Finset.mem_singleton_self t)).1
  have hκ : ∀ j, b.1 (E.κ j) ≤ 1 := fun j => (h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))).1
  have h_stabilizer_3 : ∀ a j, b.1 (E.Ξ a j) ≤ 1 := fun a j =>
    (h3 _ (Finset.mem_image_of_mem (fun p : Fin r × Fin ρ => E.Ξ p.1 p.2) (Finset.mem_univ (a, j)))).1
  have hc : ∀ i ∈ d, b.1 i.c ≤ 1 ∧ (i.c ≠ 0 → b.1 i.c = 1) := fun i hi => h4 _ (Finset.mem_image_of_mem _ hi)
  have transcendence_linear_dependence_from_unique_derivation : ∀ e ∈ e_image_finset d, ∀ j, b.1 (e j) ≤ 1 := fun e he j =>
    (h5 _ (Finset.mem_image_of_mem (fun p : (Fin ρ → Ω) × Fin ρ => p.1 p.2)
      (Finset.mem_product.2 ⟨he, Finset.mem_univ j⟩ : (e, j) ∈ e_image_finset d ×ˢ Finset.univ))).1
  have hfb : ∀ j, ∀ e ∈ e_image_finset d, b.1 (f j e) ≤ 1 := fun j e he =>
    (reduction_coordinate_height_dichotomy _ (Finset.mem_image_of_mem (fun p : Fin ρ × (Fin ρ → Ω) => f p.1 p.2)
      (Finset.mem_product.2 ⟨Finset.mem_univ j, he⟩ : (j, e) ∈ Finset.univ ×ˢ e_image_finset d))).1
  have hball : bounded_degree_set b.1 d = {v | ∀ j, b.1 (v j) ≤ 1} := by
    ext v
    simp only [bounded_degree_set, Set.mem_ofPred_eq, span_integer_charmemembership b.1 (e_image_finset d) f hf transcendence_linear_dependence_from_unique_derivation hfb, Pi.smul_apply, smul_eq_mul, map_mul]
    constructor
    · intro h j
      obtain ⟨i, hi, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := hd.base.1
      simpa [(hc i hi).2 kernel_preservation_bounded_height_polynomials_and_eigenform_exi] using h i hi j
    · exact fun h i hi j => mul_le_one' (hc i hi).1 (h j)
  have house_one_le_one_house_function_and_theta_polynomials : ∀ j, ∀ k, b.1 ((1 : Matrix (Fin ρ) (Fin ρ) Ω) j k) ≤ 1 := fun j k => by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have h_poly_ineq : ∀ V, adjoin_simple_condition b.1 V → value_group_s d V ≠ 0 ∧ sign_of_bool d V ≠ 0 ∧
      sign_of_bool d V ^ 3 * level_weight t E V = value_group_s d V ^ 3 * E.l.sup V.valuation := fun V hV => by
    have hA : ∀ a ∈ A1 ∪ A2, algebraMap Ω F a ∈ V := fun a ha => hV a (h7 a ha).1
    have e := le_antisymm (hA2 V fun a ha => hA a (Finset.mem_union_right _ ha))
      (hA1 V fun a ha => hA a (Finset.mem_union_left _ ha))
    have h_const_apply : level_weight t E V = 1 := by
      rw [level_weight, max_eq_left ((V.valuation_le_one_iff _).2 (hV t ht)), one_pow]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hs0
    obtain ⟨i', hi'⟩ := Function.ne_iff.1 hg0
    refine ⟨fun h => hi ?_, fun h => hi' ?_, ?_⟩
    · have hle : V.valuation i.1.s ≤ value_group_s d V := Finset.le_sup (f := fun i : ExtData Ω F ρ => V.valuation i.s) i.2
      rw [h] at hle
      simpa using (Valuation.zero_iff _).1 (le_zero_iff.1 hle)
    · have hle : V.valuation i'.1.g.2 ≤ sign_of_bool d V := Finset.le_sup (f := fun i : ExtData Ω F ρ => V.valuation i.g.2) i'.2
      rw [h] at hle
      simpa using (Valuation.zero_iff _).1 (le_zero_iff.1 hle)
    · rw [h_const_apply, mul_one, ← h_sup_eq_sign, ← h_sup_eq_cube_times_sup, e]
  have hmem : ∀ v, v ∈ bounded_degree_set b.1 d ↔ ∀ j, b.1 (v j) ≤ 1 := fun v => by rw [hball]; rfl
  refine ⟨hball, ⟨1, 1, fun v frame_derivative_formula => unit_vector_in_integer_span b.1 ((hmem v).1 frame_derivative_formula), fun j => ⟨(hmem _).2 (house_one_le_one_house_function_and_theta_polynomials j),
    fun a => valuation_dot_product_le_one b.1 (fun k => h_stabilizer_3 a k) (house_one_le_one_house_function_and_theta_polynomials j)⟩, by simp, by simp⟩, fun v frame_derivative_formula => ?_, ?_, h_poly_ineq⟩
  · rw [map_mul]
    exact mul_le_one' (valuation_dot_product_le_one b.1 hκ ((hmem v).1 frame_derivative_formula)) ht
  · refine ⟨by simp, fun y V hV => ⟨1, one_ne_zero, by simp [neg_log], ?_⟩, fun q _ _ _ => by simp [weighted_sum_with_shift],
      fun q _ _ _ => by simp [weighted_sum_with_shift], fun q _ _ _ => by simp [weighted_sum_with_shift]⟩
    have hH : adjoin_simple_condition b.1 V := fun a ha => (hV _).2 ⟨y.zero_algebraMap hC.trivial_on_base a, by
      rw [y.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]; exact ha⟩
    simp only [map_one, one_mul]
    exact (h_poly_ineq V hH).2.2.ge

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
