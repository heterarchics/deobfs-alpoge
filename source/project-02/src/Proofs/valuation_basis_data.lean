import Proofs.valuation_residue_field_lifting

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_basis_trace_duality
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L]

structure valuation_basis_data (W : ValuationSubring K) (f : L) where
  d : relevant_valuations_set W f → ℕ
  rank : ∀ V, d V = finrank ((ResidueField W)⟮V.1.subgroup_map f⟯) V.1.residue_field_of_lift
  c : ∀ V : relevant_valuations_set W f, Basis (Fin (d V)) ((ResidueField W)⟮V.1.subgroup_map f⟯) V.1.residue_field_of_lift
  b : (Σ V : relevant_valuations_set W f, Fin (d V)) → L
  mem : ∀ i, b i ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f
  self : ∀ i : (Σ V : relevant_valuations_set W f, Fin (d V)), i.1.1.subgroup_map (b i) = c i.1 i.2
  other : ∀ (i : Σ V : relevant_valuations_set W f, Fin (d V)) (V : relevant_valuations_set W f), V ≠ i.1 → V.1.subgroup_map (b i) = 0

variable {W : ValuationSubring K} [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L] (h : closure_property_axiom)
  (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem transcendental_element_in_valuation_rings (hf : Transcendental K f) {x : L} (hx : x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f) : ∀ V ∈ relevant_valuations_set W f, x ∈ V.V :=
  (((h.closure K L W hW f hf).2.2.2.2.1 x).1 hx).2

theorem valuation_basis_data_nonempty (hf : Transcendental K f) : Nonempty (valuation_basis_data W f) := by
  classical
  have hb := h.basic K L W hW
  have cl := h.closure K L W hW f hf
  haveI : IsAlgClosed (ResidueField W) := hb.1
  have fd : ∀ V : relevant_valuations_set W f, FiniteDimensional ((ResidueField W)⟮V.1.subgroup_map f⟯) V.1.residue_field_of_lift := fun V => by
    haveI := (hb.2.2.1 V.1).1
    exact transcendental_finite_dimensional_valuation_derivation_degree (((hb.2.2.1 V.1).2.2.1 f).1 V.2)
  let d := fun V : relevant_valuations_set W f => finrank ((ResidueField W)⟮V.1.subgroup_map f⟯) V.1.residue_field_of_lift
  let c := fun V : relevant_valuations_set W f => Module.finBasis ((ResidueField W)⟮V.1.subgroup_map f⟯) V.1.residue_field_of_lift
  choose x hx using fun i : (Σ V : relevant_valuations_set W f, Fin (d V)) =>
    cl.2.2.2.2.2.2.2.2 (Function.update (0 : ∀ V : lifted_valuation L W, V.residue_field_of_lift) i.1.1 (c i.1 i.2))
  choose p hp1 h_44 using fun i => cl.2.2.2.2.2.2.1 (x i) fun V hV => (hx i V hV).1
  have hw : ∀ i : (Σ V : relevant_valuations_set W f, Fin (d V)), i.1.1.subgroup_map (aeval f (p i)) ≠ 0 := fun i =>
    lifted_valuation.valuation_eq_one_iff_unit_map_nonzero _ |>.2 (hp1 i _ i.1.2)
  have h_wm_formula : ∀ i : (Σ V : relevant_valuations_set W f, Fin (d V)), i.1.1.subgroup_map (aeval f (p i)) ∈ (ResidueField W)⟮i.1.1.subgroup_map f⟯ :=
    fun i => valuation_of_polynomial_eval_in_residue_field_gen h hW i.1.2 ((aeval_mem_iff_coeff_mem h hW i.1.2 _).1 ((i.1.1.V.valuation_le_one_iff _).1 (hp1 i _ i.1.2).le))
  let w : ∀ V : relevant_valuations_set W f, Fin (d V) → ((ResidueField W)⟮V.1.subgroup_map f⟯)ˣ := fun V j =>
    Units.mk0 ⟨_, h_wm_formula ⟨V, j⟩⟩ fun e => hw ⟨V, j⟩ (congrArg Subtype.val e)
  refine ⟨⟨d, fun _ => rfl, fun V => (c V).unitsSMul (w V), fun i => aeval f (p i) * x i, h_44, fun i => ?_,
    fun i V hV => ?_⟩⟩
  · have hm := (i.1.1.V.valuation_le_one_iff _).1 (hp1 i _ i.1.2).le
    rw [i.1.1.cast_zmod_mul hm (hx i _ i.1.2).1, (hx i _ i.1.2).2, Function.update_self, Basis.unitsSMul_apply,
      Units.smul_def, Algebra.smul_def, IntermediateField.algebraMap_apply, Units.val_mk0]
  · have hm := (V.1.V.valuation_le_one_iff _).1 (hp1 i _ V.2).le
    rw [V.1.cast_zmod_mul hm (hx i _ V.2).1, (hx i _ V.2).2, Function.update_of_ne (fun e => hV (Subtype.ext e)),
      Pi.zero_apply, mul_zero]

theorem frame_K_nonzero (hf : Transcendental K f) (Λ : valuation_basis_data W f) [Fintype (relevant_valuations_set W f)]
    {a : (Σ V : relevant_valuations_set W f, Fin (Λ.d V)) → L} (ha : ∀ i, a i ∈ K⟮f⟯) (kernel_nonzero : ∃ i, a i ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ (∀ i, ∀ V ∈ relevant_valuations_set W f, a i / algebraMap K L t ∈ V.V) ∧
      ∃ V ∈ relevant_valuations_set W f, V.V.valuation (∑ i, a i / algebraMap K L t * Λ.b i) = 1 := by
  classical
  obtain ⟨t, t0, ht, ⟨⟨V, hV⟩, ring_int_embedding⟩, _, h1⟩ := transcendental_valuation_ratio_unit h hW hf ha kernel_nonzero
  refine ⟨t, t0, ht, V, hV, ?_⟩
  have bV : ∀ i, Λ.b i ∈ V.V := fun i => transcendental_element_in_valuation_rings h hW hf (Λ.mem i) V hV
  have sV : ∀ i, a i / algebraMap K L t ∈ V.V := fun i => ht i V hV
  let μ : Fin (Λ.d ⟨V, hV⟩) → (ResidueField W)⟮V.subgroup_map f⟯ := fun j =>
    ⟨V.subgroup_map (a ⟨⟨V, hV⟩, j⟩ / algebraMap K L t),
      valuation_of_rational_function_in_residue_field_gen h hW hf hV (div_mem (ha _) (IntermediateField.algebraMap_mem _ _)) (sV _)⟩
  have h_main_bound_4 : V.subgroup_map (∑ i, a i / algebraMap K L t * Λ.b i) = ∑ j, μ j • Λ.c ⟨V, hV⟩ j := by
    rw [red_sum_integral _ _ _ fun i _ => V.V.mul_mem _ _ (sV i) (bV i), Fintype.sum_sigma,
      Finset.sum_eq_single (⟨V, hV⟩ : relevant_valuations_set W f)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [V.cast_zmod_mul (sV _) (bV _), Algebra.smul_def]
      exact congrArg _ (Λ.self ⟨⟨V, hV⟩, j⟩)
    · intro V' _ hV'
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [V.cast_zmod_mul (sV _) (bV _), Λ.other ⟨V', j⟩ ⟨V, hV⟩ (Ne.symm hV'), mul_zero]
    · simp
  refine V.valuation_eq_one_iff_unit_map_nonzero.1 fun e => ?_
  rw [h_main_bound_4] at e
  have := Fintype.linearIndependent_iff.1 (Λ.c ⟨V, hV⟩).linearIndependent μ e ring_int_embedding
  exact V.valuation_eq_one_iff_unit_map_nonzero.2 (h1 V hV) (congrArg Subtype.val this)

theorem algebraic_independent_cons (hf : Transcendental K f) (Λ : valuation_basis_data W f) [Fintype (relevant_valuations_set W f)] :
    LinearIndependent K⟮f⟯ Λ.b := by
  classical
  refine Fintype.linearIndependent_iff.2 fun g hg i => by_contra fun hi => ?_
  obtain ⟨t, t0, _, V, _, h1⟩ := frame_K_nonzero h hW hf Λ (a := fun i => (g i : L)) (fun i => (g i).2)
    ⟨i, fun e => hi (Subtype.ext e)⟩
  have : ∑ i, (g i : L) / algebraMap K L t * Λ.b i = (algebraMap K L t)⁻¹ * ∑ i, g i • Λ.b i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]; ring
  rw [this, hg, mul_zero, map_zero] at h1
  exact zero_ne_one h1

theorem pad_with_one (hf : Transcendental K f) (Λ : valuation_basis_data W f) [Fintype (relevant_valuations_set W f)]
    {a : (Σ V : relevant_valuations_set W f, Fin (Λ.d V)) → L} (ha : ∀ i, a i ∈ K⟮f⟯)
    (hx : ∀ V ∈ relevant_valuations_set W f, ∑ i, a i * Λ.b i ∈ V.V) : ∀ i, ∀ V ∈ relevant_valuations_set W f, a i ∈ V.V := by
  classical
  by_contra hc
  push_neg at hc
  obtain ⟨choice_I2_lower_bound, eval_subst_valuation, hV1, hi1⟩ := hc
  obtain ⟨t, t0, ht, V, hV, h1⟩ := frame_K_nonzero h hW hf Λ ha ⟨choice_I2_lower_bound, fun e => hi1 (e ▸ eval_subst_valuation.V.zero_mem)⟩
  have scaled_product_as_nonneg_real : t ∉ W := fun level_weight => hi1 (by
    have := eval_subst_valuation.V.mul_mem _ _ (ht choice_I2_lower_bound eval_subst_valuation hV1) ((constant_function_in_set eval_subst_valuation t).2 level_weight)
    rwa [div_mul_cancel₀ _ ((_root_.map_ne_zero (algebraMap K L)).2 t0)] at this)
  have drop_prefix_x : W.valuation t⁻¹ < 1 := (valuation_lt_one_iff_valuation_ring_lifting_residue W (inv_ne_zero t0)).2 (by rwa [inv_inv])
  have : ∑ i, a i / algebraMap K L t * Λ.b i = (∑ i, a i * Λ.b i) * algebraMap K L t⁻¹ := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_inv₀]; ring
  rw [this] at h1
  have := valuation_mul_lt_one_right V.V (hx V hV) ((algebraMap_valuation_lt_one_iff V _).2 drop_prefix_x)
  rw [h1] at this; exact lt_irrefl _ this

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_basis_trace_duality
