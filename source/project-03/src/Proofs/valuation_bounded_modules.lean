module
public import Proofs.divisor_module_valuation

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace valuation_derivation_degree.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

variable (k F) in
def valuation_module : Submodule F (place_type_measure_minkowski_constructions k F → F) where
  carrier := {α | ∃ D, α ∈ bounded_functional_submodule D}
  zero_mem' := ⟨0, zero_mem _⟩
  add_mem' := fun ⟨D, a⟩ ⟨E, b⟩ => ⟨D ⊔ E, fun P => Valuation.map_add_le _
    ((a P).trans (WithZero.exp_le_exp.2 (le_sup_left (a := D) P)))
    ((b P).trans (WithZero.exp_le_exp.2 (le_sup_right (a := D) P)))⟩
  smul_mem' f α := fun ⟨D, a⟩ => by
    rcases eq_or_ne f 0 with rfl | h
    · exact ⟨0, by simp⟩
    · exact ⟨D - monomial_weight k f, fun P => by
        simpa [P.v_as_polynomial_in_V h, valuation_of_element, sub_eq_neg_add] using mul_le_mul_right (a P) (P.1 f)⟩

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem smul_bounded_by_sum_divisor {D E : derivation_structure_standard_etale_charts k F} {f : F} {α} (hf : f ∈ bounded_element_submodule D) (h : α ∈ bounded_functional_submodule E) : f • α ∈ bounded_functional_submodule (D + E) :=
  fun P => by simpa using mul_le_mul' (hf P) (h P)

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem bounded_mono_divisor {D E : derivation_structure_standard_etale_charts k F} (h : D ≤ E) : bounded_functional_submodule D ≤ bounded_functional_submodule E :=
  fun _ a P => (a P).trans (WithZero.exp_le_exp.2 (h P))

theorem constant_function_bounded (f : F) : (fun _ => f) ∈ valuation_module k F := by
  simpa [Pi.smul_def] using (valuation_module k F).smul_mem f (x := fun _ => 1) ⟨0, fun P => by simp⟩

def projective_bounded_module (D : derivation_structure_standard_etale_charts k F) : Submodule k (valuation_module k F) :=
  (bounded_functional_submodule D ⊔ LinearMap.range (LinearMap.pi fun _ => LinearMap.id)).comap
    ((valuation_module k F).subtype.restrictScalars k)

theorem mem_projective_bounded_iff {D : derivation_structure_standard_etale_charts k F} {α : valuation_module k F} : α ∈ projective_bounded_module D ↔ ∃ f : F, (α.1 - fun _ => f) ∈ bounded_functional_submodule D :=
  Submodule.mem_sup.trans ⟨fun ⟨_, a, _, ⟨f, b⟩, e⟩ => ⟨f, by
    rwa [show α.1 - (fun _ => f) = _ from sub_eq_of_eq_add (b ▸ e.symm)]⟩,
    fun ⟨f, h⟩ => ⟨_, h, _, ⟨f, rfl⟩, sub_add_cancel _ _⟩⟩

open Classical in
theorem rank_increment_on_point_addition (D : derivation_structure_standard_etale_charts k F) (P : place_type_measure_minkowski_constructions k F) : ∃ e, projective_bounded_module (D + scaled_base_point P) = projective_bounded_module D ⊔ k ∙ e ∧
    bounded_dimension (D + scaled_base_point P) = bounded_dimension D + (if e ∈ projective_bounded_module D then 1 else 0) := by
  classical
  have boolean_component_weight : P.1 (P.u ^ (-(D P + 1))) = WithZero.exp (D P + 1) := by
    rw [map_zpow₀, P.valuation_uniformizer_properties.1, ← WithZero.exp_zsmul]
    simp
  have he : Pi.single P (P.u ^ (-(D P + 1))) ∈ bounded_functional_submodule (D + scaled_base_point P) := fun Q => by
    rcases eq_or_ne Q P with rfl | c
    · simp only [Pi.single_eq_same, boolean_component_weight]
      simp
    · simp [c]
  have sp : ∀ α ∈ bounded_functional_submodule (D + scaled_base_point P), ∃ a : k, α - a • (Pi.single P (P.u ^ (-(D P + 1))) : place_type_measure_minkowski_constructions k F → F) ∈ bounded_functional_submodule D :=
    fun α h => ⟨P.ev (α P / P.u ^ (-(D P + 1))), fun Q => by
      rcases eq_or_ne Q P with rfl | c
      · have n : Q.u ^ (-(D Q + 1)) ≠ 0 := zpow_ne_zero _ Q.valuation_uniformizer_properties.2.2
        have := Q.ring_hom_to_spec_construction (f := α Q / Q.u ^ (-(D Q + 1))) (by
          rw [map_div₀, boolean_component_weight, div_le_one₀ WithZero.exp_pos]
          simpa using h Q)
        rw [div_sub' n, map_div₀, boolean_component_weight, div_lt_one₀ WithZero.exp_pos, WithZero.exp_add, mul_comm (_ ^ _),
          ← Algebra.smul_def] at this
        simpa using (WithZero.lt_mul_exp_iff_le (by simp)).1 this
      · simpa [c, c.symm] using h Q⟩
  have le : D ≤ D + scaled_base_point P := le_add_of_nonneg_right (by simp)
  refine ⟨⟨_, _, he⟩, le_antisymm (fun α h => ?_) (sup_le (Submodule.comap_mono
    (sup_le_sup_right (bounded_mono_divisor le) _)) ((Submodule.span_singleton_le_iff_mem _ _).2
      (mem_projective_bounded_iff.2 ⟨0, by simpa [← Pi.zero_def] using he⟩))), ?_⟩
  · obtain ⟨f, hf⟩ := mem_projective_bounded_iff.1 h
    obtain ⟨a, ha⟩ := sp _ hf
    rw [← sub_add_cancel α (a • ⟨_, _, he⟩)]
    exact Submodule.add_mem_sup (mem_projective_bounded_iff.2 ⟨f, by rwa [sub_right_comm] at ha⟩)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have b := degree_change_by_polynomial (D + scaled_base_point P) P
  rw [add_sub_cancel_right] at b
  split_ifs with c
  · obtain ⟨f, hf⟩ := mem_projective_bounded_iff.1 c
    refine b.2.antisymm (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (valuation_set_monotone_valuation_derivation_degree le) fun e => ?_))
    have : (fun _ => f) ∈ bounded_functional_submodule D := e.ge (by simpa using sub_mem he (bounded_mono_divisor le hf) : (fun _ => f) ∈ bounded_functional_submodule (D + scaled_base_point P))
    have := (by simpa using add_mem hf this : Pi.single P (P.u ^ (-(D P + 1))) ∈ bounded_functional_submodule D) P
    rw [Pi.single_eq_same, boolean_component_weight, WithZero.exp_le_exp] at this
    omega
  · refine (Submodule.finrank_mono fun f hf => ?_).antisymm b.1
    obtain ⟨a, ha⟩ := sp (fun _ => f) hf
    rcases eq_or_ne a 0 with rfl | a0
    · exact (by simpa using ha : (fun _ => f) ∈ bounded_functional_submodule D)
    · refine (c ((Submodule.smul_mem_iff _ a0).1 (mem_projective_bounded_iff.2 ⟨f, ?_⟩))).elim
      simpa using neg_mem ha

theorem full_module_when_degree_matches {D : derivation_structure_standard_etale_charts k F} (h : (bounded_dimension D : ℤ) + genus_2 k F = D.degree + 1) : projective_bounded_module D = ⊤ := by
  have a : ∀ (l : Multiset (place_type_measure_minkowski_constructions k F)), 0 ≤ (l.map scaled_base_point).sum ∧ projective_bounded_module (D + (l.map scaled_base_point).sum) = projective_bounded_module D := fun l => by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons P l ih =>
      have p0 : (0 : derivation_structure_standard_etale_charts k F) ≤ scaled_base_point P := by simp
      rw [Multiset.map_cons, Multiset.sum_cons, add_comm (scaled_base_point P), ← add_assoc]
      refine ⟨add_nonneg ih.1 p0, ?_⟩
      obtain ⟨e, e₁, e₂⟩ := rank_increment_on_point_addition (D + (l.map scaled_base_point).sum) P
      have b := valuation_degree_equality_preserved_under_extension (le_add_of_nonneg_right ih.1) h
      have c := valuation_degree_equality_preserved_under_extension ((le_add_of_nonneg_right ih.1).trans (le_add_of_nonneg_right p0)) h
      rw [map_add _ _ (scaled_base_point P), Finsupp.degree_single, e₂] at c
      split_ifs at c with m
      · rw [e₁, sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 m), ih.2]
      · omega
  refine eq_top_iff.2 fun α _ => ?_
  obtain ⟨E, hE⟩ := α.2
  have n : 0 ≤ D ⊔ E - D := sub_nonneg.2 le_sup_left
  obtain ⟨y, hy⟩ := nonneg_finsupp_decomposition n (Int.toNat_of_nonneg (Finset.sum_nonneg fun P _ => n P)).symm
  rw [← (a (Finset.univ.val.map y)).2, Multiset.map_map]
  refine mem_projective_bounded_iff.2 ⟨0, ?_⟩
  rw [show D + (Multiset.map (scaled_base_point ∘ y) Finset.univ.val).sum = D ⊔ E from
    (congrArg _ hy.symm).trans (add_sub_cancel _ _)]
  simpa [← Pi.zero_def] using bounded_mono_divisor le_sup_right hE

theorem dual_annihilator_finite_dimensional (D : derivation_structure_standard_etale_charts k F) : FiniteDimensional k (projective_bounded_module D).dualAnnihilator ∧
    (bounded_dimension D : ℤ) + genus_2 k F = D.degree + 1 + finrank k (projective_bounded_module D).dualAnnihilator := by
  suffices h : FiniteDimensional k (valuation_module k F ⧸ projective_bounded_module D) ∧
      (bounded_dimension D : ℤ) + genus_2 k F = D.degree + 1 + finrank k (valuation_module k F ⧸ projective_bounded_module D) by
    have := h.1
    have e := (projective_bounded_module D).dualQuotEquivDualAnnihilator
    exact ⟨e.finiteDimensional, by rw [← e.finrank_eq, Subspace.dual_finrank_eq, h.2]⟩
  obtain ⟨N, hN⟩ := canonical_galois_element_satisfies_property (k := k) (F := F)
  obtain ⟨P⟩ : Nonempty (place_type_measure_minkowski_constructions k F) := inferInstance
  obtain ⟨n, hn⟩ : ∃ n : ℕ, N ≤ D.degree + n := ⟨(N - D.degree).toNat, by omega⟩
  induction n generalizing D with
  | zero =>
    have := hN D (by simpa using hn)
    rw [full_module_when_degree_matches this]
    exact ⟨inferInstance, by simp [this, finrank_zero_of_subsingleton]⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (D + scaled_base_point P) (by simp; omega)
    obtain ⟨e, e₁, e₂⟩ := rank_increment_on_point_addition D P
    have q := Submodule.quotientQuotientEquivQuotientSup (projective_bounded_module D) (k ∙ e)
    rw [e₁] at a b
    rw [Submodule.map_span, Set.image_singleton] at q
    have := q.symm.finiteDimensional
    have f := Module.Finite.of_submodule_quotient (k ∙ (projective_bounded_module D).mkQ e)
    refine ⟨f, ?_⟩
    rw [← Submodule.finrank_quotient_add_finrank (k ∙ (projective_bounded_module D).mkQ e), q.finrank_eq]
    rw [map_add, Finsupp.degree_single, e₂] at b
    split_ifs at b with m
    · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 m, Submodule.span_zero_singleton,
        finrank_bot]
      omega
    · rw [Submodule.mkQ_apply, finrank_span_singleton (mt (Submodule.Quotient.mk_eq_zero _).1 m)]
      omega

def multiply_by_function_linear_map (ω : Dual k (valuation_module k F)) : F →ₗ[k] Dual k (valuation_module k F) where
  toFun f := ω ∘ₗ DistribSMul.toLinearMap k _ f
  map_add' a b := by ext; simp [add_smul]
  map_smul' c a := by ext; simp

theorem eval_multiply_by_function (ω : Dual k (valuation_module k F)) (f : F) (α) : multiply_by_function_linear_map ω f α = ω (f • α) := rfl

theorem dual_annihilator_membership_iff {ω : Dual k (valuation_module k F)} {D : derivation_structure_standard_etale_charts k F} : ω ∈ (projective_bounded_module D).dualAnnihilator ↔
    (∀ f, ω ⟨_, constant_function_bounded f⟩ = 0) ∧ ∀ α : valuation_module k F, α.1 ∈ bounded_functional_submodule D → ω α = 0 := by
  rw [Submodule.mem_dualAnnihilator]
  refine ⟨fun h => ⟨fun f => h _ (mem_projective_bounded_iff.2 ⟨f, by simp⟩), fun α a =>
    h _ (mem_projective_bounded_iff.2 ⟨0, by simpa [← Pi.zero_def] using a⟩)⟩, fun h α a => ?_⟩
  obtain ⟨f, hf⟩ := mem_projective_bounded_iff.1 a
  simpa [h.1] using h.2 (α - ⟨_, constant_function_bounded f⟩) hf

theorem annihilator_shift_by_divisor {ω : Dual k (valuation_module k F)} {D B : derivation_structure_standard_etale_charts k F} (h : ω ∈ (projective_bounded_module D).dualAnnihilator) {f : F}
    (hf : f ∈ bounded_element_submodule B) : multiply_by_function_linear_map ω f ∈ (projective_bounded_module (D - B)).dualAnnihilator :=
  dual_annihilator_membership_iff.2 ⟨fun g => (dual_annihilator_membership_iff.1 h).1 (f * g), fun α a => (dual_annihilator_membership_iff.1 h).2 _
    (by simpa using smul_bounded_by_sum_divisor hf a)⟩

theorem injective_multiplication_map {ω : Dual k (valuation_module k F)} (h : ω ≠ 0) : Function.Injective (multiply_by_function_linear_map ω) :=
  (injective_iff_map_eq_zero _).2 fun f e => by_contra fun c => h (LinearMap.ext fun α => by
    simpa [eval_multiply_by_function, c] using LinearMap.congr_fun e (f⁻¹ • α))

theorem surjective_onto_annihilator {ω ω' : Dual k (valuation_module k F)} {D : derivation_structure_standard_etale_charts k F} (h : ω ∈ (projective_bounded_module D).dualAnnihilator)
    (h' : ω' ∈ (projective_bounded_module D).dualAnnihilator) (h₀ : ω ≠ 0) : ∃ f, multiply_by_function_linear_map ω f = ω' := by
  obtain ⟨P⟩ : Nonempty (place_type_measure_minkowski_constructions k F) := inferInstance
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = |D.degree| + 3 * genus_2 k F + 1 := ⟨_, rfl⟩
  let B := Finsupp.single P n
  let L := ((multiply_by_function_linear_map ω ∘ₗ (bounded_element_submodule B).subtype).coprod (multiply_by_function_linear_map ω' ∘ₗ (bounded_element_submodule B).subtype)).codRestrict
    (projective_bounded_module (D - B)).dualAnnihilator fun x => add_mem (annihilator_shift_by_divisor h x.1.2) (annihilator_shift_by_divisor h' x.2.2)
  obtain ⟨_, a⟩ := dual_annihilator_finite_dimensional (D - B)
  have b := degree_plus_one_le_val_plus_bound B
  have d := le_abs_self D.degree
  have d' := neg_abs_le D.degree
  rw [bounded_dimension, negative_degree_divisor_is_bot (by simp [B]; omega), finrank_bot] at a
  obtain ⟨x, x₁, x₂⟩ := (Submodule.ne_bot_iff _).1 (L.ker_ne_bot_of_finrank_lt (by
    rw [finrank_prod]
    simp [B, bounded_dimension] at a b ⊢
    omega))
  replace x₁ : multiply_by_function_linear_map ω x.1 + multiply_by_function_linear_map ω' x.2 = 0 := congrArg Subtype.val x₁
  have g_at_base : x.2.1 ≠ 0 := fun z => x₂ (Prod.ext (Subtype.ext (injective_multiplication_map h₀ (by simpa [z] using x₁)))
    (Subtype.ext z))
  refine ⟨-(x.1 / x.2), LinearMap.ext fun α => ?_⟩
  have := LinearMap.congr_fun x₁ (x.2.1⁻¹ • α)
  simp only [LinearMap.add_apply, eval_multiply_by_function, smul_inv_smul₀ g_at_base, smul_smul, LinearMap.zero_apply] at this
  rw [eval_multiply_by_function, neg_smul, map_neg, div_eq_mul_inv, neg_eq_of_add_eq_zero_right this]

theorem exists_linear_map_extending_eval : ∃ (ω : (place_type_measure_minkowski_constructions k F → F) →ₗ[k] k) (W : derivation_structure_standard_etale_charts k F), differential_form_structure ω W := by
  classical
  obtain ⟨P⟩ : Nonempty (place_type_measure_minkowski_constructions k F) := inferInstance
  obtain ⟨_, a⟩ := dual_annihilator_finite_dimensional (Finsupp.single P (-2) : derivation_structure_standard_etale_charts k F)
  rw [bounded_dimension, negative_degree_divisor_is_bot (by simp), finrank_bot, Finsupp.degree_single] at a
  obtain ⟨ω, w₁, w₂⟩ := (Submodule.ne_bot_iff (projective_bounded_module (Finsupp.single P (-2))).dualAnnihilator).1
    fun e => by
      rw [e, finrank_bot] at a
      omega
  obtain ⟨N, hN⟩ := canonical_galois_element_satisfies_property (k := k) (F := F)
  obtain ⟨_, ⟨W, hW, rfl⟩, height_max_height_cardinality_instances⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ D : derivation_structure_standard_etale_charts k F, ω ∈ (projective_bounded_module D).dualAnnihilator ∧ D.degree = n)
    ⟨N, by
      rintro _ ⟨D, h, rfl⟩
      by_contra c
      rw [full_module_when_degree_matches (hN D (by omega)), Submodule.dualAnnihilator_top] at h
      exact w₂ h⟩ ⟨_, _, w₁, rfl⟩
  obtain ⟨ω', e⟩ := LinearMap.exists_extend (p := (valuation_module k F).restrictScalars k) ω
  have e' : ∀ α : valuation_module k F, ω' α = ω α := LinearMap.congr_fun e
  refine ⟨ω', W, fun f => (e' ⟨_, constant_function_bounded f⟩).trans ((dual_annihilator_membership_iff.1 hW).1 f), fun D => ⟨fun h => ?_,
    fun h α a => (e' ⟨α, _, a⟩).trans ((dual_annihilator_membership_iff.1 hW).2 _ (bounded_mono_divisor h a))⟩⟩
  refine le_sup_left.trans (finsupp_antisymm_of_le_degree le_sup_right (height_max_height_cardinality_instances _ ⟨_, dual_annihilator_membership_iff.2 ⟨(dual_annihilator_membership_iff.1 hW).1,
    fun α a => ?_⟩, rfl⟩)).ge
  have b : (fun Q => if W Q ≤ D Q then α.1 Q else 0) ∈ bounded_functional_submodule D := fun Q => by
    by_cases c : W Q ≤ D Q
    · simpa [c] using a Q
    · simp [c]
  have := (dual_annihilator_membership_iff.1 hW).2 (α - ⟨_, _, b⟩) fun Q => by
    by_cases c : W Q ≤ D Q
    · simp [c]
    · simpa [c, (not_le.1 c).le] using a Q
  rwa [map_sub, ← e' ⟨_, _, b⟩, h _ b, sub_zero] at this

theorem differential_form_structure.implies_valuation_derivation_degree {ω : (place_type_measure_minkowski_constructions k F → F) →ₗ[k] k} {W : derivation_structure_standard_etale_charts k F} (h : differential_form_structure ω W) : v_degree_decomposition_property W := fun D => by
  let ω' : Dual k (valuation_module k F) := ω ∘ₗ (valuation_module k F).subtype.restrictScalars k
  have m : ∀ E, ω' ∈ (projective_bounded_module E).dualAnnihilator ↔ E ≤ W := fun E => dual_annihilator_membership_iff.trans
    ((and_iff_right h.const).trans (Iff.trans ⟨fun a α b => a ⟨α, _, b⟩ b, fun a α => a α⟩ (h.kill E)))
  obtain ⟨P⟩ : Nonempty (place_type_measure_minkowski_constructions k F) := inferInstance
  have n : ω' ≠ 0 := fun z => by simpa using (m (W + scaled_base_point P)).1 (z ▸ zero_mem _) P
  rw [(dual_annihilator_finite_dimensional D).2, bounded_dimension, (Submodule.equivMapOfInjective _ (injective_multiplication_map n) _).finrank_eq]
  refine congrArg (fun U : Submodule k _ => D.degree + 1 + (finrank k U : ℤ))
    (le_antisymm (fun η a => ?_) ?_)
  · obtain ⟨f, rfl⟩ := surjective_onto_annihilator ((m _).2 inf_le_right) (Submodule.dualAnnihilator_anti
      (Submodule.comap_mono (sup_le_sup_right (bounded_mono_divisor (inf_le_left (a := D))) _)) a) n
    refine Submodule.mem_map_of_mem ?_
    rcases eq_or_ne f 0 with rfl | pair_zero_eq_encode_decode_state
    · exact zero_mem _
    have := annihilator_shift_by_divisor a ((mem_divisor_module_iff (D := monomial_weight k f) (inv_ne_zero pair_zero_eq_encode_decode_state)).2 (by
      rw [← p_adic_val_times_p_pow_m (inv_ne_zero pair_zero_eq_encode_decode_state) pair_zero_eq_encode_decode_state, inv_mul_cancel₀ pair_zero_eq_encode_decode_state, valuation_zero_iff_algebraic.2 ⟨1, map_one _⟩]))
    rw [show multiply_by_function_linear_map (multiply_by_function_linear_map ω' f) f⁻¹ = ω' from LinearMap.ext fun α => by simp [eval_multiply_by_function, pair_zero_eq_encode_decode_state], m] at this
    rw [mem_divisor_module_iff pair_zero_eq_encode_decode_state, ← add_sub_assoc, sub_nonneg, add_comm]
    exact sub_le_iff_le_add.1 this
  · rintro _ ⟨f, hf, rfl⟩
    simpa using annihilator_shift_by_divisor ((m W).2 le_rfl) hf

theorem v_degree_decomposition_property.field_extension_degree {W : derivation_structure_standard_etale_charts k F} (h : v_degree_decomposition_property W) :
    W.degree = 2 * (genus_2 k F : ℤ) - 2 ∧ bounded_dimension W = genus_2 k F := by
  have a := h 0
  have b := h W
  rw [sub_zero, zero_divisor_content_one, map_zero] at a
  rw [sub_self, zero_divisor_content_one] at b
  omega

end valuation_derivation_degree.V

end
