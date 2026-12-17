import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem exists_complementary_finite_dim_submodule {V : Type} [AddCommGroup V] [Module k V]
    (A B X : Submodule k V) (h_mul_le_11 : A ≤ X) (hQ : FiniteDimensional k (V ⧸ (A ⊔ B)))
    (hXB : FiniteDimensional k ↥(X ⊓ B)) :
    ∃ W : Submodule k V, FiniteDimensional k W ∧ X ≤ A ⊔ W := by
  set p : Submodule k X := Submodule.comap X.subtype (A ⊔ B) with hp
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl p
  have existence_of_differentiable_determinant_function : LinearMap.ker ((A ⊔ B).mkQ ∘ₗ X.subtype) = p := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hfin : FiniteDimensional k (X ⧸ p) := by
    rw [← existence_of_differentiable_determinant_function]
    exact Module.Finite.equiv (LinearMap.quotKerEquivRange _).symm
  have h_support_finite_8 : FiniteDimensional k q := Module.Finite.equiv (Submodule.quotientEquivOfIsCompl p q hq)
  refine ⟨q.map X.subtype ⊔ (X ⊓ B), inferInstance, ?_⟩
  intro x hx
  have htop : (⟨x, hx⟩ : X) ∈ p ⊔ q := by rw [hq.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp htop
  have h_dist : (y : V) ∈ (A ⊔ B) ⊓ X := ⟨hy, y.2⟩
  rw [sup_inf_assoc_of_le B h_mul_le_11] at h_dist
  have hx' : x = (y : V) + (z : V) := by rw [← Submodule.coe_add, hyz]
  rw [hx']
  refine Submodule.add_mem _ ?_ ?_
  · refine (sup_le_sup_left ?_ A) h_dist
    exact le_trans (by rw [inf_comm]) le_sup_right
  · exact Submodule.mem_sup_right (Submodule.mem_sup_left ⟨z, hz, rfl⟩)

private theorem linear_map_power_pointwise_factorization (C : ↥(finite_support_valuations_span k F) →ₗ[k] ↥(finite_support_valuations_span k F))
    (c : valuation_subring_data_reduced_basis_valuation k F → F →ₗ[k] F)
    (hC : ∀ v P, (C v : valuation_subring_data_reduced_basis_valuation k F → F) P = c P ((v : valuation_subring_data_reduced_basis_valuation k F → F) P)) (j : ℕ)
    (v : ↥(finite_support_valuations_span k F)) (P : valuation_subring_data_reduced_basis_valuation k F) :
    ((C ^ j) v : valuation_subring_data_reduced_basis_valuation k F → F) P = (c P ^ j) ((v : valuation_subring_data_reduced_basis_valuation k F → F) P) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih => rw [pow_succ, Module.End.mul_apply, ih, hC, pow_succ, Module.End.mul_apply]

private theorem pi_single_in_special_submodule (P : valuation_subring_data_reduced_basis_valuation k F) (w : F) :
    (Pi.single P w : valuation_subring_data_reduced_basis_valuation k F → F) ∈ finite_support_valuations_span k F := by
  apply Submodule.subset_span
  refine (Set.finite_singleton P).subset fun Q hQ => ?_
  by_contra kernel_nonzero
  exact hQ (by rw [Pi.single_eq_of_ne kernel_nonzero]; exact Or.inl rfl)

private theorem linear_map_trace_decomposition (hT : invariant_submodule_trace_decomposition) (C : ↥(finite_support_valuations_span k F) →ₗ[k] ↥(finite_support_valuations_span k F))
    (c : valuation_subring_data_reduced_basis_valuation k F → F →ₗ[k] F)
    (hC : ∀ v P, (C v : valuation_subring_data_reduced_basis_valuation k F → F) P = c P ((v : valuation_subring_data_reduced_basis_valuation k F → F) P))
    (S : Finset (valuation_subring_data_reduced_basis_valuation k F)) (hS : ∀ P ∉ S, c P * c P = 0) (hP : ∀ P ∈ S, eventually_finite_rank_endomorphism (c P)) :
    eventually_finite_rank_endomorphism C ∧ stable_trace C = ∑ P ∈ S, stable_trace (c P) := by
  choose n hn using hP
  let m : valuation_subring_data_reduced_basis_valuation k F → ℕ := fun P => if h : P ∈ S then n P h else 0
  let def_bounded_approximation_arrays_2 : valuation_subring_data_reduced_basis_valuation k F → Submodule k F :=
    fun P => if P ∈ S then LinearMap.range (c P ^ m P) else ⊥
  have h_mem_filter_5 : ∀ P (h : P ∈ S), m P = n P h := fun P h => by simp [m, h]
  have h_range_eq_2 : ∀ P ∈ S, def_bounded_approximation_arrays_2 P = LinearMap.range (c P ^ m P) := fun P h => by simp [def_bounded_approximation_arrays_2, h]
  have unit_cong_trivial : ∀ P ∉ S, def_bounded_approximation_arrays_2 P = ⊥ := fun P h => by simp [def_bounded_approximation_arrays_2, h]
  have h_finite_dim_units : ∀ P ∈ S, FiniteDimensional k ↥(def_bounded_approximation_arrays_2 P) := fun P h => by
    rw [h_range_eq_2 P h, h_mem_filter_5 P h]; exact hn P h
  have c_maps_into_pair : ∀ P, ∀ w ∈ def_bounded_approximation_arrays_2 P, c P w ∈ def_bounded_approximation_arrays_2 P := by
    intro P w hw
    by_cases h : P ∈ S
    · rw [h_range_eq_2 P h] at hw ⊢
      obtain ⟨u, rfl⟩ := hw
      refine ⟨c P u, ?_⟩
      have := congrArg (fun φ : F →ₗ[k] F => φ u) ((Commute.refl (c P)).pow_left (m P)).eq
      simpa using this
    · rw [unit_cong_trivial P h, Submodule.mem_bot] at hw ⊢
      rw [hw, map_zero]
  let W : Submodule k ↥(finite_support_valuations_span k F) := (Submodule.pi Set.univ def_bounded_approximation_arrays_2).comap (finite_support_valuations_span k F).subtype
  have h_mem_iff_4 : ∀ v, v ∈ W ↔ ∀ P, (v : valuation_subring_data_reduced_basis_valuation k F → F) P ∈ def_bounded_approximation_arrays_2 P := by
    intro v; simp [W, Submodule.mem_pi]
  have hinv : ∀ v ∈ W, C v ∈ W := by
    intro v frame_derivative_formula
    rw [h_mem_iff_4] at frame_derivative_formula ⊢
    intro P
    rw [hC]
    exact c_maps_into_pair P _ (frame_derivative_formula P)
  have house_pow_le_pow_house : ∀ v, (C ^ ((∑ P ∈ S, m P) + 2)) v ∈ W := by
    intro v
    rw [h_mem_iff_4]
    intro P
    rw [linear_map_power_pointwise_factorization C c hC]
    by_cases h : P ∈ S
    · rw [h_range_eq_2 P h]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
        ((Finset.single_le_sum (fun Q _ => Nat.zero_le (m Q)) h).trans (Nat.le_add_right _ 2))
      rw [hd, pow_add, Module.End.mul_apply]
      exact LinearMap.mem_range_self _ _
    · rw [unit_cong_trivial P h, Submodule.mem_bot, pow_add, pow_two, hS P h, mul_zero, LinearMap.zero_apply]
  let pr : ∀ P, ↥W →ₗ[k] ↥(def_bounded_approximation_arrays_2 P) := fun P => LinearMap.codRestrict (def_bounded_approximation_arrays_2 P)
    ((LinearMap.proj P).comp ((finite_support_valuations_span k F).subtype.comp W.subtype)) (fun v => (h_mem_iff_4 v.1).1 v.2 P)
  have h_single_in_span : ∀ P (w : ↥(def_bounded_approximation_arrays_2 P)), (⟨Pi.single P (w : F), pi_single_in_special_submodule P w⟩ : ↥(finite_support_valuations_span k F)) ∈ W := by
    intro P w
    rw [h_mem_iff_4]
    intro Q
    by_cases hQ : Q = P
    · subst hQ; simp
    · simp only [Pi.single_eq_of_ne hQ]; exact (def_bounded_approximation_arrays_2 Q).zero_mem
  let ι : ∀ P, ↥(def_bounded_approximation_arrays_2 P) →ₗ[k] ↥W := fun P => LinearMap.codRestrict W
    (LinearMap.codRestrict (finite_support_valuations_span k F) ((LinearMap.single k (fun _ : valuation_subring_data_reduced_basis_valuation k F => F) P).comp
      (def_bounded_approximation_arrays_2 P).subtype) (fun w => pi_single_in_special_submodule P w)) (fun w => h_single_in_span P w)
  have h_pi_single : ∀ P (w : ↥(def_bounded_approximation_arrays_2 P)), (((ι P w : ↥(finite_support_valuations_span k F))) : valuation_subring_data_reduced_basis_valuation k F → F) = Pi.single P (w : F) :=
    fun P w => rfl
  have h_pr_coe_eq : ∀ P (v : ↥W), ((pr P v : F)) = ((v : ↥(finite_support_valuations_span k F)) : valuation_subring_data_reduced_basis_valuation k F → F) P :=
    fun P v => rfl
  have hsum : ∀ v : ↥W, ∑ P ∈ S, ι P (pr P v) = v := by
    intro v
    apply Subtype.ext; apply Subtype.ext; funext Q
    simp only [Submodule.coe_sum, Finset.sum_apply, h_pi_single, h_pr_coe_eq]
    rw [Finset.sum_pi_single]
    split_ifs with hQ
    · rfl
    · have := (h_mem_iff_4 v.1).1 v.2 Q
      rw [unit_cong_trivial Q hQ, Submodule.mem_bot] at this
      exact this.symm
  have : ∀ P : ↥S, FiniteDimensional k ↥(def_bounded_approximation_arrays_2 (P : valuation_subring_data_reduced_basis_valuation k F)) := fun P => h_finite_dim_units P.1 P.2
  have h_finite_dim_2 : FiniteDimensional k ↥W := by
    refine FiniteDimensional.of_injective (LinearMap.pi fun P : ↥S => pr P.1) ?_
    intro v w hvw
    rw [← hsum v, ← hsum w]
    refine Finset.sum_congr rfl fun P hP => ?_
    have := congrFun hvw ⟨P, hP⟩
    simp only [LinearMap.pi_apply] at this
    rw [this]
  obtain ⟨hfin, pred_trace⟩ := hT k _ C W _ hinv h_finite_dim_2 house_pow_le_pow_house
  refine ⟨hfin, pred_trace.trans ?_⟩
  have hsplit : C.restrict hinv = ∑ P ∈ S, (C.restrict hinv ∘ₗ ι P) ∘ₗ pr P := by
    refine LinearMap.ext fun v => ?_
    conv_lhs => rw [← hsum v]
    rw [map_sum, LinearMap.sum_apply]
    rfl
  rw [hsplit, map_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  have := h_finite_dim_units P hP
  rw [LinearMap.trace_comp_comm']
  have unit_congruence_membership : ∀ w, (c P ^ m P) w ∈ def_bounded_approximation_arrays_2 P := by
    intro w; rw [h_range_eq_2 P hP]; exact LinearMap.mem_range_self _ _
  rw [(hT k F (c P) (def_bounded_approximation_arrays_2 P) (m P) (c_maps_into_pair P) (h_finite_dim_units P hP) unit_congruence_membership).2]
  congr 1
  refine LinearMap.ext fun w => Subtype.ext ?_
  change ((C ((ι P w : ↥(finite_support_valuations_span k F)))) : valuation_subring_data_reduced_basis_valuation k F → F) P = c P w
  rw [hC, h_pi_single, Pi.single_eq_same]

private def submodule_from_prime_ideal (P : valuation_subring_data_reduced_basis_valuation k F) : Submodule k F where
  carrier := P.R
  add_mem' := P.R.add_mem _ _
  zero_mem' := P.R.zero_mem
  smul_mem' c a ha := by
    rw [Algebra.smul_def]
    exact P.R.mul_mem _ _ (P.h_algebra_map_mem_3 c) ha

private noncomputable def projection_onto_ideal_complement (P : valuation_subring_data_reduced_basis_valuation k F) : F →ₗ[k] F :=
  (submodule_from_prime_ideal P).subtype ∘ₗ
    Submodule.projectionOnto _ _ (Submodule.exists_isCompl (submodule_from_prime_ideal P)).choose_spec

private theorem projection_image_in_ideal (P : valuation_subring_data_reduced_basis_valuation k F) (v : F) : projection_onto_ideal_complement P v ∈ P.R := by
  simp only [projection_onto_ideal_complement]
  exact (Submodule.projectionOnto _ _ (Submodule.exists_isCompl (submodule_from_prime_ideal P)).choose_spec v).2

private theorem eval_eq_id_on_radical (P : valuation_subring_data_reduced_basis_valuation k F) {v : F} (frame_derivative_formula : v ∈ P.R) : projection_onto_ideal_complement P v = v := by
  have := Submodule.projectionOnto_apply_left
    (Submodule.exists_isCompl (submodule_from_prime_ideal P)).choose_spec
    ⟨v, show v ∈ submodule_from_prime_ideal P from frame_derivative_formula⟩
  simpa [projection_onto_ideal_complement] using congrArg Subtype.val this

private theorem mem_bounded_functions_of_finite_exceptional {α : valuation_subring_data_reduced_basis_valuation k F → F}
    (h : {P : valuation_subring_data_reduced_basis_valuation k F | ¬ P.upper_tail_sup 0 (α P)}.Finite) : α ∈ finite_support_valuations_span k F :=
  Submodule.subset_span h

private theorem mem_constant_functions_iff {α : valuation_subring_data_reduced_basis_valuation k F → F} : α ∈ const_map_witt_vector_valuation_filtration_2 k F ↔ ∃ h : F, ∀ P, α P = h := by
  simp only [const_map_witt_vector_valuation_filtration_2, LinearMap.mem_range]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h, fun _ => rfl⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, funext fun P => (hh P).symm⟩

private def radical_submodule : Submodule k (valuation_subring_data_reduced_basis_valuation k F → F) where
  carrier := {α | ∀ P, α P ∈ P.R}
  add_mem' ha hb P := P.R.add_mem _ _ (ha P) (hb P)
  zero_mem' P := P.R.zero_mem
  smul_mem' c α hα P := by
    show c • α P ∈ P.R
    rw [Algebra.smul_def]
    exact P.R.mul_mem _ _ (P.h_algebra_map_mem_3 c) (hα P)

section approximation_data_dual_basis_matrix_structure

variable [alg_closed_char_zero_with_transcendental_ext k F]


private theorem nonvanishing_set_is_finite (morphism_evaluation_at_points : valuation_finite_support) (c : F) :
    {P : valuation_subring_data_reduced_basis_valuation k F | ¬ P.upper_tail_sup 0 c}.Finite := by
  by_cases hc : c = 0
  · exact Set.Finite.subset Set.finite_empty fun P hP => hP (Or.inl hc)
  · exact (morphism_evaluation_at_points k F c hc).subset fun P hP h => hP (Or.inr (le_of_eq h.symm))

private theorem scalar_mul_preserves_bounded (hM : valuation_multiplicative_reduced_basis_valuation) (morphism_evaluation_at_points : valuation_finite_support) (c : F) {α : valuation_subring_data_reduced_basis_valuation k F → F}
    (hα : α ∈ finite_support_valuations_span k F) : (fun P => c * α P) ∈ finite_support_valuations_span k F := by
  have h : finite_support_valuations_span k F ≤ (finite_support_valuations_span k F).comap
      (LinearMap.pi fun P : valuation_subring_data_reduced_basis_valuation k F => LinearMap.mulLeft k c ∘ₗ LinearMap.proj P) := by
    refine Submodule.span_le.mpr fun β hβ => ?_
    refine mem_bounded_functions_of_finite_exceptional (((nonvanishing_set_is_finite morphism_evaluation_at_points c).union hβ).subset fun P hP => ?_)
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hP (by simpa using P.field_valuation_mul hM h.1 h.2)
  exact h hα

private noncomputable def evaluation_linear_map_reduced_basis_valuation (hR : valuation_ring_characterization_reduced_basis_valuation) : ↥(finite_support_valuations_span k F) →ₗ[k] ↥(finite_support_valuations_span k F) :=
  (LinearMap.pi fun P : valuation_subring_data_reduced_basis_valuation k F => projection_onto_ideal_complement P ∘ₗ LinearMap.proj P).restrict fun _ _ =>
    mem_bounded_functions_of_finite_exceptional (Set.finite_empty.subset fun P hP =>
      hP ((hR k F P _).mp (projection_image_in_ideal P _)))

private noncomputable def scalar_mul_linear_map_reduced_basis_valuation (hM : valuation_multiplicative_reduced_basis_valuation) (morphism_evaluation_at_points : valuation_finite_support) (c : F) :
    ↥(finite_support_valuations_span k F) →ₗ[k] ↥(finite_support_valuations_span k F) :=
  (LinearMap.pi fun P : valuation_subring_data_reduced_basis_valuation k F => LinearMap.mulLeft k c ∘ₗ LinearMap.proj P).restrict
    fun _ hα => scalar_mul_preserves_bounded hM morphism_evaluation_at_points c hα


private def negative_valuation_submodule (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (E : divisor_data k F) :
    Submodule k (valuation_subring_data_reduced_basis_valuation k F → F) where
  carrier := {α | ∀ P, P.upper_tail_sup (-(E P)) (α P)}
  add_mem' ha hb P := hA k F P _ _ _ (ha P) (hb P)
  zero_mem' P := Or.inl rfl
  smul_mem' c α hα P := by
    show P.upper_tail_sup _ (c • α P)
    rw [Algebra.smul_def]
    simpa using P.field_valuation_mul hM (P.zero_algebraMap hC c) (hα P)


private noncomputable def support_restriction_linear_map (hI : valuation_ring_membership_char) (E : divisor_data k F) :
    ↥(bounded_element_submodule k E) →ₗ[k] ↥(finite_support_valuations_span k F) :=
  LinearMap.codRestrict (finite_support_valuations_span k F) (LinearMap.pi fun _ : valuation_subring_data_reduced_basis_valuation k F => (bounded_element_submodule k E).subtype)
    fun h => mem_bounded_functions_of_finite_exceptional (E.support.finite_toSet.subset fun P hP => by
      by_contra hE
      have h_k_exists : E P = 0 := by simpa using hE
      have := (hI k F E h).mp h.2 P
      rw [h_k_exists, neg_zero] at this
      exact hP this)


private theorem evaluation_linear_map_apply (hR : valuation_ring_characterization_reduced_basis_valuation) (v : ↥(finite_support_valuations_span k F)) (P : valuation_subring_data_reduced_basis_valuation k F) :
    ((evaluation_linear_map_reduced_basis_valuation hR v : ↥(finite_support_valuations_span k F)) : valuation_subring_data_reduced_basis_valuation k F → F) P = projection_onto_ideal_complement P ((v : valuation_subring_data_reduced_basis_valuation k F → F) P) :=
  rfl

private theorem scalar_mul_linear_map_apply_reduced_basis_valuation (hM : valuation_multiplicative_reduced_basis_valuation) (morphism_evaluation_at_points : valuation_finite_support) (c : F) (v : ↥(finite_support_valuations_span k F))
    (P : valuation_subring_data_reduced_basis_valuation k F) :
    ((scalar_mul_linear_map_reduced_basis_valuation hM morphism_evaluation_at_points c v : ↥(finite_support_valuations_span k F)) : valuation_subring_data_reduced_basis_valuation k F → F) P = c * (v : valuation_subring_data_reduced_basis_valuation k F → F) P :=
  rfl

private theorem zero_valuation_le_radical_submodule (hR : valuation_ring_characterization_reduced_basis_valuation) :
    bounded_by_divisor_span (0 : divisor_data k F) ≤ (radical_submodule : Submodule k (valuation_subring_data_reduced_basis_valuation k F → F)) :=
  Submodule.span_le.mpr fun _ hα P => (hR k F P _).mpr (by simpa using hα P)

private theorem radical_submodule_le_bounded (hR : valuation_ring_characterization_reduced_basis_valuation) :
    (radical_submodule : Submodule k (valuation_subring_data_reduced_basis_valuation k F → F)) ≤ finite_support_valuations_span k F :=
  fun _ hα => mem_bounded_functions_of_finite_exceptional (Set.finite_empty.subset fun P hP => hP ((hR k F P _).mp (hα P)))

private theorem truncated_valuation_eval (morphism_evaluation_at_points : valuation_finite_support) (c : F) (P : valuation_subring_data_reduced_basis_valuation k F) :
    neg_val_definition k c P = max 0 (-(P.to_fin_conversion c)) := by
  unfold neg_val_definition
  refine divisor_data.finite_support_sum_eval _ ?_ P
  by_cases hc : c = 0
  · subst hc
    simp [valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero]
  · exact (morphism_evaluation_at_points k F c hc).subset fun Q hQ h => hQ (by simp [h])

private theorem mem_range_of_valuation_bound (hI : valuation_ring_membership_char) (E : divisor_data k F) {v : ↥(finite_support_valuations_span k F)}
    (frame_derivative_formula : ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup (-(E P)) ((v : valuation_subring_data_reduced_basis_valuation k F → F) P)) (hd : (v : valuation_subring_data_reduced_basis_valuation k F → F) ∈ const_map_witt_vector_valuation_filtration_2 k F) :
    v ∈ LinearMap.range (support_restriction_linear_map hI E) := by
  obtain ⟨h, hh⟩ := mem_constant_functions_iff.mp hd
  have hL : h ∈ bounded_element_submodule k E := (hI k F E h).mpr fun P => hh P ▸ frame_derivative_formula P
  exact ⟨⟨h, hL⟩, Subtype.ext (funext fun P => (hh P).symm)⟩

private theorem apply_operator_preserves_membership (hM : valuation_multiplicative_reduced_basis_valuation) (morphism_evaluation_at_points : valuation_finite_support) (c : F) {v : ↥(finite_support_valuations_span k F)}
    (frame_derivative_formula : (v : valuation_subring_data_reduced_basis_valuation k F → F) ∈ const_map_witt_vector_valuation_filtration_2 k F) :
    ((scalar_mul_linear_map_reduced_basis_valuation hM morphism_evaluation_at_points c v : ↥(finite_support_valuations_span k F)) : valuation_subring_data_reduced_basis_valuation k F → F) ∈ const_map_witt_vector_valuation_filtration_2 k F := by
  obtain ⟨h, hh⟩ := mem_constant_functions_iff.mp frame_derivative_formula
  exact mem_constant_functions_iff.mpr ⟨c * h, fun P => by rw [scalar_mul_linear_map_apply_reduced_basis_valuation, hh P]⟩

private theorem existence_of_complementary_finite_dim_submodule (hI : valuation_ring_membership_char) (hF : valuation_ring_finite_dimensional) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation)
    (hC : valuation_trivial_on_base_reduced_basis_valuation) (hR : valuation_ring_characterization_reduced_basis_valuation) (morphism_evaluation_at_points : valuation_finite_support) (c : F)
    (hQ : FiniteDimensional k (↥(finite_support_valuations_span k F) ⧸ ((radical_submodule : Submodule k (valuation_subring_data_reduced_basis_valuation k F → F)).comap
      (finite_support_valuations_span k F).subtype ⊔ (const_map_witt_vector_valuation_filtration_2 k F).comap (finite_support_valuations_span k F).subtype))) :
    ∃ W : Submodule k ↥(finite_support_valuations_span k F), FiniteDimensional k W ∧
      ∀ a ∈ (radical_submodule : Submodule k (valuation_subring_data_reduced_basis_valuation k F → F)).comap (finite_support_valuations_span k F).subtype,
        scalar_mul_linear_map_reduced_basis_valuation hM morphism_evaluation_at_points c a ∈ (radical_submodule : Submodule k (valuation_subring_data_reduced_basis_valuation k F → F)).comap (finite_support_valuations_span k F).subtype ⊔ W := by
  have hE : ∀ P, neg_val_definition k c P = max 0 (-(P.to_fin_conversion c)) := truncated_valuation_eval morphism_evaluation_at_points c
  let X := (negative_valuation_submodule hM hA hC (neg_val_definition k c)).comap (finite_support_valuations_span k F).subtype
  have h_mul_le_11 : (radical_submodule : Submodule k (valuation_subring_data_reduced_basis_valuation k F → F)).comap (finite_support_valuations_span k F).subtype ≤ X := by
    intro v frame_derivative_formula
    have hv' : ∀ P : valuation_subring_data_reduced_basis_valuation k F, (v : valuation_subring_data_reduced_basis_valuation k F → F) P ∈ P.R := frame_derivative_formula
    show ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup (-(neg_val_definition k c P)) ((v : valuation_subring_data_reduced_basis_valuation k F → F) P)
    intro P
    exact P.val_mono_valuation_algebraic_properties_3 (by rw [hE]; exact neg_nonpos.mpr (le_max_left _ _)) ((hR k F P _).mp (hv' P))
  have := hF k F (neg_val_definition k c)
  have hXB : FiniteDimensional k ↥(X ⊓ (const_map_witt_vector_valuation_filtration_2 k F).comap (finite_support_valuations_span k F).subtype) :=
    Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (support_restriction_linear_map hI (neg_val_definition k c)))
      fun v frame_derivative_formula => mem_range_of_valuation_bound hI _ frame_derivative_formula.1 frame_derivative_formula.2
  obtain ⟨W, hW, h_ratio_le⟩ := exists_complementary_finite_dim_submodule _ _ X h_mul_le_11 hQ hXB
  refine ⟨W, hW, fun a ha => h_ratio_le ?_⟩
  have ha' : ∀ P : valuation_subring_data_reduced_basis_valuation k F, (a : valuation_subring_data_reduced_basis_valuation k F → F) P ∈ P.R := ha
  show ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup (-(neg_val_definition k c P)) (c * (a : valuation_subring_data_reduced_basis_valuation k F → F) P)
  intro P
  have h := P.field_valuation_mul hM (Or.inr le_rfl : P.upper_tail_sup (P.to_fin_conversion c) c) ((hR k F P _).mp (ha' P))
  refine P.val_mono_valuation_algebraic_properties_3 ?_ h
  rw [hE]
  have := le_max_right 0 (-(P.to_fin_conversion c))
  omega

private noncomputable def commutator_like_linear_map (P : valuation_subring_data_reduced_basis_valuation k F) (f g : F) : F →ₗ[k] F :=
  projection_onto_ideal_complement P ∘ₗ LinearMap.mulLeft k f ∘ₗ projection_onto_ideal_complement P ∘ₗ LinearMap.mulLeft k g -
    projection_onto_ideal_complement P ∘ₗ LinearMap.mulLeft k g ∘ₗ projection_onto_ideal_complement P ∘ₗ LinearMap.mulLeft k f

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem commutator_image_in_range (P : valuation_subring_data_reduced_basis_valuation k F) (f g u : F) : commutator_like_linear_map P f g u ∈ P.R := by
  simp only [commutator_like_linear_map, LinearMap.sub_apply, LinearMap.comp_apply]
  exact sub_mem (projection_image_in_ideal P _) (projection_image_in_ideal P _)

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem commutator_vanishes_on_range (P : valuation_subring_data_reduced_basis_valuation k F) {f g u : F} (hf : f ∈ P.R) (hg : g ∈ P.R)
    (hu : u ∈ P.R) : commutator_like_linear_map P f g u = 0 := by
  simp only [commutator_like_linear_map, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [eval_eq_id_on_radical P (mul_mem hg hu), eval_eq_id_on_radical P (mul_mem hf (mul_mem hg hu)),
    eval_eq_id_on_radical P (mul_mem hf hu), eval_eq_id_on_radical P (mul_mem hg (mul_mem hf hu))]
  ring

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem commutator_squared_is_zero (P : valuation_subring_data_reduced_basis_valuation k F) {f g : F} (hf : f ∈ P.R) (hg : g ∈ P.R) :
    commutator_like_linear_map P f g * commutator_like_linear_map P f g = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [Module.End.mul_apply, LinearMap.zero_apply]
  exact commutator_vanishes_on_range P hf hg (commutator_image_in_range P f g v)

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem nilpotent_map_annihilated (hT : invariant_submodule_trace_decomposition) (φ : F →ₗ[k] F) (h : φ * φ = 0) :
    stable_trace φ = 0 := by
  have house_pow_le_pow_house : ∀ v, (φ ^ 2) v ∈ (⊥ : Submodule k F) := fun v => by simp [pow_two, h]
  have hinv : ∀ v ∈ (⊥ : Submodule k F), φ v ∈ (⊥ : Submodule k F) := fun v frame_derivative_formula => by
    rw [Submodule.mem_bot] at frame_derivative_formula ⊢
    rw [frame_derivative_formula, map_zero]
  rw [(hT k F φ ⊥ 2 hinv inferInstance house_pow_le_pow_house).2, Subsingleton.elim (φ.restrict hinv) 0, map_zero]

end approximation_data_dual_basis_matrix_structure

theorem implication_to_reduced_basis_valuation : valuation_finite_support → conj_prop_c := by
  intro morphism_evaluation_at_points hV hL hT h_matrix_eq _ hI hF hM hA hC hR _ _ _ k F _ _ _ _ Φ f
  let A : Submodule k ↥(finite_support_valuations_span k F) :=
    (radical_submodule : Submodule k (valuation_subring_data_reduced_basis_valuation k F → F)).comap (finite_support_valuations_span k F).subtype
  let B : Submodule k ↥(finite_support_valuations_span k F) := (const_map_witt_vector_valuation_filtration_2 k F).comap (finite_support_valuations_span k F).subtype
  let π := evaluation_linear_map_reduced_basis_valuation (k := k) (F := F) hR
  let mF := scalar_mul_linear_map_reduced_basis_valuation (k := k) hM morphism_evaluation_at_points f
  let mul_X_pi := scalar_mul_linear_map_reduced_basis_valuation (k := k) hM morphism_evaluation_at_points Φ.x
  have h_img_in_a : ∀ v, π v ∈ A := fun v P => projection_image_in_ideal P _
  have pi_eq_id_on_a : ∀ v ∈ A, π v = v := fun v frame_derivative_formula => Subtype.ext (funext fun P => eval_eq_id_on_radical P (frame_derivative_formula P))
  have := hF k F 0
  have hAB : FiniteDimensional k ↥(A ⊓ B) :=
    Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (support_restriction_linear_map hI (0 : divisor_data k F)))
      fun v frame_derivative_formula => mem_range_of_valuation_bound hI _ (fun P => by simpa using (hR k F P _).mp (frame_derivative_formula.1 P)) frame_derivative_formula.2
  obtain ⟨γ, hγ⟩ := h_matrix_eq k F
  have h_aeval_eq_15 := (hγ 0).1
  have hle : Submodule.comap (finite_support_valuations_span k F).subtype (bounded_by_divisor_span (0 : divisor_data k F) ⊔ const_map_witt_vector_valuation_filtration_2 k F) ≤ A ⊔ B := by
    intro v frame_derivative_formula
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp frame_derivative_formula
    have ha' : a ∈ (radical_submodule : Submodule k (valuation_subring_data_reduced_basis_valuation k F → F)) := zero_valuation_le_radical_submodule hR ha
    have h_succ_le_pow_two : a ∈ finite_support_valuations_span k F := radical_submodule_le_bounded hR ha'
    have bound_le_t : b ∈ finite_support_valuations_span k F := by
      have hb' : b = (v : valuation_subring_data_reduced_basis_valuation k F → F) - a := eq_sub_of_add_eq' hab
      rw [hb']
      exact sub_mem v.2 h_succ_le_pow_two
    exact Submodule.mem_sup.mpr ⟨⟨a, h_succ_le_pow_two⟩, ha', ⟨b, bound_le_t⟩, hb, Subtype.ext hab⟩
  have hQ : FiniteDimensional k (↥(finite_support_valuations_span k F) ⧸ (A ⊔ B)) :=
    Module.Finite.of_surjective (Submodule.mapQ _ (A ⊔ B) LinearMap.id fun v frame_derivative_formula => hle frame_derivative_formula)
      fun y => Submodule.Quotient.induction_on _ y fun x => ⟨Submodule.Quotient.mk x, rfl⟩
  have hcomm : mF ∘ₗ mul_X_pi = mul_X_pi ∘ₗ mF := LinearMap.ext fun v => Subtype.ext (funext fun P => by
    simp only [LinearMap.comp_apply]
    rw [scalar_mul_linear_map_apply_reduced_basis_valuation, scalar_mul_linear_map_apply_reduced_basis_valuation, scalar_mul_linear_map_apply_reduced_basis_valuation, scalar_mul_linear_map_apply_reduced_basis_valuation]
    ring)
  obtain ⟨-, h_homogeneous_in_set⟩ := hV k ↥(finite_support_valuations_span k F) A B π mF mul_X_pi h_img_in_a pi_eq_id_on_a hAB hQ
    (fun _ frame_derivative_formula => apply_operator_preserves_membership hM morphism_evaluation_at_points f frame_derivative_formula) (fun _ frame_derivative_formula => apply_operator_preserves_membership hM morphism_evaluation_at_points Φ.x frame_derivative_formula) hcomm
    (existence_of_complementary_finite_dim_submodule hI hF hM hA hC hR morphism_evaluation_at_points f hQ) (existence_of_complementary_finite_dim_submodule hI hF hM hA hC hR morphism_evaluation_at_points Φ.x hQ)
  have h_divisibility_2 : ∀ v P, ((π ∘ₗ mF ∘ₗ π ∘ₗ mul_X_pi - π ∘ₗ mul_X_pi ∘ₗ π ∘ₗ mF) v : valuation_subring_data_reduced_basis_valuation k F → F) P =
      commutator_like_linear_map P f Φ.x ((v : valuation_subring_data_reduced_basis_valuation k F → F) P) := fun _ _ => rfl
  have hfin := (nonvanishing_set_is_finite (k := k) morphism_evaluation_at_points f).union (nonvanishing_set_is_finite (k := k) morphism_evaluation_at_points Φ.x)
  have hnS : ∀ P ∉ hfin.toFinset, f ∈ P.R ∧ Φ.x ∈ P.R := fun P hP => by
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hP
    exact ⟨(hR k F P f).mpr hP.1, (hR k F P _).mpr hP.2⟩
  have hres : ∀ P, stable_trace (commutator_like_linear_map P f Φ.x) = Φ.residue_map_abbrev P f := fun P => by
    have h := (hL k F Φ P f Φ.x (projection_onto_ideal_complement P) (projection_image_in_ideal P) fun _ frame_derivative_formula => eval_eq_id_on_radical P frame_derivative_formula).2
    rw [Φ.hD, mul_one] at h
    exact h
  obtain ⟨-, hsum⟩ := linear_map_trace_decomposition hT _ (fun P => commutator_like_linear_map P f Φ.x) h_divisibility_2 hfin.toFinset
    (fun P hP => commutator_squared_is_zero P (hnS P hP).1 (hnS P hP).2)
    (fun P _ => (hL k F Φ P f Φ.x (projection_onto_ideal_complement P) (projection_image_in_ideal P) fun _ frame_derivative_formula => eval_eq_id_on_radical P frame_derivative_formula).1)
  refine ⟨hfin.toFinset, fun P hP => ?_, ?_⟩
  · rw [← hres P]
    exact nilpotent_map_annihilated hT _ (commutator_squared_is_zero P (hnS P hP).1 (hnS P hP).2)
  · calc ∑ P ∈ hfin.toFinset, Φ.residue_map_abbrev P f
        = ∑ P ∈ hfin.toFinset, stable_trace (commutator_like_linear_map P f Φ.x) :=
          (Finset.sum_congr rfl fun P _ => hres P).symm
      _ = stable_trace (π ∘ₗ mF ∘ₗ π ∘ₗ mul_X_pi - π ∘ₗ mul_X_pi ∘ₗ π ∘ₗ mF) := hsum.symm
      _ = 0 := h_homogeneous_in_set

end bounded_height_framework.reduced_basis_valuation
