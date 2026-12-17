import Proofs.valuation_submodule_constructions
import Proofs.valuation_automorphism_lift
import Proofs.transcendence_basis_embedding
import Proofs.dvr_valuation_pullback
set_option autoImplicit false

namespace transcendence_main_conjectures.valuation_pullback_differential_ideals.C
open Set Submodule IntermediateField derivation_approximation_framework transcendence_main_conjectures.C transcendence_bounded_freeness.dual_pair_separation.J

variable {k F L K σ : Type} [Field k] [Field F] [Field L] [Field K] [Algebra F L] [Algebra k K] {μ : ValuationSubring K → ℕ}
omit [Algebra F L] in
theorem pp (φ : K →+* L) (ψ : L →+* F) : pull (pull μ φ) ψ = pull μ (ψ.comp φ) := funext fun O => by
  by_cases h : ∀ a, ψ a ∈ O
  · exact (if_pos h).trans (if_pos fun a => h (φ a)).symm
  · exact if_neg h
section
variable (φ : K →+* L) (hc : ∀ c, ∃ c', φ (algebraMap k K c) = algebraMap F L c')
include hc
theorem residue_char_preserved_under_comap {O : ValuationSubring L} (height_data_distance : derivation_on_ideal_derivation_extension_algebraic F O) (n : ¬ ∀ a, φ a ∈ O) : derivation_on_ideal_derivation_extension_algebraic k (O.comap φ) :=
  have := height_data_distance.1
  ⟨(valuation_ring_derivation_automorphism.lower_step_map φ O).resolve_left n, fun c => (hc c).elim fun c' e => show φ _ ∈ O from e ▸ height_data_distance.2 c'⟩
theorem pull_preserves_finite_type (h : finite_trivializing_set_exists k μ) : finite_trivializing_set_exists F (pull μ φ) := h.elim fun T h => ⟨T.map ⟨φ, φ.injective⟩, fun O height_data_distance q => by
  by_cases t : ∀ a, φ a ∈ O
  · exact if_pos t
  · exact (if_neg t).trans (h _ (residue_char_preserved_under_comap φ hc height_data_distance t) fun a m => q _ (Finset.mem_map_of_mem _ m))⟩
end

variable [CharZero k] [CharZero F] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} {D' : σ → Derivation F L L} {m : ℕ}
  (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (derivation_valuation_dichotomy : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework)
include lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance in
theorem pull_maps_differential_ideal (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (C_implies_main_result : witt_vector_axioms) {z' : σ → L} (f : tangent_space_structure z D) (f' : tangent_space_structure z' D') (φ : K →+* L)
    (hc : ∀ c, ∃ c', φ (algebraMap k K c) = algebraMap F L c') (cm : ∀ a x, D' a (φ x) = φ (D a x)) {g : K} (h : g ∈ C_valuation_submodule_constructions_2 D μ m) :
    φ g ∈ C_valuation_submodule_constructions_2 D' (pull μ φ) m := subset_span fun O height_data_distance π un => by
  by_cases t : ∀ a, φ a ∈ O
  · exact triv f φ (valuation_ring_derivation_automorphism.valuation_ratio_of_bases φ cm) t un.2.1 g _
  · rw [show pull μ φ O = μ (O.comap φ) from if_neg t]
    exact up lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance height_function_diameter_properties_from_analyticity f f' φ (valuation_ring_derivation_automorphism.valuation_ratio_of_bases φ cm) height_data_distance un (residue_char_preserved_under_comap φ hc height_data_distance t) le_rfl (epsilon_closure _ _)
      ((((C_implies_main_result k K f.fg σ z D f).1 μ m).1 g).1 h _ (residue_char_preserved_under_comap φ hc height_data_distance t))

variable [Algebra k F] [Algebra k L] [IsScalarTower k F L] {j : K →ₐ[k] L} (norm_ratio_bound_special : valuation_ring_derivation_automorphism.derivation_compatibility_property) (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) (ge : algebraic_elements_in_bottom k K)
  (fr : independent_pair_structure F j) (f : tangent_space_structure z D) (f' : tangent_space_structure (j ∘ z) D')
include norm_ratio_bound_special to_function ge fr f f'
omit [CharZero F] in
theorem shift_flow_instance [IsAlgClosed F] {V : Submodule F L} (perm_invariant_family_pointwise : V.FG) (hV : ∀ α : L →+* L, (∀ a, α (j a) = j a) →
    (∀ c, ∃ c', α (algebraMap F L c) = algebraMap F L c') → (∀ b x, D' b (α x) = α (D' b x)) → ∀ w ∈ V, α w ∈ V) {g : L} (h : g ∈ V) :
    g ∈ span F (j '' {a | j a ∈ V}) := by
  have cF := char_zero_extension k F
  obtain ⟨-, -, ex⟩ := to_function.1 k F L K j f.fg ge fr
  have cm := (norm_ratio_bound_special k F L K j σ z f.tb).2 D D' f f'
  choose α a1 a2 using fun s : F ≃ₐ[k] F => ex F L j s fr
  have ind : ∀ p : L → Prop, (∀ a, p (j a)) → (∀ c, p (algebraMap F L c)) → (∀ x y, p x → p y → p (x + y) ∧ p (x * y) ∧ p x⁻¹) → ∀ x, p x := fun p a b c x =>
    adjoin_induction F (s := range j) (p := fun x _ => p x) (fun _ ⟨y, e⟩ => e ▸ a y) b (fun x y _ _ q r => (c x y q r).1) (fun x _ q => (c x x q q).2.2) (fun x y _ _ q r => (c x y q r).2.1)
      (fr.1.ge (IntermediateField.mem_top (x := x)))
  have st : ∀ s, ∀ w ∈ V, α s w ∈ V := fun s => hV (α s : L →+* L) (a1 s) (fun c => ⟨_, a2 s c⟩) fun b =>
    ind (fun x => D' b (α s x) = α s (D' b x)) (fun a => by rw [cm, a1, a1, cm]) (fun c => by simp [a2]) fun x y p q => by
      simp [p, q, Derivation.leibniz_inv]
  have zmod_to_int_lift : ∀ s x, α s (α s.symm x) = x := fun s => ind _ (fun a => by rw [a1, a1]) (fun c => by simp [a2]) fun x y p q => by simp [p, q]
  have sc_from_ack_two : ∀ s, ∀ x ∈ Algebra.adjoin F (range j), α s x ∈ Algebra.adjoin F (range j) := fun s x q => by
    induction q using Algebra.adjoin_induction with
    | mem _ q => exact q.elim fun a e => Algebra.subset_adjoin ⟨a, by rw [← e, a1]⟩
    | algebraMap c => rw [a2]; exact Subalgebra.algebraMap_mem _ _
    | add _ _ _ _ p q => rw [map_add]; exact add_mem p q
    | mul _ _ _ _ p q => rw [map_mul]; exact mul_mem p q
  have combine_tori : ∀ U : Submodule F L, (∀ s, ∀ u ∈ U, α s u ∈ U) → ∀ u ∈ U, u ∈ Algebra.adjoin F (range j) → u ∈ span F (j '' {a | j a ∈ U}) := fun U H u p q =>
    valuation_ring_derivation_automorphism.reduction_map_lift_addMonoidHom j U (fun c n => (valuation_ring_derivation_automorphism.equiv_of_same_kernel c n).elim fun s e => ⟨s, α s, e, fun c a => by
      show α s (c • j a) = s c • j a
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, a1, a2]
      rfl, H s⟩) p (by
      rw [← image_univ] at q ⊢
      exact valuation_ring_derivation_automorphism.adjoin_element_reduction_mod_p j ⊤ q)
  have den : ∀ S : Finset L, ∃ r ∈ Algebra.adjoin F (range j), r ≠ 0 ∧ ∀ x ∈ S, r * x ∈ Algebra.adjoin F (range j) := fun S => by
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
    | insert x S _ ih =>
      obtain ⟨r, p, n, q⟩ := ih
      obtain ⟨a, pa, b, pb, rfl⟩ := mem_adjoin_iff_div.1 (fr.1.ge (IntermediateField.mem_top (x := x)))
      by_cases z : b = 0
      · exact ⟨r, p, n, (Finset.forall_mem_insert _ _ _).2 ⟨by simp [z], q⟩⟩
      · exact ⟨r * b, mul_mem p pb, mul_ne_zero n z, (Finset.forall_mem_insert _ _ _).2 ⟨by rw [mul_assoc, mul_div_cancel₀ _ z]; exact mul_mem p pa,
          fun y w => mul_right_comm r y b ▸ mul_mem (q y w) pb⟩⟩
  obtain ⟨S, e⟩ := perm_invariant_family_pointwise
  obtain ⟨r, p, n, q⟩ := den S
  have := combine_tori ((Algebra.adjoin F (range j)).toSubmodule / V) (fun s u t => mem_div_iff_forall_mul_mem.2 fun w v => by
    rw [← zmod_to_int_lift s w, ← map_mul]
    exact sc_from_ack_two s _ (mem_div_iff_forall_mul_mem.1 t _ (st _ w v))) r (mem_div_iff_forall_mul_mem.2 fun w v =>
      (span_le (p := (Algebra.adjoin F (range j)).toSubmodule.comap (LinearMap.mulLeft F r))).2 q (e.ge v)) p
  obtain ⟨x, hx⟩ := not_forall.1 fun t => n ((span_eq_bot.2 t).le this)
  obtain ⟨⟨a, t, rfl⟩, z⟩ := Classical.not_imp.1 hx
  refine combine_tori _ st g h ?_
  rw [← inv_mul_cancel_left₀ z g, ← map_inv₀]
  exact mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (mem_div_iff_forall_mul_mem.1 t g h)

include lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance
theorem val_tendsto_inf (eta : derivation_approximation_framework.valuation_ring_derivation_extension_derivation_approximation_framework) (exists_polynomial_extending_derivations : derivation_approximation_framework.valuation_ring_special_element_existence) (m0 : 0 < m) {μ' : ValuationSubring L → ℕ}
    (hμ : ∀ O, (¬ ∀ a, j a ∈ O) → μ' O = μ (O.comap (j : K →+* L))) {a : K} (h : type_g D' μ' m (fun _ => 1) (j a)) :
    type_g D μ m (fun _ => 1) a := fun h_valuation_subring_5 height_data_distance π pu => by
  obtain ⟨-, li, -⟩ := to_function.1 k F L K j f.fg ge fr
  rcases derivation_valuation_dichotomy k K f.fg σ z D f h_valuation_subring_5 height_data_distance with t | ⟨u, i, monomial_weight, un⟩
  · exact all t m0 _
  have tb := (norm_ratio_bound_special k F L K j σ u monomial_weight.1).1 fr
  obtain ⟨O, one_le_I1, lie_algebra_map_abbrev, o⟩ := valuation_ring_derivation_automorphism.lift li height_data_distance.2 monomial_weight un tb
  obtain rfl : O.comap (j : K →+* L) = h_valuation_subring_5 := ValuationSubring.ext _ _ fun b => ⟨o b, one_le_I1 b⟩
  obtain ⟨h_eps, -, ⟨ϖ, mk_element_from_family⟩, -⟩ := valuation_extension_property_instance F L f'.fg σ O _ i lie_algebra_map_abbrev
  have h1 := swap (j : K →+* L) mk_element_from_family pu (h O h_eps ϖ mk_element_from_family)
  rw [hμ O (comap_uniformizer_surjectivity _ pu).2] at h1
  generalize a * π ^ (m - m ⌈/⌉ μ (O.comap (j : K →+* L))) = a at h1 ⊢
  obtain ⟨y, monomial_product_foundations, hy⟩ := h1
  obtain ⟨⟨D₂, f₂, -⟩, ch⟩ := lifted_char_poly_eval F L f'.fg σ _ tb
  obtain ⟨θ, χ, top, cylinder_indicator⟩ := (exists_polynomial_extending_derivations k K f.fg σ (O.comap (j : K →+* L)) u i monomial_weight).2 un
  have mm : ∀ x ∈ adjoin k (range u), j x ∈ adjoin F (range (j ∘ u)) := fun x q =>
    (adjoin_le_iff (T := ((adjoin F (range (j ∘ u))).restrictScalars k).comap j)).2 (range_subset_iff.2 fun i => subset_adjoin F _ ⟨i, rfl⟩) q
  obtain ⟨all, χ', et'⟩ := valuation_ring_derivation_automorphism.pderiv_none_nonzero_implies_coeff_zero one_le_I1 fr.1 _ _ mm top cylinder_indicator
  have l1 := valuation_ring_derivation_automorphism.derivation_value_valuation_bound eta lie_algebra_map_abbrev f₂ all et' monomial_product_foundations
  have e : wronskian_det_derivation_valuation_bounds_6 D' (j ∘ u) = j (wronskian_det_derivation_valuation_bounds_6 D u) := valuation_ring_derivation_automorphism.valuation_ratio_of_bases (j : K →+* L) ((norm_ratio_bound_special k F L K j σ z f.tb).2 D D' f f') u
  have n := pow_ne_zero m ((lifted_char_poly_eval k K f.fg σ u monomial_weight.1).2 z D f).1
  rw [(ch _ D' f').2 D₂ f₂ y, e, map_mul, one_mul] at hy
  refine ⟨u, (valuation_extension_property_instance k K f.fg σ (O.comap (j : K →+* L)) u i monomial_weight).2.1, ?_⟩
  rw [one_mul, ← map_pow]
  refine ((O.comap (j : K →+* L)).valuation_le_iff _ _).2 ⟨⟨a / wronskian_det_derivation_valuation_bounds_6 D u ^ m, o _ ((O.valuation_le_one_iff _).1 ?_)⟩, div_mul_cancel₀ _ n⟩
  rw [map_div₀, map_div₀, map_pow, map_pow]
  exact div_le_one_of_le₀ (hy.trans (pow_le_pow_left' (mul_le_of_le_one_right' l1) m)) zero_le

theorem rank_bound_induction (eta : derivation_approximation_framework.valuation_ring_derivation_extension_derivation_approximation_framework) (exists_polynomial_extending_derivations : derivation_approximation_framework.valuation_ring_special_element_existence) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (C_implies_main_result : witt_vector_axioms) (m0 : 0 < m) (hf : finite_trivializing_set_exists k μ) {g : L}
    (h : g ∈ C_valuation_submodule_constructions_2 D' (pull μ (j : K →+* L)) m) : g ∈ span F (j '' C_valuation_submodule_constructions_2 D μ m) := by
  have h_filtration_2 := char_zero_extension F (AlgebraicClosure F)
  obtain ⟨L', _, _, _, _, j', fr'⟩ := to_function.2 F L f'.fg (AlgebraicClosure F)
  let _ : Algebra k L' := ((algebraMap F L').comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F L' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k (AlgebraicClosure F) L' := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F (AlgebraicClosure F) L' (algebraMap k F c)
  have gen : ∀ T : Set L, adjoin F T = ⊤ → adjoin (AlgebraicClosure F) (j' '' T) = ⊤ := fun T e => top_le_iff.1 (fr'.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun x =>
    (e.ge.trans ((adjoin_le_iff (T := ((adjoin (AlgebraicClosure F) (j' '' T)).restrictScalars F).comap j')).2 fun y q => subset_adjoin _ _ ⟨y, q, rfl⟩)) trivial)))
  have h_independent_pair : independent_pair_structure (AlgebraicClosure F) ((j'.restrictScalars k).comp j) := ⟨(congrArg _ (range_comp j' j)).trans (gen _ fr.1), fr'.2.trans fr.2⟩
  obtain ⟨T, hT⟩ := f'.fg
  obtain ⟨D'', f'', -⟩ := (lifted_char_poly_eval _ L' ((congrArg IntermediateField.FG (gen _ hT)).mp (fg_adjoin_of_finite (T.finite_toSet.image j'))) σ _ ((norm_ratio_bound_special F _ L' L j' σ _ f'.tb).1 fr')).1
  have u := pull_maps_differential_ideal lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance height_function_diameter_properties_from_analyticity C_implies_main_result f' f'' (j' : L →+* L') (fun c => ⟨_, (j'.commutes c).trans
    (IsScalarTower.algebraMap_apply F (AlgebraicClosure F) L' c)⟩) ((norm_ratio_bound_special F _ L' L j' σ _ f'.tb).2 D' D'' f' f'') h
  rw [pp] at u
  have r := (C_implies_main_result _ L' f''.fg σ _ D'' f'').1 (pull μ ((j' : L →+* L').comp (j : K →+* L))) m
  refine valuation_ring_derivation_automorphism.lift_2 (to_function.1 F _ L' L j' f'.fg (to_function.1 k F L K j f.fg ge fr).1 fr').2.1 (span_mono ?_ (shift_flow_instance norm_ratio_bound_special to_function ge h_independent_pair f f''
    (r.2.1 (pull_preserves_finite_type _ (fun c => ⟨_, (((j'.restrictScalars k).comp j).commutes c).trans
      (IsScalarTower.algebraMap_apply k (AlgebraicClosure F) L' c)⟩) hf)) (fun α a b c w p => ?_) u))
  · rintro _ ⟨a, q, rfl⟩
    exact ⟨j a, subset_span ⟨a, subset_span (val_tendsto_inf lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance norm_ratio_bound_special to_function ge h_independent_pair f f'' eta exists_polynomial_extending_derivations m0 (fun O n => if_neg n) ((r.1 _).1 q)), rfl⟩, rfl⟩
  · have := pull_maps_differential_ideal lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance height_function_diameter_properties_from_analyticity C_implies_main_result f'' f'' α b c p
    rwa [pp, show α.comp ((j' : L →+* L').comp (j : K →+* L)) = (j' : L →+* L').comp (j : K →+* L) from RingHom.ext a] at this
end transcendence_main_conjectures.valuation_pullback_differential_ideals.C

open derivation_approximation_framework transcendence_main_conjectures.C in
theorem transcendence_main_conjectures.valuation_pullback_differential_ideals.C.witt_vector_axioms_from_structural_hypotheses (C_implies_main_result : transcendence_main_conjectures.C.witt_vector_axioms) (valuation_ring_derivation_main_theorem : derivation_approximation_framework.span_commutes_with_embedding) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (derivation_valuation_dichotomy : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (eta : derivation_approximation_framework.valuation_ring_derivation_extension_derivation_approximation_framework)
    (exists_polynomial_extending_derivations : derivation_approximation_framework.valuation_ring_special_element_existence) (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) : transcendence_main_conjectures.C.witt_vector_compatibility_under_map := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j ge fr σ _ _ z D D' f f'
  have norm_ratio_bound_special : valuation_ring_derivation_automorphism.derivation_compatibility_property := fun k F L _ _ _ _ _ _ _ _ K _ _ j σ _ _ z t =>
    ⟨fun r => dvr_transcendence_basis_embedding.basis_2 r.1 r.2 t, fun _ _ d d' => dvr_transcendence_basis_embedding.swap_sum_components j t d.dual d'.dual⟩
  have cF := char_zero_extension k F
  have hc : ∀ c, ∃ c', (j : K →+* L) (algebraMap k K c) = algebraMap F L c' := fun c =>
    ⟨_, (j.commutes c).trans (IsScalarTower.algebraMap_apply k F L c)⟩
  have cm := (norm_ratio_bound_special k F L K j σ z f.tb).2 D D' f f'
  have r := (C_implies_main_result k K f.fg σ z D f).1
  have r' := (C_implies_main_result F L f'.fg σ _ D' f').1
  refine ⟨fun μ m hf => le_antisymm (fun g h => ?_) (Submodule.span_le.2 ?_), fun ι _ b μ' w kronecker_delta_index p hb =>
    ⟨fun i => val_tendsto_inf lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance norm_ratio_bound_special to_function ge fr f f' eta exists_polynomial_extending_derivations kronecker_delta_index (fun _ _ => rfl) ((r' μ' w).2.2.1 p _ (hb i)),
      fun m g h => Submodule.subset_span fun O height_data_distance π un => ?_⟩⟩
  · rcases m.eq_zero_or_pos with rfl | m0
    · refine Submodule.span_mono (Set.image_mono fun a q => Submodule.subset_span fun O height_data_distance π _ => ?_)
        ((valuation_ring_derivation_main_theorem k F L K j ge fr σ z D D' 0 f f').le (pred_intersection_iff.2 fun O height_data_distance => (is_discrete_valuation_ring_of_valuation_powers height_data_distance.1).elim fun π u => ?_))
      · rw [Nat.zero_sub, pow_zero, mul_one]
        exact pred_intersection_iff.1 q O height_data_distance
      · simpa only [Nat.zero_sub, pow_zero, mul_one] using ((r' _ 0).1 g).1 h O height_data_distance π u.1
    · exact rank_bound_induction lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance norm_ratio_bound_special to_function ge fr f f' eta exists_polynomial_extending_derivations height_function_diameter_properties_from_analyticity C_implies_main_result m0 hf h
  · rintro _ ⟨g, h, rfl⟩
    exact pull_maps_differential_ideal lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance height_function_diameter_properties_from_analyticity C_implies_main_result f f' (j : K →+* L) hc cm h
  have valuation_ratio_of_bases := valuation_ring_derivation_automorphism.valuation_ratio_of_bases (j : K →+* L) cm
  by_cases t : ∀ a, (j : K →+* L) a ∈ O
  · exact triv f _ valuation_ratio_of_bases t un.2.1 g _
  have d := residue_char_preserved_under_comap _ hc height_data_distance t
  have q := ((r _ m).1 g).1 h _ d
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (n := reduction_maps_element_into_image D w b (O.comap (j : K →+* L))) (Nat.one_le_iff_ne_zero.1 (le_max_left _ _))
  rw [hs] at q
  rcases s.eq_zero_or_pos with rfl | s0
  · exact up lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance height_function_diameter_properties_from_analyticity f f' _ valuation_ratio_of_bases height_data_distance un d ((epsilon_closure _ _).trans_eq (ceilDiv_one m).symm) (epsilon_closure _ _) q
  have n := Nat.notMem_of_lt_sInf ((lt_max_iff.1 (s.lt_succ_self.trans_eq hs.symm)).resolve_left (not_lt.2 s0))
  obtain ⟨i, n⟩ := not_forall.1 (not_and.1 n s0)
  obtain ⟨ϖ, n⟩ := not_forall.1 n
  exact last_active_index lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance height_function_diameter_properties_from_analyticity f f' _ valuation_ratio_of_bases height_data_distance un d s0 (p O) kronecker_delta_index q (Classical.not_imp.1 n).1 (Classical.not_imp.1 n).2
    (((r' μ' w).1 _).1 (hb i) O height_data_distance π un)
