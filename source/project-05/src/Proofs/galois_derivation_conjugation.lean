module
public import Proofs.ramification_galois_descent
public import Proofs.specialization_transcendence
public import Proofs.derivation_coefficient_map_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.prop_main_implication_group3
open MvPolynomial derivation_coefficient_map

variable (S : number_field_setup) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

private theorem galois_map_injective {P : S.G.pointed_stalk_hom K} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h_boundedness_2 : P.compatibility_condition_extension_data_boundedness ξ)
    (h_inr_eq_one : ξ o = 1) (hξ : IntermediateField.adjoin S.E (Set.range ξ) = ⊤) {f g : K →ₐ[S.E] K}
    (hfg : S.G.map S.homogeneous (f.restrictScalars S.k) P = S.G.map S.homogeneous (g.restrictScalars S.k) P) :
    f = g := by
  have h1 := S.G.base_change_map_ideal_hom_spec S.homogeneous (f.restrictScalars S.k) h_boundedness_2
  have h2 := S.G.base_change_map_ideal_hom_spec S.homogeneous (g.restrictScalars S.k) h_boundedness_2
  rw [hfg] at h1
  obtain ⟨u, -, h_tendsto_sum⟩ := h2.kernel_eq_image_pi_smul h1
  have hu1 : u = 1 := by simpa [h_inr_eq_one] using (congrFun h_tendsto_sum o).symm
  have hypothesis_name : (fun i => f (ξ i)) = fun i => g (ξ i) := by
    funext i
    simpa [hu1] using congrFun h_tendsto_sum i
  ext z
  have hmem : z ∈ IntermediateField.adjoin S.E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
  obtain ⟨a, b, rfl⟩ := (IntermediateField.mem_adjoin_range_iff S.E ξ z).1 hmem
  have hq : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, f (aeval ξ q) = g (aeval ξ q) := fun q => by
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval, comp_aeval, hypothesis_name]
  rw [map_div₀, map_div₀, hq a, hq b]

private theorem derivation_conjugation_existence (τ : K ≃ₐ[S.E] K) (D : Derivation S.E K K) :
    ∃ D' : Derivation S.E K K, ∀ t, D' (τ t) = τ (D t) := by
  refine ⟨Derivation.mk' (τ.toLinearMap.comp (D.toLinearMap.comp τ.symm.toLinearMap)) fun a b => ?_, fun t => ?_⟩
  · show τ (D (τ.symm (a * b))) = a • τ (D (τ.symm b)) + b • τ (D (τ.symm a))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]
  · show τ (D (τ.symm (τ t))) = τ (D t)
    rw [AlgEquiv.symm_apply_apply]

private theorem derivation_action_commutes_with_automorphism {P : S.G.pointed_stalk_hom K} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h : S.ω.base_point_condition o ξ)
    (h_boundedness_2 : P.compatibility_condition_extension_data_boundedness ξ) {b : S.G.pointed_stalk_hom S.E} (τ : K ≃ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b)
    (D D' : Derivation S.E K K) (hD : ∀ t, D' (τ t) = τ (D t)) (a : Fin S.ω.g) :
    S.ω.gen_element_of_index_schanuel_main_existence a o ξ D' = τ (S.ω.gen_element_of_index_schanuel_main_existence a o ξ D) := by
  have h1 := S.G.monic_preserved_under_field_map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) a (D.restrictScalars S.k)
    (D'.restrictScalars S.k) (fun t => hD t) P
  have h2 := congrFun (S.derivation_const_is_zero_transcendence_setup D' b) a
  change S.G.submodule_x S.homogeneous a (D'.restrictScalars S.k) (S.const K b) = 0 at h2
  have e1 := S.G.p_map_decomposition S.homogeneous a (D'.restrictScalars S.k) h_boundedness_2 h
  have e2 := S.G.p_map_decomposition S.homogeneous a (D.restrictScalars S.k) h_boundedness_2 h
  rw [hτ, map_add, h2, add_zero, e1, e2] at h1
  exact h1

theorem automorphism_fixes_intermediate_field {P : S.G.pointed_stalk_hom K}
    (hP : S.is_denominator P) {S₀ : AddSubgroup (S.G.pointed_stalk_hom S.E)} (h_regulator_bound : S₀ ≤ S.stabilizer_subgroup_transcendence_setup P) (log_height_division_bound : divisible_subgroup S₀)
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h : S.ω.base_point_condition o ξ) (h_boundedness_2 : P.compatibility_condition_extension_data_boundedness ξ) (C : IntermediateField S.E K)
    (hN : ∀ D : Derivation S.E K K,
      determinant_height_bound (fun (D : Derivation S.E K K) a => S.ω.gen_element_of_index_schanuel_main_existence a o ξ D) D ↔ ∀ f ∈ C, D f = 0)
    {s : S.G.pointed_stalk_hom S.E} (hs : s ∈ S₀) (τ : K →ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s) (f : K) (hf : f ∈ C) : τ f = f := by
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  have hξ : IntermediateField.adjoin S.E (Set.range ξ) = ⊤ := number_field_setup.is_denominator.adjoin_theta_is_top S hP h_boundedness_2 h.2.1
  obtain ⟨T, hT⟩ := number_field_setup.is_denominator.exists_aut_translating S hP
  obtain ⟨m, e', σ, h_submodule_dual_basis, h_sigma_3, h_result_9⟩ :=
    derivation_extension_and_kernel_structure.submodule_dual_basis_decomposition (LinearMap.range (derivation_to_coefficient_map (E := S.E) S.ω o ξ))
  have stabilizer_fixes : ∀ (b : S.stabilizer_subgroup_transcendence_setup P) s' a, T (.ofAdd b) (e' s' a) = e' s' a := by
    intro b s' a
    set transition_from_sum_type := T (.ofAdd b)
    have hV : ∀ v ∈ LinearMap.range (derivation_to_coefficient_map (E := S.E) S.ω o ξ),
        (fun a => transition_from_sum_type (v a)) ∈ LinearMap.range (derivation_to_coefficient_map (E := S.E) S.ω o ξ) := by
      rintro _ ⟨D, rfl⟩
      obtain ⟨D', hD'⟩ := derivation_conjugation_existence S transition_from_sum_type D
      exact ⟨D', funext fun a => derivation_action_commutes_with_automorphism S h h_boundedness_2 transition_from_sum_type (hT b) D D' hD' a⟩
    have h1 := h_result_9 _ (hV _ (h_submodule_dual_basis s'))
    have h3 : ∀ t, transition_from_sum_type (e' s' (σ t)) = if s' = t then 1 else 0 := fun t => by
      rw [h_sigma_3]
      split_ifs <;> simp
    have h4 : (∑ t, transition_from_sum_type (e' s' (σ t)) • e' t) = e' s' := by
      simp only [h3, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact (congrFun h1 a).trans (congrFun h4 a)
  have h_threshold : ∀ D : Derivation S.E K K, (∀ s' a, D (e' s' a) = 0) →
      determinant_height_bound (fun (D : Derivation S.E K K) a => S.ω.gen_element_of_index_schanuel_main_existence a o ξ D) D := by
    intro D hD u
    have hu := h_result_9 _ (LinearMap.mem_range_self (derivation_to_coefficient_map (E := S.E) S.ω o ξ) u)
    have h_dual_deriv_2 : (fun a => D (derivation_to_coefficient_map S.ω o ξ u a)) = ∑ t, D (derivation_to_coefficient_map S.ω o ξ u (σ t)) • e' t := by
      funext a
      conv_lhs => rw [hu]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Derivation.leibniz, hD, mul_zero,
        smul_zero, zero_add]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    obtain ⟨s₁, hs₁⟩ := (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (h_submodule_dual_basis t) :
      ∑ t, D (derivation_to_coefficient_map S.ω o ξ u (σ t)) • e' t ∈ LinearMap.range (derivation_to_coefficient_map (E := S.E) S.ω o ξ))
    exact ⟨s₁, h_dual_deriv_2.trans hs₁.symm⟩
  set τ' : Multiplicative S₀ →* (K ≃ₐ[S.E] K) :=
    T.comp (AddMonoidHom.toMultiplicative (AddSubgroup.inclusion h_regulator_bound)) with hτ'
  set L := IntermediateField.fixedField τ'.range
  have hL : ∀ (y : L) (b : Multiplicative S₀), τ' b y = y := fun y b => by
    have hy := y.2
    rw [IntermediateField.mem_fixedField_iff] at hy
    exact hy _ ⟨b, rfl⟩
  have aeval_rename_eq_3 : ∀ s' a, e' s' a ∈ L := fun s' a => by
    rw [IntermediateField.mem_fixedField_iff]
    rintro g ⟨b, rfl⟩
    exact stabilizer_fixes (AddSubgroup.inclusion h_regulator_bound (Multiplicative.toAdd b)) s' a
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap S.E L).injective
  have halg : IsAlgebraic L f := by
    refine derivation_extension_and_kernel_structure.algebraic_iff_all_derivations_vanish fun D => ?_
    have hst := h_threshold (D.restrictScalars S.E) fun s' a => D.map_algebraMap ⟨e' s' a, aeval_rename_eq_3 s' a⟩
    exact (hN _).1 hst f hf
  have bounded_integral_power_and_root : ∀ b : Multiplicative S₀, τ' b • f ∈ (minpoly L f).rootSet K := by
    intro b
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero halg.isIntegral, ?_⟩
    let tau_map : K →ₐ[L] K := { ((τ' b : K ≃ₐ[S.E] K) : K →+* K) with commutes' := fun y => hL y b }
    have h1 := Polynomial.aeval_algHom_apply tau_map f (minpoly L f)
    rw [minpoly.aeval, map_zero] at h1
    exact h1
  have hfin : (Set.range fun b : Multiplicative S₀ => τ' b • f).Finite :=
    (Polynomial.rootSet_finite (minpoly L f) K).subset (Set.range_subset_iff.2 bounded_integral_power_and_root)
  set b₀ : S.stabilizer_subgroup_transcendence_setup P := AddSubgroup.inclusion h_regulator_bound ⟨s, hs⟩
  have h_tendsto_4 : τ = (T (.ofAdd b₀) : K →ₐ[S.E] K) := galois_map_injective S h_boundedness_2 h.2.1 hξ (by rw [hτ, hT b₀]; rfl)
  have h0 := log_height_division_bound.torsion_action_fixes_point_transcendence_setup τ' hfin (.ofAdd ⟨s, hs⟩)
  rw [h_tendsto_4]
  exact h0

end valuation_height_bounds_4.derivation_height_main.prop_main_implication_group3
