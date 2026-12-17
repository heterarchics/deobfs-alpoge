module
public import Proofs.derivation_height_nonvanishing
public import Proofs.alg_hom_injectivity
public import Proofs.kaehler_differential_transfer
import Proofs.algebraic_independence_approx
import Proofs.algebraic_dependence_transfer_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.transitive_chain_implication
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem ring_hom_commutes_aeval_option {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) (b : τ → A)
    (H : MvPolynomial (Option τ) ℤ) :
    φ (aeval (fun o : Option τ => o.elim a b) H) = aeval (fun o : Option τ => o.elim (φ a) fun t => φ (b t)) H := by
  refine (MvPolynomial.comp_aeval_apply (f := fun o : Option τ => o.elim a b) φ.toIntAlgHom H).trans
    (congrArg (fun z => aeval z H) (funext fun o => ?_))
  cases o <;> rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem adjoin_elements_algebraic_derivation_valuation_main {E Ω n : Type} [Field E] [CharZero E] [Field Ω] [Algebra E Ω] {ξ η : n → Ω}
    {T : Finset n} (hT : AlgebraicIndependent E fun t : T => ξ t) {g : ℕ}
    (hη : ∀ l, bounded_dependence_with_constant g (fun t : T => ξ t) (η l)) (y : IntermediateField.adjoin E (Set.range ξ ∪ Set.range η)) :
    IsAlgebraic (IntermediateField.adjoin E (Set.range ξ)) (y : Ω) := by
  set F := IntermediateField.adjoin E (Set.range ξ)
  have hle : (IntermediateField.adjoin E (Set.range fun t : T => ξ t)).toSubalgebra ≤ F.toSubalgebra :=
    IntermediateField.toSubalgebra_le_toSubalgebra.mpr
      (IntermediateField.adjoin.mono E _ _ (Set.range_subset_iff.mpr fun t => Set.mem_range_self _))
  have hgen : ∀ z ∈ Set.range ξ ∪ Set.range η, IsAlgebraic F z := by
    rintro _ (⟨l, rfl⟩ | ⟨l, rfl⟩)
    · exact isAlgebraic_algebraMap (⟨ξ l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩ : F)
    · exact IsAlgebraic.tower_top_of_subalgebra_le hle (step_unconditional_bound_a.approximant_is_algebraic hT (hη l))
  have hadj := (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic (F := F)
    (S := Set.range ξ ∪ Set.range η)).mpr hgen
  have hmem : (y : Ω) ∈ IntermediateField.adjoin F (Set.range ξ ∪ Set.range η) :=
    (IntermediateField.adjoin_le_iff (T := (IntermediateField.adjoin F (Set.range ξ ∪ Set.range η)).restrictScalars E)).mpr
      (fun z hz => by
        rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
        exact IntermediateField.subset_adjoin F _ hz) y.2
  exact IntermediateField.isAlgebraic_iff.mp (hadj.isAlgebraic ⟨y, hmem⟩)

private theorem existence_specialized_polynomial (S : number_field_setup) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (K : IntermediateField S.E Ω) {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    (ho : S.ω.base_point_condition o ξ) (h2_applied_2 : ∀ l, ξ l ∈ K) : ∃ P : S.G.pointed_stalk_hom K, P.compatibility_condition_extension_data_boundedness fun l => ⟨ξ l, h2_applied_2 l⟩ := by
  refine gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous (fun i => ?_) ⟨o, ho.1, fun h => ?_⟩
  · apply Subtype.val_injective
    have h := MvPolynomial.comp_aeval_apply (f := fun l => (⟨ξ l, h2_applied_2 l⟩ : K)) (K.val.restrictScalars S.k) (S.ρ i)
    exact h.trans ((ho.2.2 i).trans rfl)
  · have h' := congrArg Subtype.val h
    exact one_ne_zero ((ho.2.1.symm.trans h').trans rfl)

theorem ring_aut_extension_modular {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : derivation_height_bounds G) (h_le_smul_symm : transfer_of_algebraic_relation G) (S : number_field_setup) (g : ℕ)
    {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))}
    (Ψ : S.valuation_data_structure_transcendence_setup g P o ξ T) {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [IsAlgClosed Ω₁] [Algebra S.k Ω₁]
    [Algebra S.E Ω₁] [IsScalarTower S.k S.E Ω₁] {ι : Type} [Fintype ι] (W : ι → Ω₁) (T' : Finset ι)
    (full_theorem_hypotheses_bundle : ι → S.E) (m : ℕ) (hind : AlgebraicIndependent S.E fun t : T' => W t)
    (hsize : ∀ i, bounded_dependence_with_constant m (fun t : T' => W t) (W i)) (hspec : def_specialization S.E W full_theorem_hypotheses_bundle)
    (h_subsolution : ∀ h : MvPolynomial ι ℤ, bounded_height_number_field_structure (G^[50] m) h → aeval W h ≠ 0 → aeval full_theorem_hypotheses_bundle h ≠ 0)
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) (hr : S.r + 1 ≤ m) (fin_to_index : Fin (S.r + 1) → ι) (valuation_data : S.G.pointed_stalk_hom Ω₁)
    (h_compat_bounded_9 : valuation_data.compatibility_condition_extension_data_boundedness fun l => W (fin_to_index l)) (h_base_point_2 : S.ω.base_point_condition o fun l => W (fin_to_index l)) (x : S.G.pointed_stalk_hom S.E)
    (w : Fin (S.r + 1) → S.E) (hxw : x.compatibility_condition_extension_data_boundedness w) (h_witness_65 : ∀ l, full_theorem_hypotheses_bundle (fin_to_index l) = w l) {e : ℕ} (he : G m ≤ e)
    (hgen : not_algebraically_independent_wrt_bound e ξ T w) :
    ∃ (h_complexity_nn : Fin (S.r + 1) → Ω₁) (Q₀ : S.G.pointed_stalk_hom Ω₁), Q₀.compatibility_condition_extension_data_boundedness h_complexity_nn ∧ S.ω.base_point_condition o h_complexity_nn ∧ S.frobenius_twisted_vector (valuation_data - Q₀) = Ψ.H ∧
      (∀ D : Derivation S.E Ω₁ Ω₁, (∀ b, ∑ a, Ψ.lam b a • S.derivation_component D valuation_data a = 0) → ∀ l, D (h_complexity_nn l) = 0) ∧
      (∀ v : Fin S.ω.g → S.E, (∀ b, ∑ a, Ψ.lam b a * v a = 0) ↔
        ∃ D : Derivation S.E Ω₁ Ω₁, S.derivation_component D valuation_data = fun a => algebraMap S.E Ω₁ (v a)) ∧
      AlgebraicIndependent ℚ (fun t : T => W (fin_to_index t)) ∧ ∀ l, bounded_dependence_with_constant g (fun t : T => W (fin_to_index t)) (h_complexity_nn l) := by
  classical
  obtain ⟨h_proj_orth, h_boundedness_2, h_sized, h_sized_2⟩ := Ψ.sized
  have measurable_g : G m ≤ G^[50] m := by
    have h := hG.lift_iterate_monotone (i := 1) (j := 50) (b := m) (b' := m) (by norm_num) le_rfl
    rwa [Function.iterate_one] at h
  have h_transcendence_2 : not_algebraically_independent_wrt_bound (G m) W T' full_theorem_hypotheses_bundle := from_nonvanishing hspec hind fun h hb => h_subsolution h (hb.mono measurable_g)
  have h_is_open_w : W (fin_to_index o) = 1 := h_base_point_2.2.1
  have hwo : w o = 1 := by
    have h1 := hspec (X (fin_to_index o) - 1) (by simp [h_is_open_w])
    rw [← h_witness_65 o]
    simpa [sub_eq_zero] using h1
  have hx : x ∈ S.frobenius_twisted_vector P := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.base_change_iff_aeval_vanishing h_boundedness_2 hxw h_proj_orth.2.1 hwo).2 hgen.1
  have hPs : P.structure_equivalence_under_substitution S.E valuation_data :=
    h_le_smul_symm S m Ω Ω₁ P o ξ T hr (Ψ.sized.mono hgm) ι W T' full_theorem_hypotheses_bundle hcard hind h_transcendence_2 valuation_data x (fun l => X (fin_to_index l))
      (fun l => W (fin_to_index l)) (by simpa using h_compat_bounded_9) (by simpa [h_witness_65] using hxw) h_compat_bounded_9 (fun l => hsize (fin_to_index l)) hx
  have h_def_specialization : def_specialization S.E ξ fun l => W (fin_to_index l) :=
    (gluing_data_structure_derivation_height_main.pointed_stalk_hom.base_change_iff_aeval_vanishing h_boundedness_2 h_compat_bounded_9 h_proj_orth.2.1 h_is_open_w).1 hPs
  have linear_indep_lifts : AlgebraicIndependent ℚ fun t : T => W (fin_to_index t) := by
    by_contra not_indep_x
    have h_alg_indep_8 : AlgebraicIndependent ℚ fun t : T' => W t := (S.alg_indep_over_E_iff_Q _).1 hind
    have weighted_monomial_function : alg_indep_data_algebraic_independence_bounding.good_tuple_structure_truncated_gauge_approximation { K := Ω₁, τ := T', y := fun t : T' => W t, indep := h_alg_indep_8 } m
        (fun t : T => W (fin_to_index t)) := by
      refine ⟨?_, ?_, fun t => hsize _⟩
      · exact (Fintype.card_subtype_le _).trans hcard
      · exact (Fintype.card_subtype_le _).trans ((Fintype.card_fin _).le.trans hr)
    obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_coeff_degree_3⟩ := (hT.1.2.2.1 : size_bound_class.non_indep_bounded_is_small G) _ m T _ weighted_monomial_function not_indep_x
    refine hgen.2 ⟨H, h_alg_indep_apply, h_second_component_16.mono he, ?_⟩
    have h1 := hspec (MvPolynomial.map (algebraMap ℤ S.E) (rename (fun t : T => fin_to_index t) H))
      (by rw [aeval_map_algebraMap, aeval_rename]; exact h_coeff_degree_3)
    rw [aeval_map_algebraMap, aeval_rename] at h1
    simpa [Function.comp_def, h_witness_65] using h1
  have h_alg_indep_5 : AlgebraicIndependent S.E fun t : T => W (fin_to_index t) := (S.alg_indep_over_E_iff_Q _).2 linear_indep_lifts
  set K := IntermediateField.adjoin S.E (Set.range ξ ∪ Set.range Ψ.η)
  have h2_applied_2 : ∀ l, ξ l ∈ K := fun l => IntermediateField.subset_adjoin _ _ (Or.inl ⟨l, rfl⟩)
  have h_eta_3 : ∀ l, Ψ.η l ∈ K := fun l => IntermediateField.subset_adjoin _ _ (Or.inr ⟨l, rfl⟩)
  have hK : ∀ y : K, IsAlgebraic (IntermediateField.adjoin S.E (Set.range ξ)) (y : Ω) :=
    adjoin_elements_algebraic_derivation_valuation_main h_sized Ψ.map_4.2.2
  obtain ⟨f, hf⟩ := fiber_card_injection_exists ξ (fun l => W (fin_to_index l)) T
    (fun l => step_unconditional_bound_a.approximant_is_algebraic h_sized (h_sized_2 l)) h_def_specialization h_alg_indep_5 K h2_applied_2 hK
  obtain ⟨good_data, hPK⟩ := existence_specialized_polynomial S K h_proj_orth h2_applied_2
  obtain ⟨quadratic_form_axioms, h_rat_in_o⟩ := existence_specialized_polynomial S K Ψ.map_4.1 h_eta_3
  have h_poly_decomp : S.G.map S.homogeneous (K.val.restrictScalars S.k) good_data = P :=
    (S.G.base_change_map_ideal_hom_spec S.homogeneous _ hPK).ext h_boundedness_2
  have h_comap_eq_6 : S.G.map S.homogeneous (K.val.restrictScalars S.k) quadratic_form_axioms = Ψ.Q :=
    (S.G.base_change_map_ideal_hom_spec S.homogeneous _ h_rat_in_o).ext Ψ.map_4.2.1
  have compat_bounded_3 : valuation_data.compatibility_condition_extension_data_boundedness fun l => f ⟨ξ l, h2_applied_2 l⟩ := by simpa only [hf] using h_compat_bounded_9
  have h_map_eq_7 : S.G.map S.homogeneous (f.restrictScalars S.k) good_data = valuation_data :=
    (S.G.base_change_map_ideal_hom_spec S.homogeneous _ hPK).ext compat_bounded_3
  obtain ⟨Q₀, prod_monic⟩ : ∃ Q₀, S.G.map S.homogeneous (f.restrictScalars S.k) quadratic_form_axioms = Q₀ := ⟨_, rfl⟩
  have h_compat_bounded : Q₀.compatibility_condition_extension_data_boundedness fun l => f ⟨Ψ.η l, h_eta_3 l⟩ := prod_monic ▸ S.G.base_change_map_ideal_hom_spec S.homogeneous _ h_rat_in_o
  refine ⟨fun l => f ⟨Ψ.η l, h_eta_3 l⟩, Q₀, h_compat_bounded, ⟨Ψ.map_4.1.1, ?_, gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.system_aeval_vanishing S.homogeneous h_compat_bounded⟩,
    ?_, fun D hD l => ?_, fun v => ?_, linear_indep_lifts, fun l => ?_⟩
  · change f ⟨Ψ.η o, h_eta_3 o⟩ = 1
    rw [show (⟨Ψ.η o, h_eta_3 o⟩ : K) = 1 from Subtype.ext Ψ.map_4.1.2.1, map_one]
  · have h1 : P - Ψ.Q = S.G.map S.homogeneous (K.val.restrictScalars S.k) (good_data - quadratic_form_axioms) := by
      rw [map_sub, h_poly_decomp, h_comap_eq_6]
    have h2 : valuation_data - Q₀ = S.G.map S.homogeneous (f.restrictScalars S.k) (good_data - quadratic_form_axioms) := by
      rw [map_sub, h_map_eq_7, prod_monic]
    rw [h2, S.degree_invariant_under_map, ← Ψ.frobenius_twisted_eq, h1, S.degree_invariant_under_map]
  · exact derivation_vanishing_transfer S K f h_boundedness_2 h_proj_orth h2_applied_2 Ψ.lam ⟨Ψ.η l, h_eta_3 l⟩ (fun D' hD' => Ψ.h_col_matrix_zero D' hD' l) compat_bounded_3 D hD
  · have e1 := S.derivation_existence_equiv K.val good_data v
    rw [h_poly_decomp] at e1
    have e2 := S.derivation_existence_equiv f good_data v
    rw [h_map_eq_7] at e2
    exact (Ψ.frame v).trans (e1.trans e2.symm)
  · obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_coeff_degree_3⟩ := Ψ.map_4.2.2 l
    refine ⟨H, h_alg_indep_apply, h_second_component_16, ?_⟩
    have hK0 : aeval (fun o : Option T => o.elim (⟨Ψ.η l, h_eta_3 l⟩ : K) fun t => ⟨ξ t, h2_applied_2 t⟩) H = 0 :=
      Subtype.val_injective ((ring_hom_commutes_aeval_option K.val.toRingHom _ _ H).trans h_coeff_degree_3)
    have h := ring_hom_commutes_aeval_option f.toRingHom (⟨Ψ.η l, h_eta_3 l⟩ : K) (fun t : T => ⟨ξ t, h2_applied_2 t⟩) H
    rw [hK0, map_zero] at h
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hf] at h
    exact h.symm

end valuation_height_bounds_4.derivation_height_main.transitive_chain_implication
