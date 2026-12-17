import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle

private theorem hahn_map_composition {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations R g)
    (ρ : R →+* R') (σ : R' →+* R'') : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  show step_function_structure_matrix_step_filtration_foundations.mk _ _ = step_function_structure_matrix_step_filtration_foundations.mk _ _
  congr 1

private theorem isUnit_map_ring_hom {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (ρ : R →+* R')
    (h : IsUnit (small g : R)) : IsUnit (small g : R') := by
  simpa using h.map ρ

private theorem support_in_powerset_filter {R : Type} [CommRing R] {g : ℕ} {D : step_function_structure_matrix_step_filtration_foundations R g} (hD : D.good_hypotheses) :
    D.cardinality_delta_norm_bounds ∈ (Finset.range (2 * g)).powerset.filter (fun S => S.card = g) := by
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun i hi => Finset.mem_range.2 (hD.range i hi).2, hD.card⟩

theorem cond_a_b_c_e_i_j_implies_main : cond_a_b_c_e_i_j := by
  classical
  intro h_admissible_representability sl_condition h_mem_5 h_transfer_14 poly_eval_hypothesis R K _ _ _ _ _ g C hg h_j_bound_5 hC
  have complex_sign_to_zmod2 : ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).good_hypotheses := fun R' _ ρ =>
    ((h_admissible_representability.ring_span_char R g C hC).2.2.2.2.2.1 R' ρ).1
  choose P m p_eq_maximal_ideal using fun S : Finset ℕ => h_mem_5 R g C S hg h_j_bound_5 hC
  have dual_number_fst_eq : ∀ S : Finset ℕ, ∀ b b' : Fin (2 * g) → DualNumber K, (∀ i, (b i).fst = (b' i).fst) →
      IsUnit (MvPolynomial.aeval b (m S)) →
      (∀ i, MvPolynomial.aeval b (P S i) = 0 ∧ MvPolynomial.aeval b' (P S i) = 0) → b = b' := by
    intro S b b' hfst hu hP
    have h_apply_22 : ∀ p : MvPolynomial (Fin (2 * g)) R,
        (MvPolynomial.aeval b p).fst = (MvPolynomial.aeval b' p).fst := by
      intro p
      have e := fun c : Fin (2 * g) → DualNumber K =>
        MvPolynomial.comp_aeval_apply c (TrivSqZeroExt.fstHom R K K) p
      simp only [TrivSqZeroExt.fstHom_apply] at e
      rw [e b, e b']
      simp only [hfst]
    have hu' : IsUnit (MvPolynomial.aeval b' (m S)) := by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, ← h_apply_22]
      exact TrivSqZeroExt.isUnit_iff_isUnit_fst.1 hu
    obtain ⟨C₁, h₁⟩ := (p_eq_maximal_ideal S (DualNumber K) (algebraMap R (DualNumber K)) b).2 ⟨hu, fun i => (hP i).1⟩
    obtain ⟨C₂, h₂⟩ := (p_eq_maximal_ideal S (DualNumber K) (algebraMap R (DualNumber K)) b').2 ⟨hu', fun i => (hP i).2⟩
    refine h_transfer_14 (DualNumber K) g (C.map (algebraMap R (DualNumber K))) C₁ C₂ S (Ideal.span {DualNumber.eps}) b b'
      hg (isUnit_map_ring_hom (algebraMap R (DualNumber K)) h_j_bound_5) (complex_sign_to_zmod2 _ (algebraMap R (DualNumber K))) ?_ ?_ h₁ h₂
    · rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps]
      simp
    · intro h
      rw [Ideal.mem_span_singleton']
      refine ⟨TrivSqZeroExt.inl (b h - b' h).snd, ?_⟩
      ext <;> simp [hfst h]
  choose Z T morphism_evaluation_at_points hT using fun S => poly_eval_hypothesis R K (Fin (2 * g)) (Fin (4 * g)) (P S) (m S) (dual_number_fst_eq S)
  set cells := (Finset.range (2 * g)).powerset.filter (fun S => S.card = g) with h_unit_submodule_prod
  refine ⟨cells.biUnion (fun S => T S ∪ (Z S).biUnion
    (fun z => Finset.univ.image z ∪ {(MvPolynomial.aeval z (m S))⁻¹})), fun R' hR' => ?_⟩
  have hTS : ∀ S ∈ cells, (T S : Set K) ⊆ R' := fun S hS x hx =>
    hR' (Finset.mem_biUnion.2 ⟨S, hS, Finset.mem_union_left _ hx⟩)
  have hmem : ∀ S ∈ cells, ∀ z ∈ Z S, (∀ i, z i ∈ R') ∧ (MvPolynomial.aeval z (m S))⁻¹ ∈ R' := by
    intro S hS z hz
    refine ⟨fun i => hR' (Finset.mem_biUnion.2 ⟨S, hS, Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨z, hz, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)⟩), hR'
      (Finset.mem_biUnion.2 ⟨S, hS, Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨z, hz, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩)⟩)⟩
  set extension_agrees_on_keys := C.map (algebraMap R R') with cone_element_from_finset
  have h_solution_exists : ∀ S ∈ cells, ∀ z : Fin (2 * g) → R', (fun i => (z i : K)) ∈ Z S → ∃ C', extension_agrees_on_keys.valid_transition S z C' := by
    intro S hS z hz
    obtain ⟨kernel_nonzero, hP0⟩ := (morphism_evaluation_at_points S _).1 hz
    have key : ∀ p : MvPolynomial (Fin (2 * g)) R,
        ((p.eval₂ (algebraMap R R') z : R') : K) = MvPolynomial.aeval (fun i => (z i : K)) p := fun p =>
      MvPolynomial.comp_aeval_apply z R'.val p
    refine (p_eq_maximal_ideal S R' (algebraMap R R') z).2 ⟨?_, fun i => Subtype.val_injective ?_⟩
    · refine IsUnit.of_mul_eq_one ⟨_, (hmem S hS _ hz).2⟩ (Subtype.val_injective ?_)
      rw [Subalgebra.coe_mul, key, Subalgebra.coe_one]
      exact mul_inv_cancel₀ kernel_nonzero
    · rw [key, hP0 i]
      simp
  let ι := Σ S : cells, {z : Fin (2 * g) → R' // (fun i => (z i : K)) ∈ Z S.1}
  have : ∀ S : cells, Finite {z : Fin (2 * g) → R' // (fun i => (z i : K)) ∈ Z S.1} := fun S =>
    Finite.of_injective (fun z => (⟨_, z.2⟩ : Z S.1)) (by
      intro z z' h
      apply Subtype.ext
      funext i
      exact Subtype.ext (congrFun (congrArg Subtype.val h) i))
  have : Finite ι := inferInstance
  choose D hD using fun a : ι => h_solution_exists a.1.1 a.1.2 a.2.1 a.2.2
  let e := Finite.equivFin ι
  refine ⟨Nat.card ι, fun k => D (e.symm k), fun k => ⟨(e.symm k).2.1, ?_⟩, ?_⟩
  · rw [(hD (e.symm k)).1.2.2.1]
    exact hD (e.symm k)
  · intro L _ ρ S b D' hD'
    rw [hahn_map_composition] at hD'
    have hS : S ∈ cells := by
      have h := support_in_powerset_filter hD'.1.2.1
      rwa [hD'.1.2.2.1] at h
    obtain ⟨hu, hP⟩ := (p_eq_maximal_ideal S L (ρ.comp (algebraMap R R')) b).1 ⟨D', hD'⟩
    obtain ⟨z, hz, rfl⟩ := hT S R' (hTS S hS) L ρ b hu.ne_zero hP
    let a : ι := ⟨⟨S, hS⟩, ⟨z, hz⟩⟩
    refine ⟨e a, ?_⟩
    simp only [Equiv.symm_apply_apply]
    have h1 := ((sl_condition R' g extension_agrees_on_keys hg (isUnit_map_ring_hom (algebraMap R R') h_j_bound_5) (complex_sign_to_zmod2 R' _)).1 S z (D a) (hD a).1).2.2 L ρ
    rw [cone_element_from_finset, hahn_map_composition] at h1
    exact ((sl_condition L g (C.map (ρ.comp (algebraMap R R'))) hg (isUnit_map_ring_hom (ρ.comp (algebraMap R R')) h_j_bound_5) (complex_sign_to_zmod2 L _)).1 S (ρ ∘ z) _
      h1).2.1 D' hD'.1

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
