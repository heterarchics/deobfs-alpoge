import Mathlib
import Proofs.transcendence_approximation
import Proofs.specialization_coordinate_relation
import Proofs.complex_transcendence_extension
import Proofs.transcendence_degree_bound_4
import Proofs.galois_coordinate_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open MvPolynomial abc_analytic_foundation ideal_geometry_conjectures bounded_height_finiteness

namespace transcendence_approximation_main.algebraic_degree_field_extensions

noncomputable section

theorem algebraic_degree_bound_from_coefficients {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
    (z : ℂ) (P : Polynomial ℂ) (hP : P ≠ 0) (hc : ∀ j, P.coeff j ∈ K0) (hz : P.eval z = 0) :
    IsAlgebraic E z ∧ (minpoly E z).natDegree ≤ Module.finrank E K0 * P.natDegree := by
  have hl : P ∈ Polynomial.lifts (algebraMap K0 ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun j => ⟨⟨_, hc j⟩, rfl⟩
  obtain ⟨P', rfl⟩ := (Polynomial.mem_lifts _).1 hl
  have p_ne_zero : P' ≠ 0 := fun h => hP (by rw [h, Polynomial.map_zero])
  have hz' : Polynomial.aeval z P' = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz
  have halg : IsAlgebraic K0 z := ⟨P', p_ne_zero, hz'⟩
  have hint : IsIntegral K0 z := halg.isIntegral
  have : FiniteDimensional K0 (IntermediateField.adjoin K0 {z}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have h := abc_analytic_foundation.C.polynomial_erase_product.norm_le_total_norm K0 (IntermediateField.adjoin K0 {z}) z
    (IntermediateField.mem_adjoin_simple_self K0 z)
  refine ⟨h.1, h.2.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [IntermediateField.adjoin.finrank hint,
    Polynomial.natDegree_map_eq_of_injective (algebraMap K0 ℂ).injective]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K0 z hz') p_ne_zero

theorem rep_ratfunc_extension {F E : IntermediateField ℚ ℂ} (hFE : F ≤ E) (K₀ : IntermediateField F ℂ)
    [FiniteDimensional F K₀] : ∃ K0 : IntermediateField E ℂ, FiniteDimensional E K0 ∧
      Module.finrank E K0 ≤ Module.finrank F K₀ ∧ ∀ y ∈ K₀, y ∈ K0 := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F K₀
  have hFa : IsIntegral F (α : ℂ) := (IsIntegral.of_finite F α).map K₀.val
  let ι : F →+* E := (IntermediateField.inclusion hFE).toRingHom
  have hcomp : (algebraMap E ℂ).comp ι = algebraMap F ℂ := RingHom.ext fun _ => rfl
  have pm_intertwining : ((minpoly F (α : ℂ)).map ι).Monic := (minpoly.monic hFa).map ι
  have homogeneous_form_eval_diophantine_approximation_main_2 : Polynomial.aeval (α : ℂ) ((minpoly F (α : ℂ)).map ι) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def]
    exact minpoly.aeval F _
  have alpha_is_integral : IsIntegral E (α : ℂ) := ⟨_, pm_intertwining, by rw [← Polynomial.aeval_def]; exact homogeneous_form_eval_diophantine_approximation_main_2⟩
  refine ⟨IntermediateField.adjoin E {(α : ℂ)}, IntermediateField.adjoin.finiteDimensional alpha_is_integral, ?_, ?_⟩
  · rw [IntermediateField.adjoin.finrank alpha_is_integral]
    calc (minpoly E (α : ℂ)).natDegree ≤ ((minpoly F (α : ℂ)).map ι).natDegree :=
          Polynomial.natDegree_le_of_dvd (minpoly.dvd E _ homogeneous_form_eval_diophantine_approximation_main_2) pm_intertwining.ne_zero
      _ = (minpoly F (α : ℂ)).natDegree := Polynomial.natDegree_map_eq_of_injective ι.injective _
      _ ≤ Module.finrank F K₀ := by
          rw [show minpoly F (α : ℂ) = minpoly F α from
            minpoly.algebraMap_eq (algebraMap K₀ ℂ).injective α]
          haveI : Module.Free F K₀ := Module.Free.of_divisionRing F K₀
          exact minpoly.natDegree_le α
  · intro y hy
    have h1 : (⟨y, hy⟩ : K₀) ∈ IntermediateField.adjoin F {α} := by rw [hα]; exact IntermediateField.mem_top
    have h2 : y ∈ (IntermediateField.adjoin F {α}).map K₀.val :=
      (IntermediateField.mem_map _).2 ⟨⟨y, hy⟩, h1, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
    have h4 : (IntermediateField.adjoin F {(α : ℂ)}).toSubfield ≤
        (IntermediateField.adjoin E {(α : ℂ)}).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 ?_
      rintro z (⟨w, rfl⟩ | hz)
      · exact (IntermediateField.adjoin E {(α : ℂ)}).algebraMap_mem ⟨w, hFE w.2⟩
      · exact IntermediateField.subset_adjoin E _ hz
    exact h4 h2

theorem lift_mul_vec_decomposition {σ : Type} (k : IntermediateField ℚ ℂ) {F : MvPolynomial σ ℂ} (h : ∀ m, F.coeff m ∈ k) :
    ∃ F' : MvPolynomial σ k, MvPolynomial.map (algebraMap k ℂ) F' = F :=
  (mem_range_map_iff_coeffs_subset (f := algebraMap k ℂ)).2 fun _ hz =>
    (mem_coeffs_iff.1 hz).elim fun m e => ⟨⟨_, h m⟩, e.2.symm⟩

theorem support_transfer_lemma (matrix_right_inverse L : IntermediateField ℚ ℂ) {n : ℕ} (x : Fin n → ℂ) {linear_recurrence_and_polynomial_bounds : Type} (g : linear_recurrence_and_polynomial_bounds → Fin n)
    (hind : AlgebraicIndependent matrix_right_inverse fun s => x (g s)) (l : Fin n) (hl : ∀ s, g s ≠ l)
    (G : MvPolynomial (Fin n) ℂ) (h_min_spec : G ≠ 0) (hk : ∀ m, G.coeff m ∈ matrix_right_inverse) (hL : ∀ m, G.coeff m ∈ L)
    (boolean_component_weight : ∀ j ∈ G.vars, j = l ∨ ∃ s, g s = j) (hxL : ∀ s, x (g s) ∈ L) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree ≤ G.totalDegree ∧ (∀ j, P.coeff j ∈ L) ∧
      P.eval (x l) = aeval x G := by
  classical
  obtain ⟨f, hfX, hfC, rational_in_zmultiples_implies_zero⟩ : ∃ f : Fin n → Polynomial ℂ, f l = Polynomial.X ∧
      (∀ s, f (g s) = Polynomial.C (x (g s))) ∧ ∀ j, j ≠ l → (¬ ∃ s, g s = j) → f j = 0 :=
    ⟨fun j => if j = l then Polynomial.X else if ∃ s, g s = j then Polynomial.C (x j) else 0,
      by simp, fun s => by simp [hl s], fun j h1 h2 => by simp [h1, h2]⟩
  have hf1 : ∀ j, (f j).natDegree ≤ 1 := fun j => by
    by_cases h1 : j = l
    · rw [h1, hfX]; exact Polynomial.natDegree_X_le
    by_cases h2 : ∃ s, g s = j
    · obtain ⟨s, rfl⟩ := h2; rw [hfC, Polynomial.natDegree_C]; exact zero_le_one
    · rw [rational_in_zmultiples_implies_zero j h1 h2, Polynomial.natDegree_zero]; exact zero_le_one
  have h_diff_det_2 : ∀ j, f j ∈ Polynomial.lifts (algebraMap L ℂ) := fun j => by
    by_cases h1 : j = l
    · rw [h1, hfX]; exact Polynomial.X_mem_lifts _
    by_cases h2 : ∃ s, g s = j
    · obtain ⟨s, rfl⟩ := h2; rw [hfC]; exact Polynomial.C_mem_lifts (algebraMap L ℂ) ⟨_, hxL s⟩
    · rw [rational_in_zmultiples_implies_zero j h1 h2]; exact zero_mem _
  have exp_nilpotent_intertiner : aeval f G = ∑ d ∈ G.support, Polynomial.C (G.coeff d) * ∏ i ∈ d.support, f i ^ d i := by
    rw [aeval_def, eval₂_eq, Polynomial.algebraMap_eq]
  refine ⟨aeval f G, ?_, ?_, ?_, ?_⟩
  ·
    have hginj : Function.Injective g := Function.Injective.of_comp (f := x) hind.injective
    let y' : Option linear_recurrence_and_polynomial_bounds → Fin n := fun o => o.elim l g
    have hy' : Function.Injective y' := by
      rintro (_ | a) (_ | b) h
      · rfl
      · exact absurd h.symm (hl b)
      · exact absurd h (hl a)
      · exact congrArg some (hginj h)
    have coord_i_le_k_sq : (G.vars : Set (Fin n)) ⊆ Set.range y' := fun j hj => by
      rcases boolean_component_weight j hj with rfl | ⟨s, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some s, rfl⟩
    obtain ⟨Q, hQ⟩ := exists_rename_eq_of_vars_subset_range G y' hy' coord_i_le_k_sq
    have h_top_le_preimage : ∀ m, Q.coeff m ∈ matrix_right_inverse := fun m => by
      rw [← coeff_rename_mapDomain y' hy' Q m, hQ]; exact hk _
    obtain ⟨Q', rfl⟩ := lift_mul_vec_decomposition matrix_right_inverse h_top_le_preimage
    let φ : MvPolynomial linear_recurrence_and_polynomial_bounds matrix_right_inverse →ₐ[matrix_right_inverse] ℂ := aeval fun s => x (g s)
    have hφ : Function.Injective φ := algebraicIndependent_iff_injective_aeval.1 hind
    have hhom : (aeval (f ∘ y') : MvPolynomial (Option linear_recurrence_and_polynomial_bounds) matrix_right_inverse →ₐ[matrix_right_inverse] Polynomial ℂ) =
        (Polynomial.mapAlgHom φ).comp (optionEquivLeft matrix_right_inverse linear_recurrence_and_polynomial_bounds).toAlgHom := by
      apply MvPolynomial.algHom_ext
      rintro (_ | s)
      · simp [y', hfX]
      · simp [y', hfC, φ]
    have key : aeval f G = Polynomial.map (φ : MvPolynomial linear_recurrence_and_polynomial_bounds matrix_right_inverse →+* ℂ) (optionEquivLeft matrix_right_inverse linear_recurrence_and_polynomial_bounds Q') := by
      rw [← hQ, aeval_rename, aeval_map_algebraMap, hhom]
      rfl
    intro h0
    rw [key] at h0
    have h1 : optionEquivLeft matrix_right_inverse linear_recurrence_and_polynomial_bounds Q' = 0 :=
      Polynomial.map_injective (φ : MvPolynomial linear_recurrence_and_polynomial_bounds matrix_right_inverse →+* ℂ) hφ (by rw [h0, Polynomial.map_zero])
    have h2 : Q' = 0 := (optionEquivLeft matrix_right_inverse linear_recurrence_and_polynomial_bounds).injective (by rw [h1, map_zero])
    exact h_min_spec (by rw [← hQ, h2, map_zero, map_zero])
  · rw [exp_nilpotent_intertiner]
    refine Polynomial.natDegree_sum_le_of_forall_le (s := G.support) _ fun d hd => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_prod_le (s := d.support) (f := fun i => f i ^ d i)).trans ?_)
    refine (Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans
      ((Nat.mul_le_mul_left (d i) (hf1 i)).trans (le_of_eq (mul_one _)))).trans ?_
    exact le_totalDegree hd
  · have hmem : aeval f G ∈ Polynomial.lifts (algebraMap L ℂ) := by
      rw [exp_nilpotent_intertiner]
      exact sum_mem fun d _ => mul_mem (Polynomial.C_mem_lifts (algebraMap L ℂ) ⟨_, hL d⟩)
        (prod_mem fun i _ => pow_mem (h_diff_det_2 i) _)
    intro j
    obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hmem j
    rw [← hc]; exact c.2
  · have h1 : ∀ Q : MvPolynomial (Fin n) ℂ,
        Polynomial.eval (x l) (aeval f Q) = aeval (fun j => (f j).eval (x l)) Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [hp]
    rw [h1, aeval_def, aeval_def]
    apply MvPolynomial.eval₂_congr
    intro i c hi hc
    have tendsto_v : i ∈ G.vars := (mem_vars i).2 ⟨c, (mem_support_iff).2 hc, hi⟩
    rcases boolean_component_weight i tendsto_v with rfl | ⟨s, rfl⟩
    · rw [hfX, Polynomial.eval_X]
    · rw [hfC, Polynomial.eval_C]

theorem main_result_instance_algebraic_degree_field_extensions (h_exp_bounds_2 : bounded_height_finiteness.iterated_exponential_bounds) : coordinate_bound_for_prime_ideal := by
  intro A B n e D K q hA hU hFG he hq h_last_hyp_4
  classical
  obtain ⟨r, t, K₀, ht, hfin, hrank, hK⟩ := hFG
  have mem_iff_zero_ht : ∀ y : ℂ, y ∈ K → y ∈ K₀ := fun y hy => by
    rw [← hK] at hy; exact (IntermediateField.mem_restrictScalars ℚ).1 hy
  have hG : ∀ S : Finset (Fin n), ∃ G : MvPolynomial (Fin n) ℂ, S.card = ideal_geometry_conjectures.ideal_transcendence_degree q + 1 →
      G ∈ q ∧ G ≠ 0 ∧ G.totalDegree ≤ e ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ (K : Set ℂ) := fun S => by
    by_cases hS : S.card = ideal_geometry_conjectures.ideal_transcendence_degree q + 1
    · obtain ⟨G, h1, h2, h3, h4, h5⟩ := h_last_hyp_4 S hS
      exact ⟨G, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose quasi_regular_sequence hGf using hG
  obtain ⟨log2_color_count, hgs⟩ : q.FG := IsNoetherian.noetherian q
  let algebraic_element : Finset ℂ := (log2_color_count.biUnion fun g => g.coeffs) ∪
    ((Finset.univ : Finset (Finset (Fin n))).biUnion fun S => (quasi_regular_sequence S).coeffs) ∪ Finset.univ.image t
  let pure_shimura_bounds_composite_structure : Set ℂ := (algebraicClosure ℚ ℂ : Set ℂ) ∪ (algebraic_element : Set ℂ)
  let matrix_right_inverse : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ pure_shimura_bounds_composite_structure
  have pure_shimura_hypothesis : pure_shimura_bounds_composite_structure.Countable :=
    ((Algebraic.countable ℚ ℂ).mono fun z hz => (mem_algebraicClosure_iff).1 hz).union algebraic_element.countable_toSet
  have from_membership : Countable matrix_right_inverse := by
    have e : (matrix_right_inverse : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ pure_shimura_bounds_composite_structure) : Set ℂ) := by
      show ((matrix_right_inverse.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ pure_shimura_bounds_composite_structure)
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ pure_shimura_bounds_composite_structure) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union pure_shimura_hypothesis)
    have h3 : ((matrix_right_inverse : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  have h_intro_var_68 : ∀ z ∈ pure_shimura_bounds_composite_structure, z ∈ matrix_right_inverse := fun z hz => IntermediateField.subset_adjoin ℚ pure_shimura_bounds_composite_structure hz
  have boolean_weight : ∀ z ∈ algebraic_element, z ∈ matrix_right_inverse := fun z hz => h_intro_var_68 z (Or.inr (Finset.mem_coe.2 hz))
  have hk : ∀ g ∈ log2_color_count, g ∈ Set.range (MvPolynomial.map (algebraMap matrix_right_inverse ℂ)) := by
    intro g hg
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    exact ⟨⟨c, boolean_weight c (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨g, hg, hc⟩)))⟩, rfl⟩
  have h_g_le_k : ∀ S m, (quasi_regular_sequence S).coeff m ∈ matrix_right_inverse := fun S m => by
    by_cases h0 : (quasi_regular_sequence S).coeff m = 0
    · rw [h0]; exact zero_mem _
    · exact boolean_weight _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨S, Finset.mem_univ _, coeff_mem_coeffs m h0⟩)))
  have main_approximation_existence_e7_padic_matrix_and_dense_action : ∀ i, t i ∈ matrix_right_inverse := fun i =>
    boolean_weight _ (Finset.mem_union_right _ (Finset.mem_image_of_mem t (Finset.mem_univ i)))
  have h_top_le_preimage : ∀ z, j_invariant_of_algebraic_tau z → z ∈ matrix_right_inverse := fun z hz => h_intro_var_68 z (Or.inl (ideal_geometry_conjectures.Z.combined_six_hypotheses_bundle.transcendental_implies_not_algebraic hz))
  obtain ⟨x, hx, ⟨linear_recurrence_and_polynomial_bounds, hSC, y, hcard, hind⟩, hrel⟩ := ideal_geometry_conjectures.Z.polynomial_specialization.maximal_ideal_quotient
    ideal_geometry_conjectures.Z.complex_endomorphism_extension.countable_field_transcendence_bound_result ideal_geometry_conjectures.Z.complex_endomorphism_extension.algebraic_independent_extension_to_complex_result matrix_right_inverse from_membership q hq log2_color_count hgs hk
  have h_y_injective : Function.Injective y := Function.Injective.of_comp (f := x) hind.injective
  haveI : Fintype linear_recurrence_and_polynomial_bounds := Fintype.ofFinite linear_recurrence_and_polynomial_bounds
  let C_times_plus_T_pow : linear_recurrence_and_polynomial_bounds ≃ Fin (Fintype.card linear_recurrence_and_polynomial_bounds) := Fintype.equivFin linear_recurrence_and_polynomial_bounds
  let u : Fin (Fintype.card linear_recurrence_and_polynomial_bounds) → ℂ := fun j => x (y (C_times_plus_T_pow.symm j))
  let t2 : Fin (Fintype.card linear_recurrence_and_polynomial_bounds + r) → ℂ := fun j => Sum.elim u t (finSumFinEquiv.symm j)
  have hu : AlgebraicIndependent matrix_right_inverse u := hind.comp C_times_plus_T_pow.symm C_times_plus_T_pow.symm.injective
  have height_of_pair_u_one : AlgebraicIndependent ℚ t2 :=
    (ht.sumElim_of_tower (S := matrix_right_inverse) (fun z ⟨i, hi⟩ => ⟨⟨t i, main_approximation_existence_e7_padic_matrix_and_dense_action i⟩, hi⟩) hu).comp _
      finSumFinEquiv.symm.injective
  let E : IntermediateField ℚ ℂ := abc_analytic_foundation.C.equivariance_data t2
  have h_t2_in_e : ∀ j, t2 j ∈ E := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hxE : ∀ s, x (y s) ∈ E := fun s => by
    have := h_t2_in_e (finSumFinEquiv (Sum.inl (C_times_plus_T_pow s)))
    simpa [t2, u] using this
  have all_t_in_e : ∀ i, t i ∈ E := fun i => by
    have := h_t2_in_e (finSumFinEquiv (Sum.inr i))
    simpa [t2] using this
  have hFE : abc_analytic_foundation.C.equivariance_data t ≤ E :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact all_t_in_e i)
  obtain ⟨K0, h_bounded_section_2, bounded_section, h_bounded_section⟩ := rep_ratfunc_extension hFE K₀
  have subset_k0 : ∀ z ∈ E, z ∈ K0 := fun z hz => K0.algebraMap_mem ⟨z, hz⟩
  have h_coeff_in_k0 : ∀ a ∈ K0, ∀ j, (Polynomial.X - Polynomial.C a).coeff j ∈ K0 := by
    intro a ha j
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    refine sub_mem ?_ ?_ <;> split_ifs <;> first | exact one_mem K0 | exact zero_mem K0 | exact ha
  have halg : ∀ l, IsAlgebraic E (x l) ∧ (minpoly E (x l)).natDegree ≤ D * e := by
    intro l
    by_cases hl : ∃ s, y s = l
    · obtain ⟨s, rfl⟩ := hl
      obtain ⟨h1, h2⟩ := algebraic_degree_bound_from_coefficients K0 (x (y s)) (Polynomial.X - Polynomial.C (x (y s)))
        (Polynomial.X_sub_C_ne_zero _) (h_coeff_in_k0 _ (subset_k0 _ (hxE s))) (by simp)
      refine ⟨h1, h2.trans ?_⟩
      rw [Polynomial.natDegree_X_sub_C, mul_one]
      exact bounded_section.trans (hrank.trans (Nat.le_mul_of_pos_right D he))
    · push_neg at hl
      have h_large_prime : l ∉ Finset.univ.image y := by simpa using hl
      have hS : (insert l (Finset.univ.image y)).card = ideal_geometry_conjectures.ideal_transcendence_degree q + 1 := by
        rw [Finset.card_insert_of_notMem h_large_prime, Finset.card_image_of_injective _ h_y_injective,
          Finset.card_univ, ← hcard, Nat.card_eq_fintype_card]
      obtain ⟨h_g_bound, h_min_spec, h_log_height_bound_11, h_group, hGK⟩ := hGf _ hS
      obtain ⟨P, hP0, h_divides_2, hPc, hPe⟩ := support_transfer_lemma matrix_right_inverse (K0.restrictScalars ℚ) x y hind l hl _ h_min_spec
        (h_g_le_k _) (fun m => (IntermediateField.mem_restrictScalars ℚ).2 (h_bounded_section _ (mem_iff_zero_ht _ (hGK m))))
        (fun j hj => by
          rcases Finset.mem_insert.1 (h_group hj) with h | h
          · exact Or.inl h
          · obtain ⟨s, -, hs⟩ := Finset.mem_image.1 h
            exact Or.inr ⟨s, hs⟩)
        (fun s => (IntermediateField.mem_restrictScalars ℚ).2 (subset_k0 _ (hxE s)))
      have hz : P.eval (x l) = 0 := hPe.trans (hx _ h_g_bound)
      obtain ⟨h1, h2⟩ := algebraic_degree_bound_from_coefficients K0 (x l) P hP0
        (fun j => (IntermediateField.mem_restrictScalars ℚ).1 (hPc j)) hz
      exact ⟨h1, h2.trans (Nat.mul_le_mul (bounded_section.trans hrank) (h_divides_2.trans h_log_height_bound_11))⟩
  have hL := h_exp_bounds_2 (A : ℝ) B (by exact_mod_cast hA) hU (Fintype.card linear_recurrence_and_polynomial_bounds + r) t2 height_of_pair_u_one (D * e)
  have key : (((2 * A * D * e) ^ entropy_bound_function B : ℕ) : ℝ) = (2 * (A : ℝ) * ((D * e : ℕ) : ℝ)) ^ entropy_bound_function B := by
    push_cast; ring
  refine ⟨fun i c hc cubic_diophantine_bound_for_helper_fn => ?_, fun i k N ⟨z, hz, h_z_eq_neg_sum⟩ h_cubic_bound_8 => ?_⟩
  · have hxi : x i = c := cubic_diophantine_bound_for_helper_fn x hx
    have h := (hL.2 (x i) (halg i).1 (halg i).2 (by rw [hxi]; exact hc)).1
    rw [hxi, ← key] at h
    exact h
  · have hM : j_related_by_hecke N (x i) (x k) := h_cubic_bound_8 x hx
    have hnc : ¬ j_invariant_of_algebraic_tau (x i) := by
      intro preservation
      have hmem := h_top_le_preimage _ preservation
      have h0 : aeval x (X i - C (⟨x i, hmem⟩ : matrix_right_inverse) : MvPolynomial (Fin n) matrix_right_inverse) = 0 := by simp
      have h1 := hz _ (hrel _ h0)
      have h2 : z i = x i := by simpa [sub_eq_zero] using h1
      exact h_z_eq_neg_sum (h2 ▸ preservation)
    have h := hL.1 (x i) (x k) N (halg i).1 (halg k).1 (halg i).2 (halg k).2 hnc hM
    rw [← key] at h
    exact_mod_cast h

end

end transcendence_approximation_main.algebraic_degree_field_extensions

namespace transcendence_approximation_main

theorem main_result_implication_transcendence_approximation_main : bounded_height_finiteness.iterated_exponential_bounds → coordinate_bound_for_prime_ideal := transcendence_approximation_main.algebraic_degree_field_extensions.main_result_instance_algebraic_degree_field_extensions

end transcendence_approximation_main
