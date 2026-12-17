module
public import Proofs.effective_nullstellensatz
public import Proofs.galois_derivation_conjugation
public import Proofs.galois_eval_field_extension
public import Proofs.dual_basis_valuation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial

open derivation_coefficient_map main_implications_chain dual_basis_nonvanishing_extension prop_main_implication_group3 in
theorem main_implication_group3_theorem : prop_main_implication_group3 := by
  intro hCK h_subset_2 hSI h_nonneg_product_9 _ S K _ _ _ _ P hP S₀ h_regulator_bound gauss_valuation_on_polynomials F hF T A hA hx
  classical
  obtain ⟨o, ξ, h, h_boundedness_2, hξ⟩ := id hP
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  have h_tuple_eq_2 : ∀ (D : Derivation S.E K K) a, S.derivation_component D P a = S.ω.gen_element_of_index_schanuel_main_existence a o ξ D := fun D a =>
    S.G.p_map_decomposition S.homogeneous a (D.restrictScalars S.k) h_boundedness_2 h
  obtain ⟨⟨m, e, he⟩, C, hN, weight_bound_2⟩ := hCK S.k S.r S.ι S.ρ S.homogeneous S.ω S.spanning S.closed S.E K o ξ h hξ
  have hN' : ∀ D : Derivation S.E K K, determinant_height_bound (derivation_to_coefficient_map (E := S.E) S.ω o ξ) D ↔ ∀ f ∈ C, D f = 0 := hN
  have coroot_commutes_with_other_e : ∀ t, (∃ D, determinant_height_bound (derivation_to_coefficient_map (E := S.E) S.ω o ξ) D ∧ derivation_to_coefficient_map S.ω o ξ D = t) ↔
      t ∈ Submodule.span K (Set.range fun j a => algebraMap S.E K (e j a)) := he
  intro lam is_homogeneous_2 D
  have h_e_s_in_j : ∀ j, ∑ a, lam a * e j a = 0 := fun j => by
    obtain ⟨D₀, -, h_eventually_2⟩ := (coroot_commutes_with_other_e _).2 (Submodule.subset_span ⟨j, rfl⟩)
    exact is_homogeneous_2 (e j) ⟨D₀, funext fun a => (h_tuple_eq_2 D₀ a).trans (congrFun h_eventually_2 a)⟩
  have h_deformation : ∀ t ∈ Submodule.span K (Set.range fun j a => algebraMap S.E K (e j a)),
      ∑ a, lam a • t a = 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨j, rfl⟩ := ht
      have h1 := congrArg (algebraMap S.E K) (h_e_s_in_j j)
      simpa only [map_sum, map_mul, map_zero, Algebra.smul_def] using h1
    | zero => simp
    | add t t' _ _ ht ht' => simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, ht, ht', add_zero]
    | smul c t _ ht =>
      have h1 : ∑ a, lam a • (c • t) a = c * ∑ a, lam a • t a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
        ring
      rw [h1, ht, mul_zero]
  suffices hst : determinant_height_bound (derivation_to_coefficient_map (E := S.E) S.ω o ξ) D by
    have h1 := h_deformation _ ((coroot_commutes_with_other_e _).1 ⟨D, hst, rfl⟩)
    simpa only [derivation_coefficient_map_spec, h_tuple_eq_2] using h1
  by_contra h_main_8
  have cubic_diophantine_bound_for_helper_fn : ∃ D' : Derivation S.E C C, D' ≠ 0 := by
    by_contra cubic_diophantine_bound_for_helper_fn
    push_neg at cubic_diophantine_bound_for_helper_fn
    refine h_main_8 ((hN' D).2 fun f hf => ?_)
    obtain ⟨c, hc⟩ := aeval_zero_implies_algebraic (C := C)
      (derivation_extension_and_kernel_structure.algebraic_iff_all_derivations_vanish (K := C) (x := ⟨f, hf⟩) fun D' => by rw [cubic_diophantine_bound_for_helper_fn D']; rfl)
    have hfc : f = algebraMap S.E K c := by
      rw [IsScalarTower.algebraMap_apply S.E C K, hc]
      rfl
    rw [hfc, D.map_algebraMap]
  obtain ⟨D', hD'⟩ := cubic_diophantine_bound_for_helper_fn
  have hmax : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
    intro f hf
    refine ⟨⟨f, weight_bound_2 f fun D hD => ?_⟩, rfl⟩
    obtain ⟨v, frame_derivative_formula⟩ := derivation_extension_and_kernel_structure.exists_place_over_prime (C := C) D fun c => (hN' D).1 hD _ c.2
    rw [← frame_derivative_formula]
    exact hf v
  obtain ⟨p_is_nonunit, h_dual_basis, h_lam_bound_2⟩ := dual_basis_characterization e
  have norm_lam_lt : ∀ t : Fin S.ω.g → K, (∀ i, ∑ a, h_dual_basis i a • t a = 0) →
      ∃ D, determinant_height_bound (derivation_to_coefficient_map (E := S.E) S.ω o ξ) D ∧ derivation_to_coefficient_map S.ω o ξ D = t :=
    fun t ht => (coroot_commutes_with_other_e t).2 ((h_lam_bound_2 K t).1 ht)
  have h_radius_bound_4 : ∀ (v : Derivation C K K) i, ∑ a, h_dual_basis i a • S.ω.gen_element_of_index_schanuel_main_existence a o ξ v = 0 := by
    intro v i
    have h_weight_cond_2 : determinant_height_bound (derivation_to_coefficient_map (E := S.E) S.ω o ξ) (v.restrictScalars S.E) :=
      (hN' _).2 fun f hf => v.map_algebraMap ⟨f, hf⟩
    exact (h_lam_bound_2 K _).2 ((coroot_commutes_with_other_e _).1 ⟨_, h_weight_cond_2, rfl⟩) i
  have h_cancel_lam : ∀ t : Fin S.ω.g → S.E, (∀ i, ∑ a, h_dual_basis i a * t a = 0) → t ∈ Submodule.span S.E (Set.range e) := by
    intro t ht
    have h1 := (h_lam_bound_2 S.E t).1 fun i => by simpa [smul_eq_mul] using ht i
    simpa using h1
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ j, ∃ v : Derivation C K K, ∀ a, S.ω.gen_element_of_index_schanuel_main_existence a o ξ v = algebraMap S.E K (e j a) := by
    intro j
    obtain ⟨D, hD, h_sigma_eval_sub⟩ := (coroot_commutes_with_other_e _).2 (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨v, frame_derivative_formula⟩ := derivation_extension_and_kernel_structure.exists_place_over_prime (C := C) D fun c => (hN' D).1 hD _ c.2
    refine ⟨v, fun a => ?_⟩
    rw [show (⇑v : K → K) = ⇑D from funext frame_derivative_formula]
    exact (derivation_coefficient_map_spec S.ω o ξ D a).symm.trans (congrFun h_sigma_eval_sub a)
  obtain ⟨N, n, o', y, hy, hcov⟩ := h_subset_2 S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.closed S.E C K o ξ h hξ
    hmax m p_is_nonunit e h_dual_basis h_cancel_lam h_radius_bound_4 homogeneous_form_eval_diophantine_approximation_main_2
  obtain ⟨j₀, -⟩ := hcov ⊤ (fun _ => ValuationSubring.mem_top _)
    ⟨o, h.1, by rw [h.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
  set w : Derivation S.E C C → Fin p_is_nonunit → C :=
    fun D i => (n j₀ : C)⁻¹ * ∑ a, h_dual_basis i a • S.ω.gen_element_of_index_schanuel_main_existence a (o' j₀) (y j₀) D
  have hrel : ∀ (D : Derivation S.E K K) (D' : Derivation S.E C C),
      (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
      ∀ i, algebraMap C K (w D' i) = 1 • ∑ a, h_dual_basis i a • S.ω.gen_element_of_index_schanuel_main_existence a o ξ D := by
    intro D D' hD i
    have h1 := (hy j₀).2.2 D D' hD i
    have quadratic_form_real_part_nonnegativity : (n j₀ : K) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
    show algebraMap C K ((n j₀ : C)⁻¹ * ∑ a, h_dual_basis i a • S.ω.gen_element_of_index_schanuel_main_existence a (o' j₀) (y j₀) D') = _
    rw [map_mul, map_inv₀, map_natCast, h1, one_smul, nsmul_eq_mul, inv_mul_cancel_left₀ quadratic_form_real_part_nonnegativity]
  have h_derivation_prop_4 : ∀ j (D' : Derivation S.E C C) i,
      ∑ a, h_dual_basis i a • S.ω.gen_element_of_index_schanuel_main_existence a (o' j) (y j) D' = n j • w D' i := by
    intro j D' i
    apply (algebraMap C K).injective
    obtain ⟨D, hD⟩ := derivation_extension_and_kernel_structure.extend_derivation_C_to_K (K := K) D'
    rw [(hy j).2.2 D D' hD i, map_nsmul, hrel D D' hD i, one_smul]
  have hY : ∀ s ∈ S₀, ∃ τ : K →ₐ[S.E] K, S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s ∧
      ∀ j l, τ (algebraMap C K (y j l)) = algebraMap C K (y j l) := by
    intro s hs
    obtain ⟨τ, hτ⟩ := number_field_setup.is_denominator.exists_aut_translating S hP
    exact ⟨(τ (.ofAdd ⟨s, h_regulator_bound hs⟩) : K →ₐ[S.E] K), hτ _, fun j l =>
      automorphism_fixes_intermediate_field S hP h_regulator_bound gauss_valuation_on_polynomials h h_boundedness_2 C hN hs _ (hτ _) _ (y j l).2⟩
  obtain ⟨F', monic_poly_witness, h_map_eq⟩ :=
    intermediate_field_extension_existence_galois_derivation_injectivity S h_boundedness_2 h.2.1 hξ (fun j l => algebraMap C K (y j l)) hY F hF
  obtain ⟨T₂, hT₂⟩ := hSI S.r N S.ω.Λ S.E K (pair_multiset_count ξ fun j l => algebraMap C K (y j l)) fun O hO hint =>
    hcov O hO hint
  obtain ⟨q, hq, h_witness_140⟩ := h_nonneg_product_9 S.k S.r S.ι S.ρ S.homogeneous S.ω S.E C N p_is_nonunit n o' (fun i => y i.1 i.2) h_dual_basis w
    (fun j => ⟨(hy j).1, (hy j).2.1, h_derivation_prop_4 j⟩) ⟨D', hD'⟩
    (fun _ h0 => derivation_zero_under_separability (w' := w) hN' norm_lam_lt one_pos hrel S.spanning h hξ h0)
    (fun _ hs => derivation_zero_under_condition (w' := w) hN' norm_lam_lt one_pos hrel S.spanning S.closed h hξ hs) F' monic_poly_witness
    (T ∪ T₂)
  have h_aeval_eq_20 : ∀ q₁ : MvPolynomial (Fin N × Fin (S.r + 1)) S.E,
      aeval (pair_multiset_count ξ fun j l => algebraMap C K (y j l)) (rename (fun i => (some i.1, i.2)) q₁) =
        algebraMap C K (aeval (fun i => y i.1 i.2) q₁) := by
    intro q₁
    rw [aeval_rename, ← aeval_algebraMap_apply]
    rfl
  obtain ⟨q₀, hq₀, hx₀⟩ := h_map_eq (rename (fun i => (some i.1, i.2)) q) (by
    rw [h_aeval_eq_20]
    exact (map_ne_zero _).2 hq)
  obtain ⟨p, h_44, x, hpx, hxo, hxq⟩ : ∃ p ∈ A, ∃ x, p.compatibility_condition_extension_data_boundedness x ∧ x o = 1 ∧ eval x q₀ ≠ 0 := by
    by_contra hno
    push_neg at hno
    exact hq₀ (prop_scaling_extension.nullstellensatz_specialization S hA.2 h_boundedness_2 h.2.1 q₀ fun p hp x hx hxo => by
      exact hno p hp x hx hxo)
  have h_in_support_4 : ∀ q' : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q' = 0 → eval x q' = 0 := fun q' hq' => by
    have h1 := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.base_change_iff_aeval_vanishing h_boundedness_2 hpx h.2.1 hxo).1 (hA.1 h_44) q' hq'
    exact h1
  obtain ⟨x', h_x_prime, x_prime_expansion, h_mem_spec, h_x_prop, h_x_in_q⟩ := hx₀ p x hpx hxo h_in_support_4
    (fun σ hσ => by simpa only [one_smul] using (hx p h_44).1 σ hσ) hxq
  obtain ⟨O, product_in_graded_ideal, hnot⟩ := h_witness_140 (fun i => x' (some i.1, i.2)) (fun i => x_prime_expansion _ _)
    (fun q₁ hq₁ => by
      have h1 := h_mem_spec (rename (fun i => (some i.1, i.2)) q₁) (by rw [h_aeval_eq_20, hq₁, map_zero])
      rw [aeval_rename] at h1
      exact h1)
    (by
      rw [aeval_rename] at h_x_in_q
      exact h_x_in_q)
  have hint : def_valuation_dominance S.ω.Λ O x := (S.integral_iff O hpx).1 (by
    simpa only [one_smul] using (hx p h_44).2 O fun t ht => product_in_graded_ideal t (Finset.mem_union_left _ ht))
  have hint' : def_valuation_dominance S.ω.Λ O fun l => x' (none, l) := by
    have h1 : (fun l => x' (none, l)) = x := funext h_x_prime
    rw [h1]
    exact hint
  obtain ⟨j, hj⟩ := hT₂ x' h_mem_spec h_x_prop O (fun t ht => product_in_graded_ideal t (Finset.mem_union_right _ ht)) hint'
  exact hnot j hj

end valuation_height_bounds_3.derivation_height_main
