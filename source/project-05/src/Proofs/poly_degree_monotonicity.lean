module
public import Proofs.valuation_height_bound_2
public import Proofs.degree_monotonicity_height

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace degree_monotonicity_and_splitting

private theorem relation_monotone_in_degree_degree_monotonicity_and_splitting {S : number_field_setup} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.setup_satisfies_conditions g θ) :
    S.setup_satisfies_conditions g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, mu_factor, poly_vanishing_at_theta⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, mu_factor.mono h, poly_vanishing_at_theta⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

private theorem eval_vanishes_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (he : e ≤ e')
    (ht : bounded_algebraic_dependence e t) : bounded_algebraic_dependence e' t := by
  obtain ⟨H, h0, hb, hH⟩ := ht
  exact ⟨H, h0, hb.mono he, hH⟩

private theorem approx_monotone_in_bound_v2 {τ K : Type} [CommRing K] {e e' : ℕ} {w : τ → K} {t : K} (he : e ≤ e')
    (ht : bounded_rational_expression e w t) : bounded_rational_expression e' w t := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := ht
  exact ⟨a, b, ha.mono he, hb.mono he, h0, hab⟩

private theorem eval_transfer_across_isomorphism {K L κ : Type} [CommRing K] [CommRing L] {t : κ → K} {c : K} {t' : κ → L}
    {c' : L} (h : structure_equivalence_under_substitution (fun i : Option κ => i.elim c t) fun i => i.elim c' t')
    (R : Polynomial (MvPolynomial κ ℤ)) (hR : R.eval₂ (aeval t).toRingHom c = 0) :
    R.eval₂ (aeval t').toRingHom c' = 0 := by
  let multi_poly_index_map : MvPolynomial κ ℤ →+* MvPolynomial (Option κ) ℤ := (rename some).toRingHom
  have key : ∀ {M : Type} [CommRing M] (s : κ → M) (d : M),
      aeval (fun i : Option κ => i.elim d s) (R.eval₂ multi_poly_index_map (X none)) =
        R.eval₂ (aeval s).toRingHom d := by
    intro M _ s d
    have e1 : (aeval (fun i : Option κ => i.elim d s)).toRingHom.comp multi_poly_index_map =
        (aeval s).toRingHom := RingHom.ext fun p => by
      show aeval _ (rename some p) = aeval s p
      rw [aeval_rename]
      rfl
    calc aeval (fun i : Option κ => i.elim d s) (R.eval₂ multi_poly_index_map (X none))
        = (aeval (fun i : Option κ => i.elim d s)).toRingHom (R.eval₂ multi_poly_index_map (X none)) := rfl
      _ = R.eval₂ ((aeval (fun i : Option κ => i.elim d s)).toRingHom.comp multi_poly_index_map)
            ((aeval (fun i : Option κ => i.elim d s)).toRingHom (X none)) := Polynomial.hom_eval₂ _ _ _ _
      _ = R.eval₂ (aeval s).toRingHom d := by
        rw [e1]
        simp
  have h' := h _ (by rw [key]; exact hR)
  rwa [key] at h'

private def complementary_finsupp {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) : κ ⊕ κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun j => m j) fun j => d - m j)

private theorem split_exponent_left_eq_original {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) : complementary_finsupp d m (Sum.inl j) = m j :=
  rfl

private theorem split_exponent_right_eq_complement {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) :
    complementary_finsupp d m (Sum.inr j) = d - m j :=
  rfl

private def double_variable_polynomial_map {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) : MvPolynomial (κ ⊕ κ) ℤ :=
  ∑ m ∈ f.support, monomial (complementary_finsupp d m) (f.coeff m)

private theorem support_multidegree_bounded_by_total_degree {κ : Type} [Fintype κ] {d : ℕ} {f : MvPolynomial κ ℤ} (hf : f.totalDegree ≤ d)
    {m : κ →₀ ℕ} (hm : m ∈ f.support) : ∑ j, m j ≤ d := by
  have h := (le_totalDegree hm).trans hf
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

private theorem aeval_double_variable_splitting_identity {κ F : Type} [Fintype κ] [CommRing F] {d : ℕ} {f : MvPolynomial κ ℤ}
    (hf : f.totalDegree ≤ d) (A B u : κ → F) (hAB : ∀ j, A j = B j * u j) :
    aeval (Sum.elim A B) (double_variable_polynomial_map d f) = (∏ j, B j ^ d) * aeval u f := by
  conv_rhs => rw [f.as_sum]
  rw [double_variable_polynomial_map, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h_m_le_j : ∀ j, m j ≤ d := fun j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (support_multidegree_bounded_by_total_degree hf hm)
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type]
  simp only [split_exponent_left_eq_original, split_exponent_right_eq_complement, Sum.elim_inl, Sum.elim_inr, hAB]
  have : (∏ j, (B j * u j) ^ m j) * ∏ j, B j ^ (d - m j) = (∏ j, B j ^ d) * ∏ j, u j ^ m j := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (h_m_le_j j)]
  rw [this]
  ring

private theorem ratio_preserves_specialization_degree_monotonicity_and_splitting {ι κ K L : Type} [Field K] [Field L] [Fintype κ] {W : ι → K} {x : ι → L}
    (hWx : structure_equivalence_under_substitution W x) (a b : κ → MvPolynomial ι ℤ) (w : κ → K) (hb : ∀ j, aeval x (b j) ≠ 0)
    (hw : ∀ j, aeval W (b j) * w j = aeval W (a j)) :
    structure_equivalence_under_substitution w fun j => aeval x (a j) / aeval x (b j) := by
  intro f hf
  have hcomp : ∀ {M : Type} [CommRing M] (v : ι → M), aeval v (aeval (Sum.elim a b) (double_variable_polynomial_map f.totalDegree f)) =
      aeval (Sum.elim (fun j => aeval v (a j)) fun j => aeval v (b j)) (double_variable_polynomial_map f.totalDegree f) := by
    intro M _ v
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    exact congrArg (fun g => aeval g (double_variable_polynomial_map f.totalDegree f)) (funext fun n => by cases n <;> rfl)
  have hW : aeval W (aeval (Sum.elim a b) (double_variable_polynomial_map f.totalDegree f)) = 0 := by
    rw [hcomp, aeval_double_variable_splitting_identity le_rfl _ _ w fun j => (hw j).symm, hf, mul_zero]
  have hx := hWx _ hW
  rw [hcomp, aeval_double_variable_splitting_identity le_rfl _ _ (fun j => aeval x (a j) / aeval x (b j)) fun j => by
    have := hb j
    field_simp] at hx
  exact (mul_eq_zero.1 hx).resolve_left (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hb j))

private theorem specialization_respects_equality {τ K L : Type} [CommRing K] [CommRing L] {w : τ → K} {w' : τ → L}
    (h : structure_equivalence_under_substitution w w') {i j : τ} (hij : w i = w j) : w' i = w' j := by
  have h' := h (X i - X j) (by simp [hij])
  simpa [sub_eq_zero] using h'

end degree_monotonicity_and_splitting

open degree_monotonicity_and_splitting schur_vanishing_and_height_bounds in
theorem log_height_bound_via_specialization {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : derivation_height_bounds G) (h_log_height_7 : existence_of_good_extension G) (h_kernel_bound_3 : valuation_ring_witness G)
    (mult_eval_graded_ideal : schwarz_lemma_auxiliary_bound G) (S : number_field_setup) (hΛ : ∀ b, S.ω.Λ b = ∅) {m : ℕ} {θ : S.k} (hS : S.setup_satisfies_conditions m θ)
    (K : Type) [Field K] [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K)
    (hgen : S.ω.good_point_condition_good_points_derivations o₁ ζ) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {C : IntermediateField S.E Ω} (Γ : S.transcendence_data_transcendence_setup (G m) θ P o ξ C) (F : Type) [Field F] [NumberField F]
    [Algebra S.k F] (x : Fin (S.r + 1) → F)
    (hspec : structure_equivalence_under_substitution (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ)
      fun i => i.elim (algebraMap S.k F θ) x)
    (h_subsolution : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, bounded_height_number_field_structure (G^[50] m) h →
      aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) h ≠ 0 →
        aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k F θ) x) h ≠ 0)
    (t : Ω) (ht : t = algebraMap S.k Ω θ ∨ (∃ i, t = algebraMap C Ω (Γ.u i)) ∨ ∃ i b, t = algebraMap S.E Ω (Γ.lam i b))
    (a b : MvPolynomial (Option (Fin (S.r + 1))) ℤ) (ha : bounded_height_number_field_structure (G^[5] m) a) (hb : bounded_height_number_field_structure (G^[5] m) b)
    (h_presheaf_map_2 : aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) b ≠ 0)
    (h_aeval_eq_11 : aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) b * t =
      aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) a) :
    logHeight₁ (aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k F θ) x) a /
        aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k F θ) x) b) ≤
      (G^[30] (m + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  obtain ⟨hlt, -, -, tower_growth_result, hsum, -⟩ := growth_hierarchy_axioms_holds G hG
  haveI : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  letI : Algebra F Ω := (IsAlgClosed.lift (M := Ω) (R := ℚ) (S := F)).toRingHom.toAlgebra
  have setup_satisfies_cond : S.setup_satisfies_conditions (G m) θ := relation_monotone_in_degree_degree_monotonicity_and_splitting (hlt m).le hS
  obtain ⟨K₀, _, _, _, _, Z, orthogonal_pair_l, h_q, T₀, morphism_evaluation_at_points, h_mem_z⟩ := h_log_height_7 S m θ hS K o₁ ζ hgen
  obtain ⟨N, n, h_compat_residue, y, h_factorial_bound_2, hy, hint⟩ := h_kernel_bound_3 S (G m) θ setup_satisfies_cond K₀ Z orthogonal_pair_l h_q T₀ morphism_evaluation_at_points h_mem_z Ω C P o ξ Γ
  have hN : 0 < N := by
    obtain ⟨j, -⟩ := hint ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o, Γ.rename_to_expanded_vars_extension_existence_and_growth_bounds.1, by rw [Γ.rename_to_expanded_vars_extension_existence_and_growth_bounds.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    exact j.pos
  obtain ⟨h_construction, h_weighted_sum, weighted_sum⟩ := derivation_weighted_sum_construction S C Γ hN n h_compat_residue y (fun j => (hy j).1) (fun j => (hy j).2.2.2.2)
  have h13 : G m ≤ G^[3] m := tower_growth_result 1 3 m m (by norm_num) le_rfl
  have h23 : G (G m) ≤ G^[3] m := tower_growth_result 2 3 m m (by norm_num) le_rfl
  have one_minus_s_sq : G m ≤ G^[4] m := tower_growth_result 1 4 m m (by norm_num) le_rfl
  have h_sq_le_pow4 : G (G m) ≤ G^[4] m := tower_growth_result 2 4 m m (by norm_num) le_rfl
  have h_pow_le_3 : G m ≤ G^[5] m := tower_growth_result 1 5 m m (by norm_num) le_rfl
  have h_iterate_product_bound : G (G^[4] m) ≤ G^[5] m := (Function.iterate_succ_apply' G 4 m).symm.le
  have h_witness_33 : 1 ≤ G^[2] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (tower_growth_result 1 2 m m (by norm_num) le_rfl)
  have iterate_le_bound : G^[5] m ≤ G^[50] m := tower_growth_result 5 50 m m (by norm_num) le_rfl
  have hr1 : S.r + 1 ≤ m := by
    obtain ⟨_, h_condition, -⟩ := hS
    exact h_condition.2.2.2.1
  have hg1 : S.ω.g ≤ m := by
    obtain ⟨_, h_condition, -⟩ := hS
    exact h_condition.2.2.2.2.2.1
  have h_card_sum_4 : Γ.a + N + Γ.p ≤ G^[3] m := by
    have h1 : Γ.a + Γ.p ≤ G^[2] m := (by have := Γ.card; omega : Γ.a + Γ.p ≤ G m).trans
      (tower_growth_result 1 2 m m (by norm_num) le_rfl)
    have h3 : Γ.a + Γ.p + N ≤ G^[3] m := (hsum 2 m (Γ.a + Γ.p) N h1 h_factorial_bound_2).1
    omega
  have hu : AlgebraicIndependent ℚ Γ.u :=
    AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom
      (Γ.basis.1.comp Sum.inl Sum.inl_injective)
  obtain ⟨hh, h_bounded_poly, h_log_height_eval, h_inductive_result_2⟩ := mult_eval_graded_ideal S (G^[3] m) θ (relation_monotone_in_degree_degree_monotonicity_and_splitting ((hlt m).le.trans h13) hS) C Γ.a N Γ.p Γ.u n h_compat_residue
    (fun i => y i.1 i.2) (fun i => Γ.lam i.1 i.2) _ hN h_card_sum_4 hu
    (fun i => ((hy i.1).2.2.2.1 i.2).1.mono h23) (fun i => eval_vanishes_monotone h13 (Γ.bounded_algebraic_dependence_2 i.1 i.2).1)
    (fun j => ⟨(hy j).1, ((hy j).2.1).trans h23, (hy j).2.2.1, fun D i => h_construction j D i⟩) h_weighted_sum
  let v : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t
  let EB : alg_indep_data_algebraic_independence_bounding := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := v, indep := Γ.basis.1 }
  have witness_2 : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G^[4] m := by
    have hT : Γ.T.card ≤ S.r + 1 := by simpa using Γ.T.card_le_univ
    have := Γ.card
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  set W : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ
  set j_invariant_formula_sigma_embedding_derivations : Option (Fin (S.r + 1)) → F := fun i => i.elim (algebraMap S.k F θ) x
  have h_gauge_approximation : EB.good_tuple_structure_truncated_gauge_approximation (G^[4] m) W := by
    refine ⟨witness_2, ?_, fun i => ?_⟩
    · rw [Fintype.card_option, Fintype.card_fin]
      have := hlt m
      omega
    · rcases i with _ | l
      · exact (S.algebraic_independence_transfer_transcendence_setup hS v).mono (((hlt m).le.trans one_minus_s_sq))
      · exact (Γ.size l).mono one_minus_s_sq
  let W' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C :=
    fun i => i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (Γ.lam i.1 i.2)) fun i => y i.1 i.2)
  let theta_power_homogeneous_poly : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a → Ω :=
    Sum.elim (fun i => algebraMap C Ω (W' i)) fun i => algebraMap C Ω (Γ.u i)
  have hquot : ∀ q, bounded_rational_expression (G^[5] m) W (theta_power_homogeneous_poly q) := by
    rintro ((_ | (⟨i, c⟩ | ⟨j, l⟩)) | i)
    · refine ⟨X none, 1, ((bounded_poly_closure_properties_holds (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) 0 0 0 0).2.2.1 none).mono
        (h_witness_33.trans (tower_growth_result 2 5 m m (by norm_num) le_rfl)), ?_, by simp, ?_⟩
      · simpa using (bounded_poly_closure_properties_holds (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) (G^[5] m) 0 0 0).2.2.2.1 1
          (by simp [Nat.one_le_two_pow])
      · simp only [map_one, one_mul, aeval_X]
        exact (IsScalarTower.algebraMap_apply S.k C Ω θ).symm
    · have e : theta_power_homogeneous_poly (Sum.inl (some (Sum.inl (i, c)))) = algebraMap S.E Ω (Γ.lam i c) :=
        (IsScalarTower.algebraMap_apply S.E C Ω _).symm
      rw [e]
      exact approx_monotone_in_bound_v2 h_pow_le_3 (Γ.bounded_algebraic_dependence_2 i c).2
    · exact approx_monotone_in_bound_v2 h_iterate_product_bound (hT.1.2.2.2.2.1 EB (G^[4] m) _ W _ h_gauge_approximation
        ((algebraic_independence_sum_extension _ ((hy j).2.2.2.1 l).1).mono h_sq_le_pow4) ((hy j).2.2.2.1 l).2)
    · exact approx_monotone_in_bound_v2 h_pow_le_3 (Γ.quot i)
  choose semiconj_map countable_alg_closed hqa hqb h_q_ne_zero_2 h_cover_witness using hquot
  let wt : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) → Ω :=
    fun q => q.elim t theta_power_homogeneous_poly
  let structural_bounds_of_valid_instance : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) →
    MvPolynomial (Option (Fin (S.r + 1))) ℤ := fun q => q.elim a semiconj_map
  let dens : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) →
    MvPolynomial (Option (Fin (S.r + 1))) ℤ := fun q => q.elim b countable_alg_closed
  have h_bounded_height_struct : ∀ q, bounded_height_number_field_structure (G^[5] m) (structural_bounds_of_valid_instance q) ∧ bounded_height_number_field_structure (G^[5] m) (dens q) := by
    rintro (_ | q)
    · exact ⟨ha, hb⟩
    · exact ⟨hqa q, hqb q⟩
  have b_in_opens : ∀ q, aeval W (dens q) ≠ 0 := by
    rintro (_ | q)
    · exact h_presheaf_map_2
    · exact h_q_ne_zero_2 q
  have hwt : ∀ q, aeval W (dens q) * wt q = aeval W (structural_bounds_of_valid_instance q) := by
    rintro (_ | q)
    · exact h_aeval_eq_11
    · exact h_cover_witness q
  have hbx : ∀ q, aeval j_invariant_formula_sigma_embedding_derivations (dens q) ≠ 0 := fun q => h_subsolution _ ((h_bounded_height_struct q).2.mono iterate_le_bound) (b_in_opens q)
  let project_shifted_filter : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) → F :=
    fun q => aeval j_invariant_formula_sigma_embedding_derivations (structural_bounds_of_valid_instance q) / aeval j_invariant_formula_sigma_embedding_derivations (dens q)
  have h_substitution_equiv_3 : structure_equivalence_under_substitution wt project_shifted_filter := ratio_preserves_specialization_degree_monotonicity_and_splitting hspec structural_bounds_of_valid_instance dens wt hbx hwt
  have hsub : ∀ {ι₀ : Type} (e : ι₀ → Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a)),
      structure_equivalence_under_substitution (wt ∘ e) (project_shifted_filter ∘ e) := by
    intro ι₀ e f hf
    have h := h_substitution_equiv_3 (rename e f) (by rw [aeval_rename]; exact hf)
    rwa [aeval_rename] at h
  have h_card_pair_sum : Fintype.card (Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a)) ≤
      G^[6] m := by
    have hp : Γ.p ≤ G m := by have := Γ.card; omega
    have inv_g_succ_le_one : S.ω.g ≤ G m := hg1.trans (hlt m).le
    have h1 : Γ.p * S.ω.g ≤ G^[2] m := (hsum 1 m Γ.p S.ω.g hp inv_g_succ_le_one).2.1
    have norm_inv_two_real_le_one : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (tower_growth_result 1 2 m m (by norm_num) le_rfl))
    have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) h_factorial_bound_2 norm_inv_two_real_le_one).2.1
    have h3 : Γ.p * S.ω.g + N * (S.r + 1) ≤ G^[4] m :=
      (hsum 3 m _ _ (h1.trans (tower_growth_result 2 3 m m (by norm_num) le_rfl)) h2).1
    have ha' : Γ.a + (S.r + 1) + 1 ≤ G^[4] m := by
      have hca := Γ.card
      have := (hsum 1 m (Γ.a + (S.r + 1)) 1 (show Γ.a + (S.r + 1) ≤ G m by omega) ((Nat.zero_lt_of_lt (hlt m)))).1
      exact this.trans (tower_growth_result 2 4 m m (by norm_num) le_rfl)
    have h5 : Γ.p * S.ω.g + N * (S.r + 1) + (Γ.a + (S.r + 1) + 1) ≤ G^[5] m := (hsum 4 m _ _ h3 ha').1
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have h_pow_le_pow : G^[5] m ≤ G^[6] m := tower_growth_result 5 6 m m (by norm_num) le_rfl
    linarith
  have hM : ∀ g'', g'' ≤ G^[6] m → G (G^[5] m + g'' + Fintype.card
      (Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a))) ≤ G^[50] m := by
    intro g'' h_pos_anti
    have reduction_coordinate_height_dichotomy := (hsum 6 m _ _ (tower_growth_result 5 6 m m (by norm_num) le_rfl) h_pos_anti).1
    have h7 := (hsum 7 m _ _ reduction_coordinate_height_dichotomy (h_card_pair_sum.trans (tower_growth_result 6 7 m m (by norm_num) le_rfl))).1
    calc _ ≤ G (G^[8] m) := hG.1 h7
      _ = G^[9] m := (Function.iterate_succ_apply' G 8 m).symm
      _ ≤ G^[50] m := tower_growth_result 9 50 m m (by norm_num) le_rfl
  have kernel_nonzero : ∀ (f : MvPolynomial (Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a)) ℤ)
      (g'' : ℕ), g'' ≤ G^[6] m → bounded_height_number_field_structure g'' f → aeval wt f ≠ 0 → aeval project_shifted_filter f ≠ 0 :=
    fun f g'' hg hf hfw => schwarz_zippel_nonvanishing_ratio hG (hM g'' hg) W j_invariant_formula_sigma_embedding_derivations h_subsolution structural_bounds_of_valid_instance dens h_bounded_height_struct wt b_in_opens hwt f hf hfw
  let x' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F := fun i => project_shifted_filter (some (Sum.inl i))
  have h_transcendence_ext : structure_equivalence_under_substitution W' x' := by
    intro f hf
    have h := h_substitution_equiv_3 (rename (some ∘ Sum.inl) f) (by
      rw [aeval_rename]
      change aeval (algebraMap C Ω ∘ W') f = 0
      rw [aeval_algebraMap_apply, hf, map_zero])
    rwa [aeval_rename] at h
  have h_iterate_product_bound_2 : G (G^[3] m) ≤ G^[5] m := by
    rw [← Function.iterate_succ_apply' G 3 m]
    exact tower_growth_result 4 5 m m (by norm_num) le_rfl
  have h_weighted_result : aeval x' hh ≠ 0 := by
    have h := kernel_nonzero (rename (some ∘ Sum.inl) hh) (G (G^[3] m)) (h_iterate_product_bound_2.trans (tower_growth_result 5 6 m m (by norm_num) le_rfl))
      (h_bounded_poly.rename _) (by
        rw [aeval_rename]
        change aeval (algebraMap C Ω ∘ W') hh ≠ 0
        rw [aeval_algebraMap_apply]
        exact fun h => h_log_height_eval ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
    rwa [aeval_rename] at h
  have h_dominant_coord : ∀ w ∉ (∅ : Finset (FinitePlace F)),
      ∃ j, dominant_coordinate_at_place S.ω.Λ w fun l => x' (some (.inr (j, l))) := by
    intro w _
    refine ⟨⟨0, hN⟩, ?_⟩
    have h1 : x' (some (.inr (⟨0, hN⟩, h_compat_residue ⟨0, hN⟩))) = 1 := by
      have h := h_transcendence_ext (X (some (.inr (⟨0, hN⟩, h_compat_residue ⟨0, hN⟩))) - 1) (by
        simp only [map_sub, aeval_X, map_one]
        exact sub_eq_zero.2 (hy ⟨0, hN⟩).2.2.1.2.1)
      simpa [sub_eq_zero] using h
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ
      (fun l => w (x' (some (.inr (⟨0, hN⟩, l))))) Finset.univ_nonempty
    refine ⟨l, hΛ l, fun h0 => ?_, fun l' => hl l' (Finset.mem_univ _)⟩
    have k_nonneg : x' (some (.inr (⟨0, hN⟩, l))) = 0 := h0
    have h2 := hl (h_compat_residue ⟨0, hN⟩) (Finset.mem_univ _)
    rw [h1, k_nonneg, map_one, map_zero] at h2
    norm_num at h2
  have hbound := h_inductive_result_2 F x' h_transcendence_ext h_weighted_result ∅ h_dominant_coord
  rw [Finset.sum_empty, mul_zero, zero_add] at hbound
  set d := finrank ℚ F
  have hD : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have h_d_le_iterate_2 : d ≤ G^[5] (m + d) := (by omega : d ≤ m + d).trans (tower_growth_result 0 5 (m + d) (m + d) (by norm_num) le_rfl)
  have h_log_height_bound_12 : G (G^[3] m + d) ≤ G^[5] (m + d) := by
    have h3 : G^[3] m ≤ G^[3] (m + d) := tower_growth_result 3 3 m (m + d) le_rfl (by omega)
    have h_poly_expr : d ≤ G^[3] (m + d) := (by omega : d ≤ m + d).trans (tower_growth_result 0 3 (m + d) (m + d) (by norm_num) le_rfl)
    have h4 := (hsum 3 (m + d) _ _ h3 h_poly_expr).1
    exact (hsum 4 (m + d) _ _ h4 h4).2.2.2.2.2
  have hB : ∀ i, logHeight₁ (x' i) ≤ (G (G^[3] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := fun i =>
    (Finset.single_le_sum (fun j _ => Height.zero_le_logHeight₁ (x' j)) (Finset.mem_univ i)).trans hbound
  have h_growth_bound_15 : (G (G^[3] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      (G^[30] (m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact_mod_cast h_log_height_bound_12.trans (tower_growth_result 5 30 (m + d) (m + d) (by norm_num) le_rfl)
  have heq : ∀ q q', wt q = wt q' → project_shifted_filter q = project_shifted_filter q' := fun q q' h => specialization_respects_equality h_substitution_equiv_3 h
  show logHeight₁ (project_shifted_filter none) ≤ _
  rcases ht with rfl | ⟨i, rfl⟩ | ⟨i, c, rfl⟩
  · rw [heq none (some (Sum.inl none)) (IsScalarTower.algebraMap_apply S.k C Ω θ)]
    exact (hB none).trans h_growth_bound_15
  swap
  · rw [heq none (some (Sum.inl (some (Sum.inl (i, c))))) (IsScalarTower.algebraMap_apply S.E C Ω (Γ.lam i c))]
    exact (hB _).trans h_growth_bound_15
  ·
    rw [heq none (some (Sum.inr i)) rfl]
    let mv_polynomial_split_var_equiv : Fin N × Fin (S.r + 1) → Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) :=
      fun q => some (Sum.inl (some (Sum.inr q)))
    have h_card_iterate_bound : Γ.a + Fintype.card (Fin N × Fin (S.r + 1)) + 1 ≤ G^[4] m := by
      have norm_inv_two_real_le_one : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (tower_growth_result 1 2 m m (by norm_num) le_rfl))
      have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) h_factorial_bound_2 norm_inv_two_real_le_one).2.1
      have hca := Γ.card
      have ha' : Γ.a + 1 ≤ G^[3] m :=
        ((hsum 1 m Γ.a 1 (show Γ.a ≤ G m by omega) (Nat.zero_lt_of_lt (hlt m))).1).trans
          (tower_growth_result 2 3 m m (by norm_num) le_rfl)
      have h4 : N * (S.r + 1) + (Γ.a + 1) ≤ G^[4] m := (hsum 3 m _ _ h2 ha').1
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      linarith
    obtain ⟨residue_subfield, h_vanishing_2, h_schur_vanishing, h_galois_scaling⟩ := schur_type_polynomial_vanishing hT.1 hG (E := S.E) Γ.u hu
      (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) h_card_iterate_bound
      (fun q => ((hy q.1).2.2.2.1 q.2).1.mono h_sq_le_pow4) (fun D hD => weighted_sum D fun j l => hD (j, l)) i
    have h_iterate_bound_9 : G (G (G^[4] m)) ≤ G^[6] m := by
      rw [← Function.iterate_succ_apply' G 4 m, ← Function.iterate_succ_apply' G 5 m]
    have height_bound_shifted_2 : diophantine_approximation_height_bounds.ht (project_shifted_filter (some (Sum.inr i))) ≤
        G (G (G (G^[4] m))) * (1 + ∑ q, diophantine_approximation_height_bounds.ht (project_shifted_filter (mv_polynomial_split_var_equiv q))) := by
      refine hT.2.2.2.2.2.2.1 _ F _ (fun q => project_shifted_filter (mv_polynomial_split_var_equiv q)) _ residue_subfield h_vanishing_2 ?_ ?_
      · obtain ⟨k, hk⟩ := h_schur_vanishing
        refine ⟨k, ?_⟩
        have h := kernel_nonzero (rename mv_polynomial_split_var_equiv (residue_subfield.coeff k)) _ h_iterate_bound_9 ((h_vanishing_2.2 k).rename _) (by
          rw [aeval_rename]
          change aeval (algebraMap C Ω ∘ fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) _ ≠ 0
          rw [aeval_algebraMap_apply]
          exact fun h => hk ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
        rwa [aeval_rename] at h
      · have sym_implies := eval₂_map (algebraMap C Ω) (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) residue_subfield (Γ.u i) h_galois_scaling
        have hs := hsub (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (some (Sum.inr i)) mv_polynomial_split_var_equiv)
        rw [show wt ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (some (Sum.inr i)) mv_polynomial_split_var_equiv) =
            fun o => o.elim (wt (some (Sum.inr i))) (wt ∘ mv_polynomial_split_var_equiv) from funext fun o => by cases o <;> rfl,
          show project_shifted_filter ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (some (Sum.inr i)) mv_polynomial_split_var_equiv) =
            fun o => o.elim (project_shifted_filter (some (Sum.inr i))) (project_shifted_filter ∘ mv_polynomial_split_var_equiv) from funext fun o => by cases o <;> rfl] at hs
        exact eval_transfer_across_isomorphism hs residue_subfield sym_implies
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have hdl : ∀ z : F, logHeight₁ z = (d : ℝ) * diophantine_approximation_height_bounds.ht z := fun z => by
      show _ = (d : ℝ) * (logHeight₁ z / d)
      field_simp
    have hY : (d : ℝ) * ∑ q, diophantine_approximation_height_bounds.ht (project_shifted_filter (mv_polynomial_split_var_equiv q)) ≤ (G (G^[3] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
      have bounded_rational_projection_from_linear_map : (d : ℝ) * ∑ q, diophantine_approximation_height_bounds.ht (project_shifted_filter (mv_polynomial_split_var_equiv q)) = ∑ q, logHeight₁ (x' (some (Sum.inr q))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => (hdl _).symm
      have height_sum_le : ∑ q, logHeight₁ (x' (some (Sum.inr q))) ≤ ∑ j, logHeight₁ (x' j) := by
        rw [Fintype.sum_option, Fintype.sum_sum_type]
        have h1 := Height.zero_le_logHeight₁ (x' none)
        have h2 : 0 ≤ ∑ c, logHeight₁ (x' (some (Sum.inl c))) :=
          Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
        linarith
      rw [bounded_rational_projection_from_linear_map]
      exact height_sum_le.trans hbound
    have h7 : G (G (G (G^[4] m))) ≤ G^[7] (m + d) := by
      rw [← Function.iterate_succ_apply' G 4 m, ← Function.iterate_succ_apply' G 5 m,
        ← Function.iterate_succ_apply' G 6 m]
      exact tower_growth_result 7 7 m (m + d) le_rfl (by omega)
    have h_iterate_bound_38 : d + G (G^[3] m + d) ≤ G^[7] (m + d) :=
      ((hsum 5 (m + d) _ _ h_d_le_iterate_2 h_log_height_bound_12).1).trans (tower_growth_result 6 7 (m + d) (m + d) (by norm_num) le_rfl)
    have H_product_rule : G (G (G (G^[4] m))) * (d + G (G^[3] m + d)) ≤ G^[30] (m + d) :=
      ((hsum 7 (m + d) _ _ h7 h_iterate_bound_38).2.1).trans (tower_growth_result 8 30 (m + d) (m + d) (by norm_num) le_rfl)
    have h_abs_norm_eq : ((G (G (G (G^[4] m))) : ℕ) : ℝ) * ((d : ℝ) + G (G^[3] m + d)) ≤ G^[30] (m + d) := by
      exact_mod_cast H_product_rule
    set L := 1 + Real.log |(discr F : ℝ)|
    set main_hypotheses_implication_lie_lattice_entry_bounds : ℝ := ((G (G (G (G^[4] m))) : ℕ) : ℝ)
    have cast_nonneg_bound : 0 ≤ main_hypotheses_implication_lie_lattice_entry_bounds := Nat.cast_nonneg _
    have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    calc logHeight₁ (project_shifted_filter (some (Sum.inr i))) = (d : ℝ) * diophantine_approximation_height_bounds.ht (project_shifted_filter (some (Sum.inr i))) := hdl _
      _ ≤ (d : ℝ) * (main_hypotheses_implication_lie_lattice_entry_bounds * (1 + ∑ q, diophantine_approximation_height_bounds.ht (project_shifted_filter (mv_polynomial_split_var_equiv q)))) := mul_le_mul_of_nonneg_left height_bound_shifted_2 moller_character_formula
      _ = main_hypotheses_implication_lie_lattice_entry_bounds * ((d : ℝ) + (d : ℝ) * ∑ q, diophantine_approximation_height_bounds.ht (project_shifted_filter (mv_polynomial_split_var_equiv q))) := by ring
      _ ≤ main_hypotheses_implication_lie_lattice_entry_bounds * ((d : ℝ) * L + (G (G^[3] m + d) : ℝ) * L) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ hY) cast_nonneg_bound
        nlinarith
      _ = (main_hypotheses_implication_lie_lattice_entry_bounds * ((d : ℝ) + G (G^[3] m + d))) * L := by ring
      _ ≤ (G^[30] (m + d) : ℝ) * L := mul_le_mul_of_nonneg_right h_abs_norm_eq (by linarith)

end valuation_height_bounds_4.derivation_height_main
