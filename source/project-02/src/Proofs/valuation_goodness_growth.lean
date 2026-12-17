module
public import Proofs.poly_nonvanishing
public import Proofs.specialization_existence
public import Proofs.poly_degree_monotonicity
public import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open NumberField Height Module MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace valuation_goodness_bounds

theorem scaling_invariance_valuation_goodness_bounds {F n ι' : Type} [Field F] [NumberField F] (e : ℕ) (x : n → F) (t : ι' → F) {c : F}
    (hc : c ≠ 0) (V : Finset (FinitePlace F)) :
    normalized_sum_split_places e (c • x) (fun i => c ^ e * t i) V = normalized_sum_split_places e x t V := by
  have key : ∀ a : AbsoluteValue F ℝ, a c ≠ 0 → Real.log ((⨆ l, a ((c • x) l)) ^ e / ⨆ i, a (c ^ e * t i)) =
      Real.log ((⨆ l, a (x l)) ^ e / ⨆ i, a (t i)) := by
    intro a ha
    have h1 : (⨆ l, a ((c • x) l)) = a c * ⨆ l, a (x l) := by
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      simp [map_mul]
    have h2 : (⨆ i, a (c ^ e * t i)) = a c ^ e * ⨆ i, a (t i) := by
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      simp [map_mul, map_pow]
    rw [h1, h2, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ ha)]
  unfold normalized_sum_split_places
  congr 1
  · exact Finset.sum_congr rfl fun v _ => congrArg (fun s => (v.mult : ℝ) * s) (key v.1 (v.1.pos hc).ne')
  · exact Finset.sum_congr rfl fun w _ => key w.1 (w.1.pos hc).ne'

theorem omega_vanishing {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : gluing_data_structure_derivation_height_main ρ) (hΛ : ∀ b, ω.Λ b = ∅) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    ω.restricted_log_height_good_points_derivations z = 0 := by
  unfold gluing_data_structure_derivation_height_main.restricted_log_height_good_points_derivations
  refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
  rw [finsum_eq_if, if_neg]
  intro frame_derivative_formula
  obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun l => v.valuation F (z l)) Finset.univ_nonempty
  obtain ⟨j, hj⟩ := frame_derivative_formula o (hΛ o)
  exact absurd (ho j (Finset.mem_univ j)) (not_le.2 hj)

theorem ring_hom_commutes_with_aeval_adic_valuation_main_theorems {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (v : τ → A)
    (q : MvPolynomial τ ℤ) : φ (aeval v q) = aeval (fun i => φ (v i)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem valuation_commutes_with_aeval_algebraic_independence_derivations_2 {K F τ : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F) (t : τ → K) (ht : ∀ i, t i ∈ z.A)
    (q : MvPolynomial τ ℤ) : z.val (aeval t q) = aeval (fun i => z.val (t i)) q := by
  set t' : τ → z.A := fun i => ⟨t i, ht i⟩
  have e : ((aeval t' q : z.A) : K) = aeval t q := by
    rw [show ((aeval t' q : z.A) : K) = z.A.subtype (aeval t' q) from rfl, ring_hom_commutes_with_aeval_adic_valuation_main_theorems]
    rfl
  have hmem : aeval t q ∈ z.A := e ▸ (aeval t' q).2
  rw [bounded_height_framework.V.pointed_stalk_hom.val, dif_pos hmem]
  have h1 : (⟨aeval t q, hmem⟩ : z.A) = aeval t' q := Subtype.ext e.symm
  rw [h1, ring_hom_commutes_with_aeval_adic_valuation_main_theorems]
  exact congrArg (fun v => aeval v q) (funext fun i => by rw [bounded_height_framework.V.pointed_stalk_hom.val, dif_pos (ht i)])

theorem growth_function_iterate_bound_valuation_goodness_bounds {G G' G'' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') (hJ' : level_relation 1 G' G'') {g m d : ℕ} (hgm : g ≤ m)
    (hm : G^[50] m ≤ G' g) : g ≤ G^[4] m ∧ G (G^[4] m) ≤ G'' g ∧
      G (G^[4] m) * G^[4] m * G^[30] (m + d) + G (G^[4] m + d) ≤ G'' (g + d) := by
  have hG := left_kernel_of_one_minus_eps.1
  have hG' := hJ'.1
  obtain ⟨hlt, -, -, tower_growth_result, hsum, -⟩ := growth_hierarchy_axioms_holds G hG
  obtain ⟨hlt', -, -, h_growth_hierarchy, hsum', -, -, -, hierarchy_property, -⟩ := growth_hierarchy_axioms_holds G' hG'
  have hGG' : ∀ x, G x ≤ G' x := fun x => (hG.G_le_f_omega x).trans (left_kernel_of_one_minus_eps.2 x)
  have h_g_le_g_2 : ∀ x, G' x ≤ G'' x := fun x => (hG'.G_le_f_omega x).trans (hJ'.2 x)
  have is_match_at : ∀ n y, G^[n] y ≤ G'^[n] y := by
    intro n
    induction n with
    | zero => intro y; exact le_rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hGG' _).trans (hG'.1 (ih y))
  have h5 : G (G^[4] m) = G^[5] m := (Function.iterate_succ_apply' G 4 m).symm
  set M := m + d with hM
  have hmM : m ≤ M := Nat.le_add_right m d
  have level_dvd_m : d ≤ G^[30] M := (Nat.le_add_left d m).trans (tower_growth_result 0 30 M M (by norm_num) le_rfl)
  have u1 : G (G^[4] m) ≤ G^[30] M := h5 ▸ tower_growth_result 5 30 m M (by norm_num) hmM
  have primrec_snd_unpair : G^[4] m ≤ G^[30] M := tower_growth_result 4 30 m M (by norm_num) hmM
  have witt_vector_generator_root_height_bounds_3_2 : G^[30] M ≤ G^[31] M := tower_growth_result 30 31 M M (by norm_num) le_rfl
  have p1 := (hsum 30 M _ _ u1 primrec_snd_unpair).2.1
  have p2 := (hsum 31 M _ _ p1 witt_vector_generator_root_height_bounds_3_2).2.1
  have s1 := (hsum 30 M _ _ primrec_snd_unpair level_dvd_m).1
  have s2 := (hsum 31 M _ _ s1 s1).2.2.2.2.2
  have p2' : G (G^[4] m) * G^[4] m * G^[30] M ≤ G^[32] M := p2
  have tot : G (G^[4] m) * G^[4] m * G^[30] M + G (G^[4] m + d) ≤ G^[33] M := (hsum 32 M _ _ p2' s2).1
  have h_omega_cond : m ≤ G' g := (tower_growth_result 0 50 m m (by norm_num) le_rfl).trans hm
  have y_is_n_smul_x : M ≤ G'^[2] (g + d) :=
    (hsum' 1 (g + d) m d (h_omega_cond.trans (hG'.1 (Nat.le_add_right g d)))
      ((Nat.le_add_left d g).trans (hlt' _).le)).1
  have hy : ∀ y, G'^[35] y ≤ G'' y := fun y =>
    ((h_growth_hierarchy 35 99 y y (by norm_num) le_rfl).trans (by simpa using hierarchy_property 1 (by norm_num) y)).trans (hJ'.2 y)
  have measurable_g : G^[4] m ≤ G^[50] m := tower_growth_result 4 50 m m (by norm_num) le_rfl
  refine ⟨hgm.trans (tower_growth_result 0 4 m m (by norm_num) le_rfl), ?_, ?_⟩
  · rw [h5]
    exact ((tower_growth_result 5 50 m m (by norm_num) le_rfl).trans hm).trans (h_g_le_g_2 g)
  · refine tot.trans ((is_match_at 33 M).trans (((h_growth_hierarchy 33 33 M _ le_rfl y_is_n_smul_x).trans ?_).trans (hy (g + d))))
    rw [← Function.iterate_add_apply]

theorem relation_monotone_in_degree_degree_monotonicity_and_splitting {S : number_field_setup} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.setup_satisfies_conditions g θ) : S.setup_satisfies_conditions g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, mu_factor, poly_vanishing_at_theta⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, mu_factor.mono h, poly_vanishing_at_theta⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

theorem degree_of_variable {g : ℕ} {σ : Type} (i : σ) (hg : 1 ≤ g) : bounded_height_number_field_structure g (X i : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X]; exact hg, by rw [support_X]; simp [Nat.one_le_two_pow]⟩

theorem constant_one_genericity {g : ℕ} {σ : Type} : bounded_height_number_field_structure g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp [Nat.one_le_two_pow]⟩

theorem aeval_option_map {k L : Type} [Field k] [CommRing L] [Algebra k L] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (y : Fin (r + 1) → L) :
    aeval y (derivations_and_power_series_independence.eval_poly_ring_hom θ q) = aeval (fun o => o.elim (algebraMap k L θ) y) q := by
  rw [derivations_and_power_series_independence.eval_poly_ring_hom]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem map_option_polynomial {k k' : Type} [Field k] [Field k'] (f : k →+* k') {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    map f (derivations_and_power_series_independence.eval_poly_ring_hom θ q) = derivations_and_power_series_independence.eval_poly_ring_hom (f θ) q := by
  rw [derivations_and_power_series_independence.eval_poly_ring_hom, derivations_and_power_series_independence.eval_poly_ring_hom]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem liouville_inequality_valuation_goodness_bounds {G G' G'' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') (hJ' : level_relation 1 G' G'') (hT : hypotheses G)
    (abs_fp_eq_fp : derivation_expansion_property_derivation_height_main) (bound_result_2 : algebraic_independence_and_fast_growing_iterates G G') (h_log_height_8 : existence_of_good_extension G) (h_cast_nonneg_2 : intermediate_field_existence_derivation_height_main G)
    (h_kernel_bound_3 : valuation_ring_witness G) (mult_eval_graded_ideal : schwarz_lemma_auxiliary_bound G) (hDE : valuation_extension_existence_derivation_height_main G) (h_meromorphic_entries : homogeneous_sum_bound G) (S : number_field_setup)
    (hΛ : ∀ b, S.ω.Λ b = ∅) {g : ℕ} {θ : S.k} (hS : S.setup_satisfies_conditions g θ) (K : Type) [Field K] [Algebra S.k K]
    (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K) (hgen : S.ω.good_point_condition_good_points_derivations o₁ ζ) {ι' : Type} [Fintype ι']
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} {e : ℕ} (hσ : ∀ i, (σ i).IsHomogeneous e)
    (hcard : Fintype.card ι' ≤ g) (bounded_dependence_14 : ∀ i, field_extension_data g θ (σ i)) (F : Type) [Field F] [NumberField F]
    [Algebra S.k F] [Algebra F S.E] [IsScalarTower S.k F S.E] {o : Fin (S.r + 1)} (x : Fin (S.r + 1) → F)
    (hx : S.ω.base_point_condition o x) (h_x_decomposition : ∃ i, aeval x (σ i) ≠ 0) (V : Finset (FinitePlace F)) :
    normalized_sum_split_places e x (fun i => aeval x (σ i)) V ≤ (1 / (g + 1) : ℝ) * logHeight x +
      G'' g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
        shifted_bound_function_algebraic_independence_bounding G'' g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  obtain ⟨hlt, -, -, tower_growth_result, hsum, -⟩ := growth_hierarchy_axioms_holds G hG
  set x_i_in_e : Fin (S.r + 1) → S.E := fun l => algebraMap F S.E (x l) with h_set_def_5
  have aeval_compat : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k, aeval x_i_in_e p = algebraMap F S.E (aeval x p) := fun p => by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  have h_base_point_cond : S.ω.base_point_condition o x_i_in_e := ⟨hx.1, by simp [x_i_in_e, hx.2.1], fun i => by rw [aeval_compat, hx.2.2 i, map_zero]⟩
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, h_omega_cond, hξ, -, hbasis, h_spec_prop, hspec, h_subsolution⟩ :=
    schur_vanishing_and_height_bounds.transcendence_basis_extension_schur_vanishing_and_height_bounds hG bound_result_2 S hS
      (σ := (Empty.elim : Empty → MvPolynomial (Fin (S.r + 1)) S.k)) (fun i => Empty.elim i) h_base_point_cond
      (fun i => Empty.elim i) le_rfl
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  obtain ⟨matrix_transform_vanishing, h_compatibility_3⟩ : ∃ matrix_transform_vanishing : S.G.pointed_stalk_hom Ω, matrix_transform_vanishing.compatibility_condition_extension_data_boundedness ξ :=
    gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := S.ω) S.homogeneous hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have local_smoothness_2 : S.setup_satisfies_conditions m θ := relation_monotone_in_degree_degree_monotonicity_and_splitting hgm hS
  obtain ⟨C, ⟨Γ⟩⟩ := h_cast_nonneg_2 S m θ local_smoothness_2 Ω matrix_transform_vanishing o ξ T ⟨hξ, h_compatibility_3, hbasis.1, h_spec_prop⟩ hbasis
  obtain ⟨γ, _, k', K', _, _, _, _, _, f, c, j₀, index_map_2, φ, Φ, U, T', poincare_modular_map, sieve_bound, h_phi_eq_alpha, h_phi_exists_2, h_vol_bound, aeval_in_gen, hcases⟩ :=
    derivation_basis_and_linear_systems hG hT abs_fp_eq_fp S hΛ (relation_monotone_in_degree_degree_monotonicity_and_splitting (hlt m).le local_smoothness_2) K o₁ ζ hgen Γ
  set g₁ := G^[3] (G m) with hg₁
  have h_g1_eq_iterate : g₁ = G^[4] m := (Function.iterate_succ_apply G 3 m).symm
  obtain ⟨h_g_leq, h_iterate_le_7, hchain⟩ := growth_function_iterate_bound_valuation_goodness_bounds left_kernel_of_one_minus_eps hJ' hgm (d := finrank ℚ F) h_omega_cond
  rw [← h_g1_eq_iterate] at h_g_leq h_iterate_le_7 hchain
  have hm1 : 1 ≤ G m := (Nat.zero_le m).trans_lt (hlt m)
  have m_le_g1 : G m ≤ g₁ := by rw [h_g1_eq_iterate]; exact tower_growth_result 1 4 m m (by norm_num) le_rfl
  set W : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ with h_span
  set j_invariant_formula_sigma_embedding_derivations : Option (Fin (S.r + 1)) → F := fun i => i.elim (algebraMap S.k F θ) x with h_sigma_def
  set section_map : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x_i_in_e with h_def_2
  have gauge_approx : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aeval section_map h = algebraMap F S.E (aeval j_invariant_formula_sigma_embedding_derivations h) := by
    intro h
    rw [ring_hom_commutes_with_aeval_adic_valuation_main_theorems]
    refine congrArg (fun v => aeval v h) (funext fun i => ?_)
    cases i with
    | none => exact IsScalarTower.algebraMap_apply S.k F S.E θ
    | some l => rfl
  have hWx : def_specialization S.E W section_map := by
    have h := schur_vanishing_and_height_bounds.algebraic_independence_option_extension (algebraMap S.k S.E θ) hspec
    have e : W = fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.E Ω (algebraMap S.k S.E θ)) ξ := by
      funext i
      cases i with
      | none => exact IsScalarTower.algebraMap_apply S.k S.E Ω θ
      | some l => rfl
    rw [e]
    exact h
  have h_equiv_5 : zero_preserving_map W j_invariant_formula_sigma_embedding_derivations := by
    intro h h0
    have h1 := hWx (map (algebraMap ℤ S.E) h) (by rw [aeval_map_algebraMap]; exact h0)
    rw [aeval_map_algebraMap, gauge_approx] at h1
    exact (map_eq_zero_iff _ (algebraMap F S.E).injective).1 h1
  have aeval_nonzero_claim : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, bounded_height_number_field_structure (G^[50] m) h → aeval W h ≠ 0 →
      aeval j_invariant_formula_sigma_embedding_derivations h ≠ 0 := fun h hb hW h0 => h_subsolution h hb hW (by rw [gauge_approx, h0, map_zero])
  set w : γ ⊕ Fin (S.r + 1) → K' := Sum.elim (fun j => algebraMap k' K' (c j)) index_map_2 with h_w_def_2
  have hquot : ∀ q, ∃ a b : MvPolynomial (Option (Fin (S.r + 1))) ℤ, bounded_height_number_field_structure (G m) a ∧ bounded_height_number_field_structure (G m) b ∧
      aeval W b ≠ 0 ∧ aeval W b * φ (w q) = aeval W a := by
    rintro (j | l)
    · rcases hcases j with h | ⟨i, h⟩ | ⟨i, b, h⟩
      · exact ⟨X none, 1, degree_of_variable _ hm1, constant_one_genericity, by simp, by simp [w, h, W]⟩
      · rw [show φ (w (Sum.inl j)) = _ from h]
        exact Γ.quot i
      · rw [show φ (w (Sum.inl j)) = _ from h]
        exact (Γ.bounded_algebraic_dependence_2 i b).2
    · exact ⟨X (some l), 1, degree_of_variable _ hm1, constant_one_genericity, by simp, by simp [w, h_phi_eq_alpha, W]⟩
  choose semiconj_map countable_alg_closed hqa hqb h_q_ne_zero_2 h_cover_witness using hquot
  set project_shifted_filter : γ ⊕ Fin (S.r + 1) → F := fun q => aeval j_invariant_formula_sigma_embedding_derivations (semiconj_map q) / aeval j_invariant_formula_sigma_embedding_derivations (countable_alg_closed q) with project_shifted_filter_2
  have aeval_ne_zero_9 : ∀ q, aeval j_invariant_formula_sigma_embedding_derivations (countable_alg_closed q) ≠ 0 := fun q =>
    aeval_nonzero_claim _ ((hqb q).mono (tower_growth_result 1 50 m m (by norm_num) le_rfl)) (h_q_ne_zero_2 q)
  have hcons : ∀ q (t : MvPolynomial (Option (Fin (S.r + 1))) ℤ), φ (w q) = aeval W t → project_shifted_filter q = aeval j_invariant_formula_sigma_embedding_derivations t := by
    intro q t ht
    have h0 := h_equiv_5 (countable_alg_closed q * t - semiconj_map q) (by rw [map_sub, map_mul, ← ht, h_cover_witness, sub_self])
    rw [map_sub, map_mul, sub_eq_zero] at h0
    show aeval j_invariant_formula_sigma_embedding_derivations (semiconj_map q) / aeval j_invariant_formula_sigma_embedding_derivations (countable_alg_closed q) = aeval j_invariant_formula_sigma_embedding_derivations t
    rw [← h0, mul_div_cancel_left₀ _ (aeval_ne_zero_9 q)]
  have h_one_le_rho : abelian_function_data fun i => map f (S.ρ i) := fun i => by
    obtain ⟨e', coroot_commutes_with_other_e⟩ := S.homogeneous i
    exact ⟨e', coroot_commutes_with_other_e.map f⟩
  have h_lambda_nonneg_2 : ∀ b, (S.ω.base_change_along_field_ext f).Λ b = ∅ := hΛ
  have card_sigma_bound : Fintype.card γ + S.r + 1 ≤ g₁ := by
    have := poincare_modular_map.2.1
    omega
  let E' : alg_indep_data_algebraic_independence_bounding := { K := K', τ := U ⊕ T', y := vars_avoiding_subgroup c U index_map_2 T', indep := poincare_modular_map.2.2.2.2.1 }
  have bounded_submodule_family : E'.good_tuple_structure_truncated_gauge_approximation (G g₁) w := by
    refine ⟨?_, ?_, ?_⟩
    · show Fintype.card (U ⊕ T') ≤ G g₁
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
      have h1 : U.card ≤ Fintype.card γ := Finset.card_le_univ U
      have h2 : T'.card ≤ S.r + 1 := by simpa using Finset.card_le_univ T'
      have := hlt g₁
      omega
    · rw [Fintype.card_sum, Fintype.card_fin]
      have := hlt g₁
      omega
    · rintro (j | l)
      · exact (h_vol_bound j).mono (hlt g₁).le
      · exact (poincare_modular_map.2.2.2.2.2.2 l).1.mono (hlt g₁).le
  obtain ⟨h, h_bounded_poly, sl2_lower_nonzero, hz⟩ := hDE E' (G g₁) (γ ⊕ Fin (S.r + 1)) w bounded_submodule_family aeval_in_gen
  have hφw : aeval (fun q => φ (w q)) h ≠ 0 := by
    rw [← ring_hom_commutes_with_aeval_adic_valuation_main_theorems φ w h]
    exact (map_ne_zero φ).2 sl2_lower_nonzero
  have hM : G (G m + G (G g₁) + Fintype.card (γ ⊕ Fin (S.r + 1))) ≤ G^[50] m := by
    have eval_zero_neg_poly_eq_three_t_minus_one_sq : G (G g₁) = G^[6] m := by rw [h_g1_eq_iterate]; simp only [Function.iterate_succ_apply']
    have a1 : G m ≤ G^[6] m := tower_growth_result 1 6 m m (by norm_num) le_rfl
    have a3 : Fintype.card (γ ⊕ Fin (S.r + 1)) ≤ G^[7] m := by
      rw [Fintype.card_sum, Fintype.card_fin]
      exact (show Fintype.card γ + (S.r + 1) ≤ G^[4] m by rw [← h_g1_eq_iterate]; omega).trans
        (tower_growth_result 4 7 m m (by norm_num) le_rfl)
    have exponential_size_bound := (hsum 6 m _ _ a1 (eval_zero_neg_poly_eq_three_t_minus_one_sq ▸ le_rfl : G (G g₁) ≤ G^[6] m)).1
    have product_le_exponential := (hsum 7 m _ _ exponential_size_bound a3).1
    exact (hsum 8 m _ _ product_le_exponential product_le_exponential).2.2.2.2.2.trans (tower_growth_result 9 50 m m (by norm_num) le_rfl)
  have h_aeval_ne_zero_13 : aeval project_shifted_filter h ≠ 0 := by
    have h1 := schur_vanishing_and_height_bounds.schwarz_zippel_nonvanishing_ratio hG hM W section_map h_subsolution semiconj_map countable_alg_closed (fun j => ⟨hqa j, hqb j⟩)
      (fun q => φ (w q)) h_q_ne_zero_2 h_cover_witness h h_bounded_poly hφw
    have e : (fun j => aeval section_map (semiconj_map j) / aeval section_map (countable_alg_closed j)) = fun j => algebraMap F S.E (project_shifted_filter j) := by
      funext j
      simp only [project_shifted_filter, gauge_approx, map_div₀]
    rw [e, ← ring_hom_commutes_with_aeval_adic_valuation_main_theorems (algebraMap F S.E) project_shifted_filter h] at h1
    exact fun h0 => h1 (by rw [h0, map_zero])
  obtain ⟨A, ψ, -, h_w_ne_zero, -, -, h_psi_orthogonality, -⟩ := schur_vanishing_and_height_bounds.universal_property_witt W section_map hWx semiconj_map countable_alg_closed
    (fun q => φ (w q)) (fun q => by rw [gauge_approx]; exact (map_ne_zero _).2 (aeval_ne_zero_9 q)) h_cover_witness (Empty.elim : Empty → Ω)
    (Empty.elim : Empty → Polynomial (MvPolynomial (γ ⊕ Fin (S.r + 1)) ℤ)) (fun l => l.elim) (fun l => l.elim)
  have equiv_under_subst : zero_preserving_map w project_shifted_filter := by
    have h1 := schur_vanishing_and_height_bounds.eq_of_alg_hom_image A ψ (fun q => φ (w q)) h_w_ne_zero project_shifted_filter fun q => by
      rw [h_psi_orthogonality q, gauge_approx, gauge_approx, ← map_div₀]
    intro p hp
    exact h1 p (by rw [← ring_hom_commutes_with_aeval_adic_valuation_main_theorems φ w p, hp, map_zero])
  obtain ⟨z', h_ih_result_5, complex_sign_to_zmod2⟩ := hz F project_shifted_filter equiv_under_subst h_aeval_ne_zero_13
  have canonical_eq_scalar : ∀ l, z'.val (index_map_2 l) = x l := fun l => by
    rw [show index_map_2 l = w (Sum.inr l) from rfl, complex_sign_to_zmod2, hcons (Sum.inr l) (X (some l)) (by simp [w, h_phi_eq_alpha, W])]
    simp [j_invariant_formula_sigma_embedding_derivations]
  have val_map_eq_theta : z'.val (algebraMap k' K' (f θ)) = algebraMap S.k F θ := by
    rw [← sieve_bound, show algebraMap k' K' (c j₀) = w (Sum.inl j₀) from rfl, complex_sign_to_zmod2,
      hcons (Sum.inl j₀) (X none) (by simp [w, sieve_bound, h_phi_exists_2, W])]
    simp [j_invariant_formula_sigma_embedding_derivations]
  have h_in_set_a : ∀ q, w q ∈ z'.A := fun q => (h_ih_result_5 _ (bounded_submodule_family.2.2 q)).1
  have zv_pow_eq_one : ∀ i, z'.val (aeval index_map_2 (map f (σ i))) = aeval x (σ i) := by
    intro i
    obtain ⟨q, -, hq⟩ := bounded_dependence_14 i
    rw [← hq, map_option_polynomial, aeval_option_map, aeval_option_map]
    have e : (fun o : Option (Fin (S.r + 1)) => o.elim (algebraMap k' K' (f θ)) index_map_2) =
        fun o => o.elim (w (Sum.inl j₀)) fun l => w (Sum.inr l) := by
      funext o
      cases o <;> simp [w, sieve_bound]
    rw [e, valuation_commutes_with_aeval_algebraic_independence_derivations_2 z' _ (fun o => by
      cases o with
      | none => exact h_in_set_a (Sum.inl j₀)
      | some l => exact h_in_set_a (Sum.inr l))]
    refine congrArg (fun v => aeval v q) (funext fun o => ?_)
    cases o with
    | none => exact (congrArg z'.val (by simp [w, sieve_bound])).trans val_map_eq_theta
    | some l => exact canonical_eq_scalar l
  have h_phi_p : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k, φ (aeval index_map_2 (map f p)) = aeval ξ p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [h_phi_exists_2]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp [hp, h_phi_eq_alpha]
  have aeval_nonzero_3 : ∃ i, aeval index_map_2 (map f (σ i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := h_x_decomposition
    refine ⟨i, fun h0 => hi ?_⟩
    have h1 : aeval ξ (σ i) = 0 := by rw [← h_phi_p, h0, map_zero]
    have h2 := hspec (map (algebraMap S.k S.E) (σ i)) (by rw [aeval_map_algebraMap]; exact h1)
    rw [aeval_map_algebraMap, aeval_compat] at h2
    exact (map_eq_zero_iff _ (algebraMap F S.E).injective).1 h2
  have h_intro_var_40 : ∀ i, integer_lift_property g₁ c (map f (σ i)) := by
    intro i
    obtain ⟨q, h_rename_ring_hom, hq⟩ := bounded_dependence_14 i
    refine ⟨rename (fun o : Option (Fin (S.r + 1)) => o.elim (Sum.inl j₀) Sum.inr) q, (h_rename_ring_hom.rename _).mono h_g_leq, ?_⟩
    rw [← hq, map_option_polynomial, aeval_rename, derivations_and_power_series_independence.eval_poly_ring_hom]
    exact congrArg (fun v => aeval v q) (funext fun o => by cases o <;> simp [sieve_bound])
  have q_exists := gluing_data_structure_derivation_height_main.solution_normalization abs_fp_eq_fp S.homogeneous S.ω S.G S.spanning S.closed K o₁ ζ hgen hΛ f o index_map_2
    Φ.rename_to_expanded_vars_extension_existence_and_growth_bounds
  have is_open_n := gluing_data_structure_derivation_height_main.multivariate_polynomial_nonvanishing h_one_le_rho Φ h_lambda_nonneg_2 (fun i => ⟨e, (hσ i).map f⟩) aeval_nonzero_3
  have key := h_meromorphic_entries g₁ γ k' c S.r S.ι (fun i => map f (S.ρ i)) h_one_le_rho (S.ω.base_change_along_field_ext f) K' o index_map_2 Φ U T' poincare_modular_map q_exists ι'
    (fun i => map f (σ i)) e (fun i => (hσ i).map f) (hcard.trans h_g_leq) h_intro_var_40 is_open_n F z' h_ih_result_5 V
  have hxv : (fun l => z'.val (index_map_2 l)) = x := funext canonical_eq_scalar
  have h_supported_2 : (fun i => z'.val (aeval index_map_2 (map f (σ i)))) = fun i => aeval x (σ i) := funext zv_pow_eq_one
  rw [hxv, h_supported_2] at key
  unfold gluing_data_structure_derivation_height_main.auxiliary_height_bound_derivation_height_main at key
  rw [omega_vanishing _ h_lambda_nonneg_2, zero_add] at key
  have implication_chain_4 : G m ≤ G^[5] m := tower_growth_result 1 5 m m (by norm_num) le_rfl
  have hB : ∀ j, logHeight₁ (z'.val (algebraMap k' K' (c j))) ≤
      (G^[30] (m + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    intro j
    rw [show algebraMap k' K' (c j) = w (Sum.inl j) from rfl, complex_sign_to_zmod2]
    exact log_height_bound_via_specialization hG hT h_log_height_8 h_kernel_bound_3 mult_eval_graded_ideal S hΛ local_smoothness_2 K o₁ ζ hgen Γ F x h_equiv_5 aeval_nonzero_claim (φ (w (Sum.inl j))) (hcases j)
      (semiconj_map _) (countable_alg_closed _) ((hqa _).mono implication_chain_4) ((hqb _).mono implication_chain_4) (h_q_ne_zero_2 _) (h_cover_witness _)
  set d := finrank ℚ F with hd
  set option_bool_fin_pair_type := 1 + Real.log |(discr F : ℝ)| with h_indicator_sum
  set B := (G^[30] (m + d) : ℝ) with b_def
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have complexification_tensor_lift : 0 ≤ option_bool_fin_pair_type := by linarith
  have h_witness_89 : 0 ≤ ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ logHeight x := logHeight_nonneg x
  have h_card_bound_35 : (Fintype.card γ : ℝ) ≤ g₁ := by exact_mod_cast (by omega : Fintype.card γ ≤ g₁)
  have h_alg_indep_basis : 0 ≤ B * option_bool_fin_pair_type := mul_nonneg (Nat.cast_nonneg _) complexification_tensor_lift
  have h_sum_mult_log : ∑ j, logHeight₁ (z'.val (algebraMap k' K' (c j))) ≤ (g₁ : ℝ) * (B * option_bool_fin_pair_type) := by
    calc _ ≤ ∑ _j : γ, B * option_bool_fin_pair_type := Finset.sum_le_sum fun j _ => hB j
      _ = (Fintype.card γ : ℝ) * (B * option_bool_fin_pair_type) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h_card_bound_35 h_alg_indep_basis
  have h_g_le_n_2 : 1 / ((g₁ : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h_g_leq 1)
  have t1 := mul_le_mul_of_nonneg_right h_g_le_n_2 height_bound_with_discriminant_height_and_lattice_definitions
  have t2 := mul_le_mul_of_nonneg_right (show (G g₁ : ℝ) ≤ G'' g by exact_mod_cast h_iterate_le_7) h_witness_89
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : (G g₁ : ℝ) * ∑ j, logHeight₁ (z'.val (algebraMap k' K' (c j))) ≤ G g₁ * ((g₁ : ℝ) * (B * option_bool_fin_pair_type)) :=
    mul_le_mul_of_nonneg_left h_sum_mult_log (Nat.cast_nonneg _)
  have h_g_bound_2 : (G g₁ : ℝ) * g₁ * B + G (g₁ + d) ≤ G'' (g + d) := by
    simp only [b_def]
    exact_mod_cast hchain
  have symplectic_action_implies_matrix_en := mul_le_mul_of_nonneg_right h_g_bound_2 complexification_tensor_lift
  have eval_one_plus_three_sum_twelve : ((G g₁ : ℝ) * g₁ * B + G (g₁ + d)) * option_bool_fin_pair_type = (G g₁ : ℝ) * ((g₁ : ℝ) * (B * option_bool_fin_pair_type)) + G (g₁ + d) * option_bool_fin_pair_type := by ring
  unfold shifted_bound_function_algebraic_independence_bounding
  linarith [key, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, symplectic_action_implies_matrix_en, eval_one_plus_three_sum_twelve]

end valuation_goodness_bounds

open valuation_goodness_bounds in
theorem triple_relation_implies_approximation_bound : valuation_goodness_bounds := by
  intro abs_fp_eq_fp G G' G'' left_kernel_of_one_minus_eps hJ' hT bound_result_2 h_log_height_8 h_cast_nonneg_2 h_kernel_bound_3 mult_eval_graded_ideal hDE h_meromorphic_entries g k _ _ θ r ι _ ρ hρ ω G₀ homogeneous_submodule_as_span nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hΛ hsize analyticity_hyp K _ _ o
    ζ hgen ι' _ σ e hσ hcard bounded_dependence_14 F _ _ _ z norm_nonneg_z hzρ h_separation V
  haveI : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
  haveI : IsAlgClosure k (AlgebraicClosure F) := IsAlgClosure.ofAlgebraic k F (AlgebraicClosure F)
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra h
    push_neg at h
    exact norm_nonneg_z (funext h)
  set x : Fin (r + 1) → F := (z b)⁻¹ • z with h_x_def
  have hxs : ∀ {e' : ℕ} {p : MvPolynomial (Fin (r + 1)) k}, p.IsHomogeneous e' → aeval x p = (z b)⁻¹ ^ e' * aeval z p :=
    fun hp => tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hp _ _
  have h_sum_split_2 : normalized_sum_split_places e z (fun i => aeval z (σ i)) V = normalized_sum_split_places e x (fun i => aeval x (σ i)) V := by
    have h := scaling_invariance_valuation_goodness_bounds e x (fun i => aeval x (σ i)) hb V
    simp only [h_x_def, smul_smul, mul_inv_cancel₀ hb, one_smul] at h
    rw [← h]
    congr 1
    funext i
    rw [hxs (hσ i), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb, one_pow, one_mul]
  have hh : logHeight x = logHeight z := logHeight_smul_eq_logHeight z (inv_ne_zero hb)
  rw [h_sum_split_2, ← hh]
  have hx : ω.base_point_condition b x := ⟨hΛ b, by simp [x, hb], fun i => by
    obtain ⟨e', coroot_commutes_with_other_e⟩ := hρ i
    rw [hxs coroot_commutes_with_other_e, hzρ i, mul_zero]⟩
  have h_x_decomposition : ∃ i, aeval x (σ i) ≠ 0 := by
    obtain ⟨i, hi⟩ := h_separation
    exact ⟨i, by rw [hxs (hσ i)]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb)) hi⟩
  exact liouville_inequality_valuation_goodness_bounds left_kernel_of_one_minus_eps hJ' hT abs_fp_eq_fp bound_result_2 h_log_height_8 h_cast_nonneg_2 h_kernel_bound_3 mult_eval_graded_ideal hDE h_meromorphic_entries
    ⟨k, r, ι, ρ, hρ, ω, G₀, homogeneous_submodule_as_span, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, AlgebraicClosure F⟩ hΛ ⟨inferInstance, hsize, analyticity_hyp⟩ K o ζ hgen hσ hcard bounded_dependence_14 F
    x hx h_x_decomposition V

end valuation_height_bounds_3.derivation_height_main
