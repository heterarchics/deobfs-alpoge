module
public import Proofs.integral_basis_span
public import Proofs.weighted_homogeneity_lemmas
public import Proofs.polynomial_divisibility_subring
public import Proofs.rational_root_bounds
public import Proofs.simultaneous_vanishing_lift
public import Proofs.fast_growing_iterate_bounds
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.bounded_integral_presentation bounded_height_framework_2.graded_localization_algebra Fintype
open scoped Nat

variable {g M : ℕ}

private theorem approx_bound_monotone_degree {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : bounded_dependence_with_constant a y x)
    (hab : a ≤ b) : bounded_dependence_with_constant b y x :=
  h.imp fun _ hH => ⟨hH.1, (bounded_poly_closure_properties_holds _ Unit a b _ 0).1 hab hH.2.1, hH.2.2⟩

private theorem generic_degree_monotone {E : alg_indep_data_algebraic_independence_bounding} {a b : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K} (h : E.smooth_nonvanishing_theta_structure a w) (hab : a ≤ b) :
    E.smooth_nonvanishing_theta_structure b w :=
  ⟨h.1.trans hab, h.2.1.trans hab, fun l => approx_bound_monotone_degree (h.2.2 l) hab⟩

private theorem poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : bounded_univariate_poly_of_mv a q)
    (hab : a ≤ b) : bounded_univariate_poly_of_mv b q :=
  ⟨h.1.trans hab, fun k => (bounded_poly_closure_properties_holds _ Unit a b _ 0).1 hab (h.2 k)⟩

private theorem power_condition_base_case {τ K : Type} [CommRing K] (y : τ → K) {b : ℕ} (hb : 1 ≤ b) : bounded_dependence_with_constant b y 0 := by
  refine ⟨X none, X_ne_zero _, (bounded_poly_closure_properties_holds _ Unit 1 b _ 0).1 hb ((bounded_poly_closure_properties_holds _ Unit 1 1 0 0).2.2.1 none), ?_⟩
  simp

private theorem integrality_scaled_by_nat {G : ℕ → ℕ} (hG : good_basis_data G) (h_extra_40 : size_bound_class.inverse_and_integer_relation_preservation G) (E : alg_indep_data_algebraic_independence_bounding) {b n : ℕ} {x : E.K}
    (hx : bounded_dependence_with_constant b E.y x) (hn : n ≤ b) : bounded_dependence_with_constant (G^[2] b) E.y ((n : E.K) * x) := by
  have hn' : bounded_dependence_with_constant (G b) E.y ((n : ℤ) : E.K) :=
    (h_extra_40 E b x x hx hx).2.2.2.2.2 n (by simpa using hn.trans Nat.lt_two_pow_self.le)
  rw [Int.cast_natCast] at hn'
  exact (h_extra_40 E (G b) _ _ hn' (approx_bound_monotone_degree hx (hG.B_lt_C b).le)).2.1

private theorem integrality_scaling_inequality {x : fraction_ring_of_integral_domain g} {b c k : ℕ} (transition_matrix_existence : 0 < k) (hk : k ^ b ≤ 2 ^ c)
    {q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℤ)} (hqm : q.Monic) (hqb : bounded_univariate_poly_of_mv b q)
    (hq : q.eval₂ (eval₂Hom (Int.castRingHom (fraction_ring_of_integral_domain g)) (embed_into_ring_of_integers M)) x = 0) :
    ∃ q' : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℤ), q'.Monic ∧ bounded_univariate_poly_of_mv (b + c) q' ∧
      q'.eval₂ (eval₂Hom (Int.castRingHom (fraction_ring_of_integral_domain g)) (embed_into_ring_of_integers M)) ((k : fraction_ring_of_integral_domain g) * x) = 0 := by
  refine ⟨q.scaleRoots (k : MvPolynomial (derivation_rank_kernel_structure g M) ℤ), (Polynomial.monic_scaleRoots_iff _).mpr hqm,
    ⟨?_, fun i => ?_⟩, ?_⟩
  · rw [Polynomial.natDegree_scaleRoots]
    exact hqb.1.trans (Nat.le_add_right _ _)
  · rw [Polynomial.coeff_scaleRoots, ← map_natCast (C : ℤ →+* MvPolynomial (derivation_rank_kernel_structure g M) ℤ), ← map_pow]
    refine (bounded_poly_closure_properties_holds _ Unit b c _ _).2.2.2.2.2.2.1 (hqb.2 i) ((bounded_poly_closure_properties_holds _ Unit c c 0 0).2.2.2.1 _ ?_)
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (Nat.pow_le_pow_right transition_matrix_existence ((Nat.sub_le _ _).trans hqb.1)).trans hk
  · simpa using Polynomial.scaleRoots_eval₂_eq_zero (eval₂Hom (Int.castRingHom (fraction_ring_of_integral_domain g)) (embed_into_ring_of_integers M))
      (s := (k : MvPolynomial (derivation_rank_kernel_structure g M) ℤ)) hq

private theorem sum_range_if_lemma {α : Type} [AddCommMonoid α] (f : ℕ → α) (a b : ℕ) :
    ∑ d ∈ Finset.range a, (if d < b then f d else 0) = ∑ d ∈ Finset.range (min a b), f d := by
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp [lt_min_iff]

private theorem integral_over_smaller_subalgebra {L : Type} [Field L] [Algebra ℚ L] {R S : Subalgebra ℚ L}
    (h : ∀ a ∈ S, IsIntegral R a) {x : L} (hx : IsIntegral S x) : IsIntegral R x := by
  let f : S →+* integralClosure R L := (algebraMap S L).codRestrict (integralClosure R L) fun a => h a a.2
  obtain ⟨p, pm_intertwining_2, hp⟩ := hx
  exact isIntegral_trans x ⟨p.map f, pm_intertwining_2.map _, by rwa [Polynomial.eval₂_map]⟩

private theorem subalgebra_elements_integral_algebraic_independence_bounding {L : Type} [Field L] [Algebra ℚ L] {R : Subalgebra ℚ L} {x : L} (hx : x ∈ R) :
    IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

private theorem div_scalar_stays_in_subalgebra {S : Subalgebra ℚ (fraction_ring_of_integral_domain g)} {x : fraction_ring_of_integral_domain g} {n : ℕ}
    (hn : 0 < n) (h : (n : fraction_ring_of_integral_domain g) * x ∈ S) : x ∈ S := by
  have hn' : (n : fraction_ring_of_integral_domain g) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (fraction_ring_of_integral_domain g))]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hn.ne')
  have h' := S.smul_mem h ((n : ℚ)⁻¹)
  rwa [Algebra.smul_def, map_inv₀, map_natCast, inv_mul_cancel_left₀ hn'] at h'

private theorem adjoin_range_le_module :
    Algebra.adjoin ℚ (Set.range (embed_into_ring_of_integers (g := g) M)) ≤ cyclotomic_subalgebra_image g M :=
  Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    exact Subalgebra.mem_map.mpr ⟨theta_series_with_characteristic M a, eisenstein_series_in_lattice M a, rfl⟩)

private theorem algebra_map_preserves_adjoin {r : localized_ring_gaussian_theta_transformations g}
    (hr : r ∈ Algebra.adjoin ℚ (Set.range (theta_series_with_characteristic (g := g) M))) :
    algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) r ∈ Algebra.adjoin ℚ (Set.range (embed_into_ring_of_integers (g := g) M)) := by
  set f := IsScalarTower.toAlgHom ℚ (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)
  have h : f r ∈ (Algebra.adjoin ℚ (Set.range (theta_series_with_characteristic (g := g) M))).map f :=
    Subalgebra.mem_map.mpr ⟨r, hr, rfl⟩
  rw [AlgHom.map_adjoin] at h
  refine Algebra.adjoin_mono ?_ h
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨a, rfl⟩

private theorem module_membership_by_span {s : Finset (localized_ring_gaussian_theta_transformations g)}
    (hs : (generated_subalgebra_closure g M : Set (localized_ring_gaussian_theta_transformations g)) =
      Submodule.span (Algebra.adjoin ℚ (Set.range (theta_series_with_characteristic (g := g) M))) (s : Set (localized_ring_gaussian_theta_transformations g)))
    (N : Submodule (Algebra.adjoin ℚ (Set.range (embed_into_ring_of_integers (g := g) M))) (fraction_ring_of_integral_domain g))
    (hN : ∀ F ∈ s, algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) F ∈ N) {y : fraction_ring_of_integral_domain g}
    (hy : y ∈ cyclotomic_subalgebra_image g M) : y ∈ N := by
  obtain ⟨F, hF, rfl⟩ := Subalgebra.mem_map.mp hy
  have hF' : F ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (theta_series_with_characteristic (g := g) M))) (s : Set _) := by
    rw [← SetLike.mem_coe, ← hs]; exact hF
  clear hF hy
  induction hF' using Submodule.span_induction with
  | mem x hx => exact hN x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact N.smul_mem (⟨_, algebra_map_preserves_adjoin a.2⟩ : Algebra.adjoin ℚ _) hx

private theorem integral_over_adjoin_simultaneous_vanishing_lift (hfin : finite_generation_property_gaussian_theta_transformations g M) {x : fraction_ring_of_integral_domain g}
    (hx : x ∈ cyclotomic_subalgebra_image g M) : IsIntegral (Algebra.adjoin ℚ (Set.range (embed_into_ring_of_integers (g := g) M))) x := by
  classical
  obtain ⟨s, hs⟩ := hfin
  set adjoin_set := Algebra.adjoin ℚ (Set.range (embed_into_ring_of_integers (g := g) M))
  set f := IsScalarTower.toAlgHom ℚ (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)
  set N : Submodule adjoin_set (fraction_ring_of_integral_domain g) := Submodule.span adjoin_set (f '' (s : Set (localized_ring_gaussian_theta_transformations g)))
  have hsub₁ : ∀ y ∈ cyclotomic_subalgebra_image g M, y ∈ N := fun y hy =>
    module_membership_by_span hs N (fun F hF => Submodule.subset_span ⟨F, hF, rfl⟩) hy
  have h_sub_result_2 : ∀ y ∈ N, y ∈ cyclotomic_subalgebra_image g M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F, hFs, rfl⟩ := hx
      exact Subalgebra.mem_map.mpr ⟨F, by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span hFs, rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def]
      exact mul_mem (adjoin_range_le_module a.2) hx
  refine isIntegral_of_smul_mem_submodule N ?_ ⟨s.image f, by rw [Finset.coe_image]⟩ x
    fun n hn => hsub₁ _ (mul_mem hx (h_sub_result_2 n hn))
  exact fun h => one_ne_zero ((Submodule.mem_bot _).mp (h ▸ hsub₁ 1 (one_mem _)))

private theorem option_element_in_module (o : Option (derivation_rank_kernel_structure g M ⊕ Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M))) :
    algebra_map_option_sum g M o ∈ cyclotomic_subalgebra_image g M := by
  rcases o with _ | a | f | E
  · exact Subalgebra.mem_map.mpr ⟨_, constant_in_lattice M, rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, eisenstein_series_in_lattice M a, rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, frame_product_in_lattice M f, rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, multi_eisenstein_in_lattice M E, rfl⟩

private theorem aeval_eval2_commute_simultaneous_vanishing_lift (P : structure_weighted_generators g M) (q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℤ))
    (y : P.η) : aeval P.eval_map_cyclotomic_quotient_ring_construction (q.eval₂ (rename Sum.inl).toRingHom (X (.inr y) : MvPolynomial P.witt_eval2_map_commute ℤ)) =
      q.eval₂ (eval₂Hom (Int.castRingHom (fraction_ring_of_integral_domain g)) (embed_into_ring_of_integers M)) (P.gen y) := by
  have hφ : ((aeval P.eval_map_cyclotomic_quotient_ring_construction : MvPolynomial P.witt_eval2_map_commute ℤ →ₐ[ℤ] fraction_ring_of_integral_domain g) : MvPolynomial P.witt_eval2_map_commute ℤ →+* fraction_ring_of_integral_domain g).comp
      (rename Sum.inl).toRingHom = eval₂Hom (Int.castRingHom (fraction_ring_of_integral_domain g)) (embed_into_ring_of_integers M) :=
    MvPolynomial.ringHom_ext (fun c => by simp) (fun a => by simp [structure_weighted_generators.eval_map_cyclotomic_quotient_ring_construction])
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, hφ, AlgHom.coe_toRingHom, aeval_X]
  rfl

theorem exists_generator_at_iterate {G : ℕ → ℕ} (hG : good_basis_data G) (hT : group_hypotheses_conjunction G) (hF : subfield_membership) (cone_satisfaction_2 : valid_params_simultaneous_vanishing_lift g M)
    {s : ℕ} (hs : g + M ≤ s) (hw : bounded_sized_family s (global_target_map g M)) : ∃ P : structure_weighted_generators g M, problem_structure P (G^[12] s) := by
  classical
  obtain ⟨τ, hτ, y, hy, witness_6, h_bound_property, hsize⟩ := hw
  let E : alg_indep_data_algebraic_independence_bounding := alg_indep_data_algebraic_independence_bounding.mk (complex_extension_type g) τ y hy
  let ψ : fraction_ring_of_integral_domain g →+* E.K := fraction_ring_lift_to_target g
  have h_bounded_dependence_2 : ∀ o, bounded_dependence_with_constant s E.y (ψ (algebra_map_option_sum g M o)) := fun o => by
    rw [show ψ (algebra_map_option_sum g M o) = global_target_map g M (.inl o) from option_sum_eval_inl o]
    exact hsize _
  have h_extra_40 : size_bound_class.inverse_and_integer_relation_preservation G := hT.1.1.1
  have hle : ∀ {i j : ℕ}, i ≤ j → G^[i] s ≤ G^[j] s := fun h => hG.lift_iterate_monotone h le_rfl
  have hsG : ∀ i, s ≤ G^[i] s := fun i => hG.iterate_G_ge_b i s
  have hfin : finite_generation_property_gaussian_theta_transformations g M := cone_satisfaction_2.2.2.2.1
  have card_bound_9 : card (Option (derivation_rank_kernel_structure g M ⊕ Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M))) ≤ s :=
    (Fintype.card_le_of_injective _ Sum.inl_injective).trans h_bound_property
  have card_kernel_le_s : card (derivation_rank_kernel_structure g M) ≤ s :=
    (Fintype.card_le_of_injective (fun a => (some (Sum.inl a) : Option (derivation_rank_kernel_structure g M ⊕ Frame g M ⊕
      (Fin g → derivation_rank_kernel_structure g M)))) fun a b h => by simpa using h).trans card_bound_9
  have card_frame_bound : card (Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M)) ≤ s :=
    (Fintype.card_le_of_injective (fun o => (some (Sum.inr o) : Option (derivation_rank_kernel_structure g M ⊕ Frame g M ⊕
      (Fin g → derivation_rank_kernel_structure g M)))) fun a b h => by simpa using h).trans card_bound_9
  have hw0 : E.smooth_nonvanishing_theta_structure s fun o => ψ (algebra_map_option_sum g M o) := ⟨witness_6, card_bound_9, h_bounded_dependence_2⟩
  have hθ : ∀ b, s ≤ b → E.smooth_nonvanishing_theta_structure b fun a => ψ (embed_into_ring_of_integers M a) := fun b hb =>
    generic_degree_monotone ⟨witness_6, card_kernel_le_s, fun a => h_bounded_dependence_2 (some (.inl a))⟩ hb
  have h_eval_zero_18 : Algebra.adjoin ℚ (Set.range (embed_into_ring_of_integers (g := g) M)) ≤ adjoin_subalgebra_from_range g M :=
    Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact Algebra.subset_adjoin ⟨some (.inl a), rfl⟩)
  have support_subset_2 : adjoin_subalgebra_from_range g M ≤ cyclotomic_subalgebra_image g M :=
    Algebra.adjoin_le (Set.range_subset_iff.mpr option_element_in_module)
  have integral_in_adjoin : ∀ x, IsIntegral (adjoin_subalgebra_from_range g M) x →
      IsIntegral (Algebra.adjoin ℚ (Set.range (embed_into_ring_of_integers (g := g) M))) x := fun x hx =>
    integral_over_smaller_subalgebra (fun a ha => integral_over_adjoin_simultaneous_vanishing_lift hfin (support_subset_2 ha)) hx
  obtain ⟨z, integral_basis_result, hz_span, h_deformation⟩ := integral_basis_span hT.2.2.2.2.2.2.2 E ψ hw0
  choose D xs hxs hsum using fun i => integral_element_decomposition_simultaneous_vanishing_lift (hz_span i).1 (hz_span i).2
  have decomp_vanishing := fun i => decomposition_vanishing_and_bound hT.1 hG E ψ (hs.trans (hG.B_lt_C s).le) (generic_degree_monotone hw0 (hG.B_lt_C s).le)
    (hz_span i).1 (integral_basis_result.2.2 i) (fun d => ⟨(hxs i d).1, (hxs i d).2.1⟩) (hsum i)
  let K := G^[4] (G s)
  have h_xs_zero : ∀ i, ∀ d < D i, K ≤ d → xs i d = 0 := fun i => (decomp_vanishing i).1
  have h_bounded_dep_2 : ∀ i, ∀ d < D i, bounded_dependence_with_constant K E.y (ψ (xs i d)) := fun i => (decomp_vanishing i).2
  have hK : K ≤ G^[5] s := le_rfl
  have hsK : s ≤ K := hsG 5
  let fr : Fin (G s) → Fin K → fraction_ring_of_integral_domain g := fun i d => if (d : ℕ) < D i then xs i d else 0
  have h_integral_5 : ∀ i (d : Fin K), is_d_integral_element d (fr i d) := fun i d => by
    simp only [fr]
    split_ifs
    · exact (hxs i d).1
    · simpa using (hxs i d).1.degree_pred_scalar_mul 0
  have h_in_closure_3 : ∀ i d, fr i d ∈ subfield_closure_from_range g M := fun i d => by
    simp only [fr]
    split_ifs
    exacts [(hxs i d).2.1, zero_mem _]
  have fr_is_integral : ∀ i d, IsIntegral (adjoin_subalgebra_from_range g M) (fr i d) := fun i d => by
    simp only [fr]
    split_ifs
    exacts [(hxs i d).2.2, isIntegral_zero]
  have bounded_dependence_psi : ∀ i d, bounded_dependence_with_constant K E.y (ψ (fr i d)) := fun i d => by
    simp only [fr]
    split_ifs with h
    · exact h_bounded_dep_2 i d h
    · rw [map_zero]
      exact power_condition_base_case _ (le_trans (by omega : 1 ≤ s + 2) ((hG.g_lower_bound_linear s).trans (hG.iterate_G_ge_b 4 (G s))))
  have h_z_eq_sum_fr : ∀ i, z i = ∑ d : Fin K, fr i d := fun i => by
    have h1 : ∑ d : Fin K, fr i d = ∑ d ∈ Finset.range K, (if d < D i then xs i d else 0) :=
      Fin.sum_univ_eq_sum_range (fun d => if d < D i then xs i d else 0) K
    rw [h1, sum_range_if_lemma, min_comm, ← sum_range_if_lemma, hsum i]
    refine Finset.sum_congr rfl fun d hd => ?_
    split_ifs with h
    · rfl
    · exact h_xs_zero i d (Finset.mem_range.mp hd) (not_lt.mp h)
  choose m hm0 remainder_bound q hqm hqb h_choose_14 using fun i d =>
    integral_element_bounded_degree hT.1 hG E ψ (hθ K hsK) (bounded_dependence_psi i d) (integral_in_adjoin _ (fr_is_integral i d))
  let algebra_map_sum_inl : Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M) → fraction_ring_of_integral_domain g := fun o => algebra_map_option_sum g M (some (.inr o))
  choose h_finite_place_log h_choose_second h_choose_8 h_lie_basis choice_fn_2 h_chosen_witness chosen_witness using fun o =>
    integral_element_bounded_degree hT.1 hG E ψ (hθ s le_rfl) (h_bounded_dependence_2 (some (.inr o)))
      (integral_over_adjoin_simultaneous_vanishing_lift hfin (option_element_in_module (some (.inr o))))
  let n := ∏ o, h_finite_place_log o
  have quadratic_form_real_part_nonnegativity : 0 < n := Finset.prod_pos fun o _ => h_choose_second o
  have hnle : n ≤ G^[4] s :=
    (Finset.prod_le_pow_card _ _ _ fun o _ => h_choose_8 o).trans
      ((Nat.pow_le_pow_right ((hG.B_lt_C _).trans_le' (Nat.zero_le _)) (by rw [Finset.card_univ]; exact card_frame_bound)).trans
        (hG.two_pow_q_le_C (i := 3) (b := s) le_rfl (hsG 3)))
  have h_monic_exists : ∀ o, ∃ q' : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℤ), q'.Monic ∧
      bounded_univariate_poly_of_mv (G^[12] s) q' ∧
      q'.eval₂ (eval₂Hom (Int.castRingHom (fraction_ring_of_integral_domain g)) (embed_into_ring_of_integers M)) ((n : fraction_ring_of_integral_domain g) * algebra_map_sum_inl o) = 0 := by
    intro o
    obtain ⟨k, hk⟩ : h_finite_place_log o ∣ n := Finset.dvd_prod_of_mem h_finite_place_log (Finset.mem_univ o)
    have transition_matrix_existence : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk; omega
    have hkle : k ≤ n := by rw [hk]; exact Nat.le_mul_of_pos_left k (h_choose_second o)
    have h_cubic_bound_12 : k ^ G^[3] s ≤ 2 ^ G^[5] s :=
      (Nat.pow_le_pow_left (hkle.trans hnle) _).trans ((Nat.pow_le_pow_right (by omega) (hle (by norm_num))).trans
        ((hG.two_pow_q_le_C le_rfl le_rfl).trans Nat.lt_two_pow_self.le))
    obtain ⟨q', h1, h2, h3⟩ := integrality_scaling_inequality transition_matrix_existence h_cubic_bound_12 (choice_fn_2 o) (h_chosen_witness o) (chosen_witness o)
    refine ⟨q', h1, poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 h2 ((hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hle (by norm_num)) le_rfl).trans (hle (by norm_num))), ?_⟩
    rw [show (n : fraction_ring_of_integral_domain g) * algebra_map_sum_inl o = (k : fraction_ring_of_integral_domain g) * ((h_finite_place_log o : fraction_ring_of_integral_domain g) * algebra_map_sum_inl o) by
      rw [hk]; push_cast; ring]
    exact h3
  have bounded_integral_power_and_root : algebraMap ℂ (fraction_ring_of_integral_domain g) (root_of_unity_exponential M) = algebra_map_option_sum g M none :=
    IsScalarTower.algebraMap_apply ℂ (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) _
  let gen : Unit ⊕ ((Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M)) ⊕ (Fin (G s) × Fin K)) → fraction_ring_of_integral_domain g :=
    Sum.elim (fun _ => algebraMap ℂ (fraction_ring_of_integral_domain g) (root_of_unity_exponential M))
      (Sum.elim (fun o => (n : fraction_ring_of_integral_domain g) * algebra_map_sum_inl o) fun p => (m p.1 p.2 : fraction_ring_of_integral_domain g) * fr p.1 p.2)
  let wt : Unit ⊕ ((Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M)) ⊕ (Fin (G s) × Fin K)) → ℕ :=
    Sum.elim (fun _ => 0) (Sum.elim (Sum.elim (fun _ => dimension_formula_g g) fun _ => g + 2) fun p => (p.2 : ℕ))
  have w_monic_poly_exists : ∀ l, ∃ q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℤ), q.Monic ∧ bounded_univariate_poly_of_mv (G^[12] s) q ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (fraction_ring_of_integral_domain g)) (embed_into_ring_of_integers M)) (gen l) = 0 := by
    rintro (_ | o | ⟨i, d⟩)
    · have hM : 0 < M := cone_satisfaction_2.2.1
      have hN : 8 * M ^ 2 ≠ 0 := by positivity
      refine ⟨Polynomial.X ^ (8 * M ^ 2) - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hN, ⟨?_, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.natDegree_X_pow_sub_C]
        have hMs : M ≤ G^[1] s := (by omega : M ≤ s).trans (hsG 1)
        have z_sub_x_ne_zero : 8 ≤ G^[2] s := (by norm_num : 8 ≤ 1000).trans (hG.thousand_le_double_iterate s)
        have m_le_m_sq : M * M ≤ G^[2] s := hG.valuation_mul_mono hMs hMs
        rw [sq]
        exact (hG.valuation_mul_mono z_sub_x_ne_zero m_le_m_sq).trans (hle (by norm_num))
      · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        have hC : ∀ c : ℤ, c.natAbs ≤ 1 → bounded_height_number_field_conditions (G^[12] s) (C c : MvPolynomial (derivation_rank_kernel_structure g M) ℤ) :=
          fun c hc => (bounded_poly_closure_properties_holds _ Unit (G^[12] s) 0 0 0).2.2.2.1 c (hc.trans Nat.one_le_two_pow)
        split_ifs
        · simpa using hC 0 (by norm_num)
        · simpa using hC 1 (by norm_num)
        · simpa using hC (-1) (by norm_num)
        · simpa using hC 0 (by norm_num)
      · have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN).pow_eq_one
        push_cast at h
        simp [gen, root_of_unity_exponential, ← map_pow, h]
    · exact h_monic_exists o
    · exact ⟨q i d, hqm i d, poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 (hqb i d)
        ((hG.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 3 hK).trans (hle (by norm_num))), h_choose_14 i d⟩
  have integral_element : ∀ l, is_d_integral_element (wt l) (gen l) := by
    rintro (_ | (f | E') | ⟨i, d⟩)
    · change is_d_integral_element 0 (algebraMap ℂ (fraction_ring_of_integral_domain g) (root_of_unity_exponential M))
      rw [IsScalarTower.algebraMap_apply ℂ (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)]
      exact algebra_map_preserves_degree_gaussian_theta_transformations (degree_algebraMap_eq_zero _)
    · have h := (algebra_map_preserves_degree_gaussian_theta_transformations (frame_element_has_degree_bound M f)).degree_pred_scalar_mul (n : ℤ)
      rw [Int.cast_natCast] at h
      exact h
    · have h := (algebra_map_preserves_degree_gaussian_theta_transformations (degree_of_relation_element M E')).degree_pred_scalar_mul (n : ℤ)
      rw [Int.cast_natCast] at h
      exact h
    · have h := (h_integral_5 i d).degree_pred_scalar_mul (m i d : ℤ)
      rw [Int.cast_natCast] at h
      exact h
  have h_gen_in_closure : ∀ l, gen l ∈ subfield_closure_from_range g M := by
    rintro (_ | o | ⟨i, d⟩)
    · change algebraMap ℂ (fraction_ring_of_integral_domain g) (root_of_unity_exponential M) ∈ _
      rw [bounded_integral_power_and_root]
      exact Subfield.subset_closure ⟨none, rfl⟩
    · exact mul_mem (natCast_mem _ n) (Subfield.subset_closure ⟨some (.inr o), rfl⟩)
    · exact mul_mem (natCast_mem _ _) (h_in_closure_3 i d)
  have h_subfield_closure_subset : ∀ x ∈ subfield_closure_from_range g M, x ∈ cyclotomic_subfield_closure g M := fun x hx =>
    (Subfield.closure_le.mpr (Set.range_subset_iff.mpr fun o =>
      subalgebra_subset_subfield g M (option_element_in_module o))) hx
  set A := Algebra.adjoin ℚ (Set.range (Sum.elim (embed_into_ring_of_integers M) gen))
  have h_algebra_map_mem : ∀ o, algebra_map_option_sum g M o ∈ A := by
    rintro (_ | a | o)
    · rw [← bounded_integral_power_and_root]
      exact Algebra.subset_adjoin ⟨.inr (.inl ()), rfl⟩
    · exact Algebra.subset_adjoin ⟨.inl a, rfl⟩
    · exact div_scalar_stays_in_subalgebra quadratic_form_real_part_nonnegativity (Algebra.subset_adjoin ⟨.inr (.inr (.inl o)), rfl⟩)
  have hRA : adjoin_subalgebra_from_range g M ≤ A := Algebra.adjoin_le (Set.range_subset_iff.mpr h_algebra_map_mem)
  have h_z_in_analytic : ∀ i, z i ∈ A := fun i => by
    rw [h_z_eq_sum_fr i]
    exact Subalgebra.sum_mem _ fun d _ =>
      div_scalar_stays_in_subalgebra (hm0 i d) (Algebra.subset_adjoin ⟨.inr (.inr (.inr (i, d))), rfl⟩)
  have integral_in_a : ∀ x ∈ subfield_closure_from_range g M, IsIntegral (adjoin_subalgebra_from_range g M) x → x ∈ A := by
    intro x hx hi
    have h := h_deformation x hx hi
    clear hx hi
    induction h using Submodule.span_induction with
    | mem x hx' =>
      obtain ⟨i, rfl⟩ := hx'
      exact h_z_in_analytic i
    | zero => exact zero_mem _
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | smul a _ _ h =>
      rw [Subalgebra.smul_def]
      exact mul_mem (hRA a.2) h
  have h_cyclotomic_le_a : cyclotomic_subalgebra_image g M ≤ A := by
    intro x hx
    have h := hF g M cone_satisfaction_2 x (subalgebra_subset_subfield g M hx)
    have hr : (Set.range fun o => global_target_map g M (.inl o)) = (fraction_ring_lift_to_target g) '' Set.range (algebra_map_option_sum g M) := by
      ext t
      constructor
      · rintro ⟨o, rfl⟩
        exact ⟨_, ⟨o, rfl⟩, option_sum_eval_inl o⟩
      · rintro ⟨_, ⟨o, rfl⟩, rfl⟩
        exact ⟨o, (option_sum_eval_inl o).symm⟩
    rw [hr, ← RingHom.map_field_closure] at h
    obtain ⟨x', hx', hxx⟩ := Subfield.mem_map.mp h
    rw [(fraction_ring_lift_to_target g).injective hxx] at hx'
    exact integral_in_a x hx' (integral_over_smaller_subalgebra (fun a ha => subalgebra_elements_integral_algebraic_independence_bounding (h_eval_zero_18 ha))
      (integral_over_adjoin_simultaneous_vanishing_lift hfin hx))
  have gen_is_integral : ∀ l, IsIntegral (adjoin_subalgebra_from_range g M) (gen l) := by
    rintro (_ | o | ⟨i, d⟩)
    · change IsIntegral _ (algebraMap ℂ (fraction_ring_of_integral_domain g) (root_of_unity_exponential M))
      rw [bounded_integral_power_and_root]
      exact subalgebra_elements_integral_algebraic_independence_bounding (Algebra.subset_adjoin ⟨none, rfl⟩)
    · exact subalgebra_elements_integral_algebraic_independence_bounding (mul_mem (natCast_mem _ n) (Algebra.subset_adjoin ⟨some (.inr o), rfl⟩))
    · exact (subalgebra_elements_integral_algebraic_independence_bounding (natCast_mem _ _)).mul (fr_is_integral i d)
  have hAF : ∀ a ∈ A, a ∈ subfield_closure_from_range g M := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      rcases l with a | l
      exacts [Subfield.subset_closure ⟨some (.inl a), rfl⟩, h_gen_in_closure l]
    | algebraMap r =>
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ r
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  have hAI : ∀ a ∈ A, IsIntegral (adjoin_subalgebra_from_range g M) a := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      rcases l with a | l
      exacts [subalgebra_elements_integral_algebraic_independence_bounding (Algebra.subset_adjoin ⟨some (.inl a), rfl⟩), gen_is_integral l]
    | algebraMap r => exact subalgebra_elements_integral_algebraic_independence_bounding (Subalgebra.algebraMap_mem _ r)
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | mul _ _ _ _ h1 h2 => exact h1.mul h2
  have hnormal : IsIntegrallyClosed A := by
    rw [isIntegrallyClosed_iff (FractionRing A)]
    intro x hx
    let phi : FractionRing A →+* fraction_ring_of_integral_domain g :=
      IsFractionRing.lift (g := algebraMap A (fraction_ring_of_integral_domain g)) Subtype.val_injective
    have hφ : ∀ a : A, phi (algebraMap A (FractionRing A) a) = a := fun a => IsFractionRing.lift_algebraMap _ _
    have hcomp : phi.comp (algebraMap A (FractionRing A)) = algebraMap A (fraction_ring_of_integral_domain g) := RingHom.ext hφ
    have hxA : IsIntegral A (phi x) := by
      obtain ⟨p, pm_intertwining_2, hp⟩ := hx
      refine ⟨p, pm_intertwining_2, ?_⟩
      have h := congrArg phi hp
      rwa [Polynomial.hom_eval₂, hcomp, map_zero] at h
    have hxF : phi x ∈ subfield_closure_from_range g M := by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
      rw [map_div₀, hφ, hφ]
      exact div_mem (hAF _ a.2) (hAF _ b.2)
    refine ⟨⟨phi x, integral_in_a _ hxF (integral_over_smaller_subalgebra hAI hxA)⟩, phi.injective ?_⟩
    rw [hφ]
  refine ⟨{
    η := Unit ⊕ ((Frame g M ⊕ (Fin g → derivation_rank_kernel_structure g M)) ⊕ (Fin (G s) × Fin K))
    h_instance_2 := inferInstance
    h_three_le_two_pow := inferInstance
    wt := wt
    gen := gen
    root := .inl ()
    root_of_unity_bounded_cover := rfl
    wt_root_zero := rfl
    wt_d_integral := integral_element
    gen_in_closure := fun l => h_subfield_closure_subset _ (h_gen_in_closure l)
    integral := fun l => (w_monic_poly_exists l).imp fun _ h => ⟨h.1, h.2.2⟩
    adjoin_bound := h_cyclotomic_le_a
    normal := hnormal }, ?_⟩
  refine ⟨hs.trans (hsG 12), ⟨τ, hτ, y, hy, witness_6.trans (hsG 12), ?_, ?_⟩, ?_, ?_, ?_⟩
  ·
    have hX : 1000 ≤ G^[6] s := (hG.thousand_le_double_iterate s).trans (hle (by norm_num))
    have hGK : G s * K ≤ G^[6] s := hG.valuation_mul_mono (i := 5) (hle (i := 1) (j := 5) (by norm_num)) hK
    have h5 : s ≤ G^[6] s := hsG 6
    have h_idempotent_eq : G^[6] s * G^[6] s ≤ G^[12] s := (hG.valuation_mul_mono le_rfl le_rfl).trans (hle (by norm_num))
    have mul_le_mul_right_5 : 5 * G^[6] s ≤ G^[6] s * G^[6] s := Nat.mul_le_mul_right _ (by omega)
    simp only [structure_weighted_generators.witt_eval2_map_commute, card_sum, card_prod, card_fin, card_unit] at card_frame_bound card_kernel_le_s h_bound_property ⊢
    linarith
  · rintro ((a | (_ | o | ⟨i, d⟩)) | l)
    · exact approx_bound_monotone_degree (h_bounded_dependence_2 (some (.inl a))) (hsG 12)
    · change bounded_dependence_with_constant _ E.y (ψ (algebraMap ℂ (fraction_ring_of_integral_domain g) (root_of_unity_exponential M)))
      rw [bounded_integral_power_and_root]
      exact approx_bound_monotone_degree (h_bounded_dependence_2 none) (hsG 12)
    · change bounded_dependence_with_constant _ E.y (ψ ((n : fraction_ring_of_integral_domain g) * algebra_map_sum_inl o))
      rw [map_mul, map_natCast]
      exact approx_bound_monotone_degree (integrality_scaled_by_nat hG h_extra_40 E (approx_bound_monotone_degree (h_bounded_dependence_2 (some (.inr o))) (hsG 4)) hnle)
        ((hG.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 2 le_rfl).trans (hle (by norm_num)))
    · change bounded_dependence_with_constant _ E.y (ψ ((m i d : fraction_ring_of_integral_domain g) * fr i d))
      rw [map_mul, map_natCast]
      exact approx_bound_monotone_degree (integrality_scaled_by_nat hG h_extra_40 E (approx_bound_monotone_degree (bounded_dependence_psi i d) (hG.iterate_G_ge_b 3 K))
        (remainder_bound i d)) (((hG.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 2 (le_refl (G^[3] K))).trans (hG.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 5 hK)).trans
          (hle (by norm_num)))
    · exact approx_bound_monotone_degree (hsize l) (hsG 12)
  · rintro (_ | (f | E') | ⟨i, d⟩)
    · exact Nat.zero_le _
    · change dimension_formula_g g ≤ _
      have hg : g ≤ s := by omega
      have h1 : dimension_formula_g g ≤ (s + 2) * (s + 2) := by
        have := Nat.div_le_self (g * (g + 1)) 2
        simp only [dimension_formula_g]
        nlinarith
      exact h1.trans ((hG.valuation_mul_mono (i := 1) (hG.g_lower_bound_linear s) (hG.g_lower_bound_linear s)).trans (hle (by norm_num)))
    · change g + 2 ≤ _
      exact (by omega : g + 2 ≤ s + 2).trans ((hG.g_lower_bound_linear s).trans (hle (by norm_num : 1 ≤ 12)))
    · exact d.2.le.trans (hK.trans (hle (by norm_num)))
  · intro l
    obtain ⟨q', h1, h2, h3⟩ := w_monic_poly_exists l
    refine ⟨q', h1, h2, RingHom.mem_ker.2 ?_⟩
    rw [aeval_eval2_commute_simultaneous_vanishing_lift]
    exact h3
  · exact ⟨n, quadratic_form_real_part_nonnegativity, hnle.trans (hle (by norm_num)), fun f => ⟨.inr (.inl (.inl f)), rfl⟩,
      fun E' => ⟨.inr (.inl (.inr E')), rfl⟩⟩

end bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
