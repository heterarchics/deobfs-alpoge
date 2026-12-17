import Mathlib
import Proofs.alg_indep_transcendence
import Proofs.transcendence_degree_2
import Proofs.eisenstein_lattice_quotient

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace weierstrass_height_lattice.germ_transcendence_degree

open Filter Topology abc_analytic_foundation elliptic_torsion_conjecture
open ideal_geometry_conjectures.Z (hyp)
open roth_type_height_bounds (height_of_evaluation approx_star germ_transcendence_degree_roth_type_height_bounds digit_weighted_with_piecewise_gamma mackey_prime_characteristic)

noncomputable section

theorem transcendence_degree_eq_range {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    ((height_of_evaluation C x : ℕ) : ℕ∞) = ideal_geometry_conjectures.rank_in_subset C (Set.range x) :=
  ENat.natCast_toNat (ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne
    ((AlgebraicIndependent.matroid C F).eRk_le_encard _))

theorem adjoin_transcendence_degree_monotone {C F ι κ : Type} [Field C] [Field F] [Algebra C F] [Finite ι] [Finite κ] (c : κ → F)
    (P : ι → F) (h : ∀ l, IsAlgebraic (IntermediateField.adjoin C (Set.range P)) (c l)) : height_of_evaluation C c ≤ height_of_evaluation C P := by
  have h1 := ideal_geometry_conjectures.S.algebraic_independence_transcendence_degree.alg_indep_result_2_transcendence_degree_algebraic_union C F (Set.range c) (Set.range P) (by rintro _ ⟨l, rfl⟩; exact h l)
  have h2 : ((height_of_evaluation C c : ℕ) : ℕ∞) ≤ (height_of_evaluation C P : ℕ) := by
    rw [transcendence_degree_eq_range, transcendence_degree_eq_range, ← h1]
    exact (AlgebraicIndependent.matroid C F).eRk_mono Set.subset_union_left
  exact_mod_cast h2

theorem element_of_subfield_is_algebraic {C F : Type} [Field C] [Field F] [Algebra C F] {K : IntermediateField C F} {u : F}
    (h : u ∈ K) : IsAlgebraic K u := isAlgebraic_algebraMap (⟨u, h⟩ : K)

theorem eta_in_adjoin_extension {C F ι : Type} [Field C] [Field F] [Algebra C F] (P : ι → F) (i : ι) :
    P i ∈ IntermediateField.adjoin C (Set.range P) := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩

theorem germ_eq_iff_eventually_eq_germ_transcendence_degree {F : Type} (f g : ℕ → F) :
    (Germ.ofFun f : ideal_geometry_conjectures.Z.germ_abbrev F) = Germ.ofFun g ↔ ∀ᶠ m in hyp, f m = g m := Germ.coe_eq

theorem germ_zero_iff_eventually_zero {F : Type} [Field F] (f : ℕ → F) :
    (Germ.ofFun f : ideal_geometry_conjectures.Z.germ_abbrev F) = 0 ↔ ∀ᶠ m in hyp, f m = 0 := germ_eq_iff_eventually_eq_germ_transcendence_degree f fun _ => 0

theorem aeval_germ_commutes_germ_transcendence_degree {R F ι : Type} [CommRing R] [Field F] [Algebra R F] [Algebra R (ideal_geometry_conjectures.Z.germ_abbrev F)]
    [Subsingleton (R →+* ideal_geometry_conjectures.Z.germ_abbrev F)] (v : ℕ → ι → F) (G : MvPolynomial ι R) :
    MvPolynomial.aeval (approx_star v) G = Germ.ofFun fun m => MvPolynomial.aeval (v m) G :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext' (f := (MvPolynomial.aeval (approx_star v)).toRingHom)
    (g := (Germ.coeRingHom hyp).comp (Pi.ringHom fun m => (MvPolynomial.aeval (v m)).toRingHom))
    (Subsingleton.elim _ _) fun i => (MvPolynomial.aeval_X _ _).trans
      (congrArg Germ.ofFun (funext fun m => (MvPolynomial.aeval_X (v m) i).symm))) G

theorem transcendence_degree_germ_monotone {F F' ι : Type} [Field F] [Field F'] [CharZero F] [CharZero F'] [Fintype ι]
    (v : ℕ → ι → F) (w : ℕ → ι → F') (h : ∀ G : MvPolynomial ι ℚ,
      (∀ᶠ m in hyp, MvPolynomial.aeval (v m) G = 0) → ∀ᶠ m in hyp, MvPolynomial.aeval (w m) G = 0) :
    height_of_evaluation ℚ (approx_star w) ≤ height_of_evaluation ℚ (approx_star v) :=
  roth_type_height_bounds.gaussian_sum_period_domain.weierstrass_prelim_decomposition_holds.1 ℚ _ _ ι _ _ fun G hG => by
    rw [aeval_germ_commutes_germ_transcendence_degree, germ_zero_iff_eventually_zero] at hG ⊢
    exact h G hG

theorem transcendence_degree_germ_field_hom {F F' ι : Type} [Field F] [Field F'] [CharZero F] [CharZero F'] [Fintype ι]
    (v : ℕ → ι → F) (w : ℕ → ι → F') (φ : ℕ → F →+* F') (h : ∀ᶠ m in hyp, ∀ i, w m i = φ m (v m i)) :
    height_of_evaluation ℚ (approx_star w) = height_of_evaluation ℚ (approx_star v) := by
  have h1 : ∀ᶠ m in hyp, ∀ G : MvPolynomial ι ℚ,
      MvPolynomial.aeval (w m) G = φ m (MvPolynomial.aeval (v m) G) := h.mono fun m hm G => by
    rw [funext hm]; exact (MvPolynomial.comp_aeval_apply (f := v m) (φ m).toRatAlgHom G).symm
  exact le_antisymm (transcendence_degree_germ_monotone v w fun G hG => (hG.and h1).mono fun m hm => by rw [hm.2, hm.1, map_zero])
    (transcendence_degree_germ_monotone w v fun G hG => (hG.and h1).mono fun m hm => (map_eq_zero (φ m)).mp (hm.2 G ▸ hm.1))

theorem transcendence_degree_empty_zero (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (p : Empty → F) : height_of_evaluation C p = 0 := by
  simp [height_of_evaluation, ideal_geometry_conjectures.rank_in_subset, Set.range_eq_empty]

theorem transcendence_degree_subadditivity_germ_transcendence_degree {C F ι κ : Type} [Field C] [Field F] [CharZero C] [CharZero F] [Algebra C F] [Fintype ι]
    [Fintype κ] (P : ι → F) (c : κ → F) (h1 : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range P)) (c l))
    (h2 : ∀ l, ∃ u : C, algebraMap C F u = c l) : height_of_evaluation C P + height_of_evaluation ℚ c ≤ height_of_evaluation ℚ P := by
  classical
  have h3 : roth_type_height_bounds.nat_poly_bound_growth_bound_predicates (fun l => Pi.single (Sum.inr l) 1) (Sum.elim P c) = c := funext fun l => by
    unfold roth_type_height_bounds.nat_poly_bound_growth_bound_predicates roth_type_height_bounds.basis_product
    rw [Finset.prod_eq_single (Sum.inr l) (fun j _ h => by simp [h]) (by simp)]; simp
  have h4 := roth_type_height_bounds.gaussian_sum_period_domain.weierstrass_prelim_decomposition_holds.2.2.1 C F (ι ⊕ κ) κ Empty Empty.elim (Sum.elim P c)
    (fun l => Pi.single (Sum.inr l) 1) (fun l => by
      obtain ⟨u, hu⟩ := h2 l
      rw [h3, ← hu]; exact IntermediateField.algebraMap_mem _ _)
  have reduction_coordinate_height_dichotomy : height_of_evaluation ℚ (Sum.elim P c) ≤ height_of_evaluation ℚ P := adjoin_transcendence_degree_monotone _ _ (Sum.rec (fun i => element_of_subfield_is_algebraic (eta_in_adjoin_extension P i)) h1)
  have h7 : height_of_evaluation C P ≤ height_of_evaluation C (Sum.elim Empty.elim (Sum.elim P c)) := adjoin_transcendence_degree_monotone _ _
    fun i => element_of_subfield_is_algebraic (eta_in_adjoin_extension (Sum.elim Empty.elim (Sum.elim P c)) (Sum.inr (Sum.inl i)))
  rw [h3, transcendence_degree_empty_zero] at h4
  omega

variable {E : period_pair_data} {s : ℕ} {κ : Fin s → ℂ}

theorem periodic_function_preserved (ac : galois_height_theory E κ) (F : Subfield ℂ) (hF : ∀ i, κ i ∈ F) {ι : Type} [Fintype ι] (a : ι → is_real_vector E)
    {P : ι → spectral_decomposition_core E} (hP : ∀ i, both_parts_in_set F (P i)) : both_parts_in_set F (dot_product a P) :=
  Finset.sum_induction _ (both_parts_in_set F) (fun u v hu boolean_component_weight => ((ac.2.2.1 F hF u v 0).2.1 hu).2 boolean_component_weight)
    (ac.2.2.1 F hF 0 0 0).1 fun i _ => ((ac.2.2.1 F hF (P i) 0 (a i)).2.1 (hP i)).1

theorem alg_equiv_fixes_base_embedding (σ : germ_at_zero κ) (i : Fin s) : σ.toAlgHom.toRingHom (κ i) = κ i :=
  σ.commutes ⟨κ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

theorem alg_equiv_commutes_with_coefficient_map (ac : galois_height_theory E κ) (σ : germ_at_zero κ) {ι : Type} (P : ι → spectral_decomposition_core E) (i : ι ⊕ ι) :
    co (apply_endo_to_family σ P) i = σ.toAlgHom.toRingHom (co P i) := by
  rcases i with i | i
  exacts [(ac.1 _ (alg_equiv_fixes_base_embedding σ) (P i) 0 0).2.1, (ac.1 _ (alg_equiv_fixes_base_embedding σ) (P i) 0 0).2.2.1]

theorem linear_map_single_eval {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → spectral_decomposition_core E) (i : ι) :
    dot_product (Pi.single i 1) P = P i := by
  unfold dot_product
  rw [Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp), Pi.single_eq_same, one_smul]

theorem linear_map_quotient_sum {ι : Type} [Fintype ι] (a : ι → is_real_vector E) (z : ι → ℂ) :
    dot_product a (fun i => (Submodule.Quotient.mk (z i) : spectral_decomposition_core E)) = Submodule.Quotient.mk (∑ i, (a i : ℂ) * z i) :=
  (map_sum (lattice_submodule E).mkQ (fun i => a i • z i) Finset.univ).symm

theorem rank_monotone_in_sub {n : ℕ} {A B : Submodule (is_real_vector E) (Fin n → is_real_vector E)} (k_leq_R_bound : etale_lifting E) (h : A ≤ B) : finrank_submodule_x A ≤ finrank_submodule_x B :=
  (k_leq_R_bound.1 (Fin n) B A).2.2.2.2.1 fun a ha => ⟨1, one_ne_zero, by rw [one_smul]; exact h ha⟩

theorem base_implies_property_germ_transcendence_degree : ∀ E {s} (κ : Fin s → ℂ), Base E κ → int_2x2_matrix E κ → conjecture_eventual_rank_bound E → m_def_11 E κ := by
  rintro E s κ bs double_poly_map wz n P0 corollary_Q ⟨σ, η, hG, hO⟩
  have hb := (double_poly_map.1 n P0 corollary_Q).1 σ
  have t1 : degree_of_polynomial_sequence_over_rationals η ≤ degree_of_polynomial_sequence_over_rationals fun m => apply_endo_to_family (σ m) (P0 m) := (transcendence_degree_germ_monotone _ _ hG).trans (transcendence_degree_germ_field_hom (fun m => co (P0 m))
    (fun m => co (apply_endo_to_family (σ m) (P0 m))) (fun m => (σ m).toAlgHom.toRingHom)
    (.of_forall fun m => alg_equiv_commutes_with_coefficient_map bs.act (σ m) (P0 m))).ge
  obtain ⟨P, hP⟩ : ∃ P, P = fun m => apply_endo_to_family (σ m) (P0 m) := ⟨_, rfl⟩
  replace hO : ∀ᶠ m in hyp, transcendence_measure_condition (P m) (η m) := by rw [hP]; exact hO
  rw [← hP] at hb t1
  obtain ⟨b, hi, hs, -⟩ := (bs.k_leq_R_bound.1 (Fin n) (eventually_algebraic_module η) ⊥).2.1
  obtain ⟨-, h1, -, h2⟩ := (bs.act.2.2.2.1 (Fin n)).2 η
  have t2 : degree_of_polynomial_sequence_over_rationals (fun m => family_weighted_sums b (η m)) = degree_of_polynomial_sequence_over_rationals fun m => family_weighted_sums b (P m) :=
    transcendence_degree_germ_field_hom _ _ (fun _ => RingHom.id ℂ) ((h2.and hO).mono fun m hm =>
      congrFun (congrArg co (funext fun l => hm.2.2.2 _ (hm.1 (hs l)))))
  have sum_bounded_by_next_growth : germ_transcendence_degree_roth_type_height_bounds algebraic_closure_Q_in_C (fun m => co (η m)) + degree_of_polynomial_sequence_over_rationals (fun m => family_weighted_sums b (η m)) ≤ degree_of_polynomial_sequence_over_rationals η := by
    let _ := roth_type_height_bounds.germ_algebra_roth_type_height_bounds algebraic_closure_Q_in_C ℂ
    refine transcendence_degree_subadditivity_germ_transcendence_degree (C := ideal_geometry_conjectures.Z.germ_abbrev algebraic_closure_Q_in_C) _ _ (fun l => ?_) fun l => ?_
    · obtain ⟨θ, hat, h3, h4⟩ := bs.hat
      let F := (algebraicClosure (IntermediateField.adjoin ℚ (Set.range (approx_star fun m => co (η m))))
        (ideal_geometry_conjectures.Z.germ_abbrev ℂ)).toSubfield.map θ.toRingHom
      have h5 : ∀ l, both_parts_in_set F (hat fun m => dot_product (b l) (η m)) := fun l => by
        have reduction_coordinate_height_dichotomy := periodic_function_preserved bs.act F (fun i => ⟨ideal_geometry_conjectures.Z.complex_germ_coe (κ i), mem_algebraicClosure_iff.2
          (((bs.entropy_bound_function.1 i).algHom ideal_geometry_conjectures.Z.complex_germ_coe.toRatAlgHom).tower_top _), h3 _ (bs.entropy_bound_function.1 i)⟩) (b l)
          (P := fun i => hat fun m => η m i) fun i =>
          ⟨⟨_, mem_algebraicClosure_iff.2 (element_of_subfield_is_algebraic (eta_in_adjoin_extension _ (Sum.inl i))), (h4 _).2.1.symm⟩,
            ⟨_, mem_algebraicClosure_iff.2 (element_of_subfield_is_algebraic (eta_in_adjoin_extension _ (Sum.inr i))), (h4 _).2.2.symm⟩⟩
        simp only [dot_product, ← map_smul, ← map_sum] at reduction_coordinate_height_dichotomy
        rwa [show (fun m => dot_product (b l) (η m)) = ∑ i, b l i • fun m => η m i from
          funext fun m => by rw [Finset.sum_apply]; rfl]
      rcases l with l | l
      · obtain ⟨u, hu, e⟩ := (h5 l).1
        obtain rfl := θ.injective (e.trans (h4 _).2.1)
        exact mem_algebraicClosure_iff.1 hu
      · obtain ⟨u, hu, e⟩ := (h5 l).2
        obtain rfl := θ.injective (e.trans (h4 _).2.2)
        exact mem_algebraicClosure_iff.1 hu
    · have h3 : ∀ᶠ m in hyp, ∃ u : algebraic_closure_Q_in_C, algebraMap algebraic_closure_Q_in_C ℂ u = co (family_weighted_sums b (η m)) l := by
        rcases l with l | l
        · exact ((h1 _).1 (hs l)).mono fun m hm => ⟨⟨_, mem_algebraicClosure_iff.2 hm.1⟩, rfl⟩
        · exact ((h1 _).1 (hs l)).mono fun m hm => ⟨⟨_, mem_algebraicClosure_iff.2 hm.2⟩, rfl⟩
      obtain ⟨u, hu⟩ := h3.choice
      exact ⟨Germ.ofFun u, (germ_eq_iff_eventually_eq_germ_transcendence_degree _ _).mpr hu⟩
  have implies_four_properties : finrank_submodule_x (eventually_algebraic_module η) < n := (h2.and hO).exists.elim fun m hm => (rank_monotone_in_sub bs.k_leq_R_bound hm.1).trans_lt hm.2.1
  obtain ⟨m, ⟨⟨e2, g_inverse_lipschitz⟩, eventually_property_c_at_top⟩, bounded_height_and_index_main_implication⟩ := (((h2.and hO).and (wz _ η)).and (hb.2.2.2 _ b implies_four_properties hi)).exists
  have implies_conjunction_of_properties := (rank_monotone_in_sub bs.k_leq_R_bound (sup_le_sup_right ((Submodule.span_le.mpr
    (Set.range_subset_iff.mpr hs)).trans e2) (transfer_structure_linear_algebra_transfer (P m)))).trans g_inverse_lipschitz.2.1
  omega

end

end weierstrass_height_lattice.germ_transcendence_degree
