import Mathlib
import Proofs.alg_indep_transcendence
import Proofs.transcendence_degree_2
import Proofs.eisenstein_lattice_quotient

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace weierstrass_height_lattice.germ_transcendence_degree

open Filter Topology abc_analytic_foundation elliptic_torsion_conjecture
open ideal_geometry_conjectures.Z (hyp)
open roth_type_height_bounds (specialized_dimension succ_from_bound germ_transcendence_degree_roth_type_height_bounds bound_sum_involving_T6 mackey_prime_characteristic)

noncomputable section

theorem transcendence_degree_eq_range {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    ((specialized_dimension C x : ℕ) : ℕ∞) = ideal_geometry_conjectures.rank_in_subset C (Set.range x) :=
  ENat.natCast_toNat (ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne
    ((AlgebraicIndependent.matroid C F).eRk_le_encard _))

theorem adjoin_transcendence_degree_monotone {C F ι κ : Type} [Field C] [Field F] [Algebra C F] [Finite ι] [Finite κ] (c : κ → F)
    (P : ι → F) (h : ∀ l, IsAlgebraic (IntermediateField.adjoin C (Set.range P)) (c l)) : specialized_dimension C c ≤ specialized_dimension C P := by
  have h1 := ideal_geometry_conjectures.S.algebraic_independence_transcendence_degree.alg_indep_result_2_transcendence_degree_algebraic_union C F (Set.range c) (Set.range P) (by rintro _ ⟨l, rfl⟩; exact h l)
  have h2 : ((specialized_dimension C c : ℕ) : ℕ∞) ≤ (specialized_dimension C P : ℕ) := by
    rw [transcendence_degree_eq_range, transcendence_degree_eq_range, ← h1]
    exact (AlgebraicIndependent.matroid C F).eRk_mono Set.subset_union_left
  exact_mod_cast h2

theorem element_in_intermediate_field_is_algebraic_germ_transcendence_degree {C F : Type} [Field C] [Field F] [Algebra C F] {K : IntermediateField C F} {u : F}
    (h : u ∈ K) : IsAlgebraic K u := isAlgebraic_algebraMap (⟨u, h⟩ : K)

theorem adjoin_mem_subfield {C F ι : Type} [Field C] [Field F] [Algebra C F] (P : ι → F) (i : ι) :
    P i ∈ IntermediateField.adjoin C (Set.range P) := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩

theorem germ_eq_iff_eventually_eq_germ_transcendence_degree {F : Type} (f g : ℕ → F) :
    (Germ.ofFun f : ideal_geometry_conjectures.Z.germ_abbrev F) = Germ.ofFun g ↔ ∀ᶠ m in hyp, f m = g m := Germ.coe_eq

theorem germ_zero_iff_eventually_zero {F : Type} [Field F] (f : ℕ → F) :
    (Germ.ofFun f : ideal_geometry_conjectures.Z.germ_abbrev F) = 0 ↔ ∀ᶠ m in hyp, f m = 0 := germ_eq_iff_eventually_eq_germ_transcendence_degree f fun _ => 0

theorem aeval_germ_commutes_germ_transcendence_degree {R F ι : Type} [CommRing R] [Field F] [Algebra R F] [Algebra R (ideal_geometry_conjectures.Z.germ_abbrev F)]
    [Subsingleton (R →+* ideal_geometry_conjectures.Z.germ_abbrev F)] (v : ℕ → ι → F) (G : MvPolynomial ι R) :
    MvPolynomial.aeval (succ_from_bound v) G = Germ.ofFun fun m => MvPolynomial.aeval (v m) G :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext' (f := (MvPolynomial.aeval (succ_from_bound v)).toRingHom)
    (g := (Germ.coeRingHom hyp).comp (Pi.ringHom fun m => (MvPolynomial.aeval (v m)).toRingHom))
    (Subsingleton.elim _ _) fun i => (MvPolynomial.aeval_X _ _).trans
      (congrArg Germ.ofFun (funext fun m => (MvPolynomial.aeval_X (v m) i).symm))) G

theorem transcendence_degree_germ_monotone {F F' ι : Type} [Field F] [Field F'] [CharZero F] [CharZero F'] [Fintype ι]
    (v : ℕ → ι → F) (w : ℕ → ι → F') (h : ∀ G : MvPolynomial ι ℚ,
      (∀ᶠ m in hyp, MvPolynomial.aeval (v m) G = 0) → ∀ᶠ m in hyp, MvPolynomial.aeval (w m) G = 0) :
    specialized_dimension ℚ (succ_from_bound w) ≤ specialized_dimension ℚ (succ_from_bound v) :=
  roth_type_height_bounds.matrix_bound_from_data.weierstrass_prelim_decomposition_holds.1 ℚ _ _ ι _ _ fun G hG => by
    rw [aeval_germ_commutes_germ_transcendence_degree, germ_zero_iff_eventually_zero] at hG ⊢
    exact h G hG

theorem transcendence_degree_germ_field_hom {F F' ι : Type} [Field F] [Field F'] [CharZero F] [CharZero F'] [Fintype ι]
    (v : ℕ → ι → F) (w : ℕ → ι → F') (φ : ℕ → F →+* F') (h : ∀ᶠ m in hyp, ∀ i, w m i = φ m (v m i)) :
    specialized_dimension ℚ (succ_from_bound w) = specialized_dimension ℚ (succ_from_bound v) := by
  have h1 : ∀ᶠ m in hyp, ∀ G : MvPolynomial ι ℚ,
      MvPolynomial.aeval (w m) G = φ m (MvPolynomial.aeval (v m) G) := h.mono fun m hm G => by
    rw [funext hm]; exact (MvPolynomial.comp_aeval_apply (f := v m) (φ m).toRatAlgHom G).symm
  exact le_antisymm (transcendence_degree_germ_monotone v w fun G hG => (hG.and h1).mono fun m hm => by rw [hm.2, hm.1, map_zero])
    (transcendence_degree_germ_monotone w v fun G hG => (hG.and h1).mono fun m hm => (map_eq_zero (φ m)).mp (hm.2 G ▸ hm.1))

theorem transcendence_degree_empty_zero (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (p : Empty → F) : specialized_dimension C p = 0 := by
  simp [specialized_dimension, ideal_geometry_conjectures.rank_in_subset, Set.range_eq_empty]

theorem transcendence_degree_subadditivity_germ_transcendence_degree {C F ι κ : Type} [Field C] [Field F] [CharZero C] [CharZero F] [Algebra C F] [Fintype ι]
    [Fintype κ] (P : ι → F) (c : κ → F) (h1 : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range P)) (c l))
    (h2 : ∀ l, ∃ u : C, algebraMap C F u = c l) : specialized_dimension C P + specialized_dimension ℚ c ≤ specialized_dimension ℚ P := by
  classical
  have h3 : roth_type_height_bounds.power_sum_product_bound (fun l => Pi.single (Sum.inr l) 1) (Sum.elim P c) = c := funext fun l => by
    unfold roth_type_height_bounds.power_sum_product_bound roth_type_height_bounds.extended_model
    rw [Finset.prod_eq_single (Sum.inr l) (fun j _ h => by simp [h]) (by simp)]; simp
  have h4 := roth_type_height_bounds.matrix_bound_from_data.weierstrass_prelim_decomposition_holds.2.2.1 C F (ι ⊕ κ) κ Empty Empty.elim (Sum.elim P c)
    (fun l => Pi.single (Sum.inr l) 1) (fun l => by
      obtain ⟨u, hu⟩ := h2 l
      rw [h3, ← hu]; exact IntermediateField.algebraMap_mem _ _)
  have reduction_coordinate_height_dichotomy : specialized_dimension ℚ (Sum.elim P c) ≤ specialized_dimension ℚ P := adjoin_transcendence_degree_monotone _ _ (Sum.rec (fun i => element_in_intermediate_field_is_algebraic_germ_transcendence_degree (adjoin_mem_subfield P i)) h1)
  have h7 : specialized_dimension C P ≤ specialized_dimension C (Sum.elim Empty.elim (Sum.elim P c)) := adjoin_transcendence_degree_monotone _ _
    fun i => element_in_intermediate_field_is_algebraic_germ_transcendence_degree (adjoin_mem_subfield (Sum.elim Empty.elim (Sum.elim P c)) (Sum.inr (Sum.inl i)))
  rw [h3, transcendence_degree_empty_zero] at h4
  omega

variable {E : period_pair_data} {s : ℕ} {κ : Fin s → ℂ}

theorem periodic_function_preserved (ac : galois_height_theory E κ) (F : Subfield ℂ) (hF : ∀ i, κ i ∈ F) {ι : Type} [Fintype ι] (a : ι → is_real_vector E)
    {P : ι → spectral_decomposition_core E} (hP : ∀ i, both_parts_in_set F (P i)) : both_parts_in_set F (bounded_finite_sum a P) :=
  Finset.sum_induction _ (both_parts_in_set F) (fun u v hu ratio_le_sum_cross => ((ac.2.2.1 F hF u v 0).2.1 hu).2 ratio_le_sum_cross)
    (ac.2.2.1 F hF 0 0 0).1 fun i _ => ((ac.2.2.1 F hF (P i) 0 (a i)).2.1 (hP i)).1

theorem alg_equiv_fixes_base_embedding (σ : germ_at_zero κ) (i : Fin s) : σ.toAlgHom.toRingHom (κ i) = κ i :=
  σ.commutes ⟨κ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

theorem alg_equiv_commutes_with_coefficient_map (ac : galois_height_theory E κ) (σ : germ_at_zero κ) {ι : Type} (P : ι → spectral_decomposition_core E) (i : ι ⊕ ι) :
    co (apply_endo_to_family σ P) i = σ.toAlgHom.toRingHom (co P i) := by
  rcases i with i | i
  exacts [(ac.1 _ (alg_equiv_fixes_base_embedding σ) (P i) 0 0).2.1, (ac.1 _ (alg_equiv_fixes_base_embedding σ) (P i) 0 0).2.2.1]

theorem linear_map_single_eval {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → spectral_decomposition_core E) (i : ι) :
    bounded_finite_sum (Pi.single i 1) P = P i := by
  unfold bounded_finite_sum
  rw [Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp), Pi.single_eq_same, one_smul]

theorem linear_map_quotient_sum {ι : Type} [Fintype ι] (a : ι → is_real_vector E) (z : ι → ℂ) :
    bounded_finite_sum a (fun i => (Submodule.Quotient.mk (z i) : spectral_decomposition_core E)) = Submodule.Quotient.mk (∑ i, (a i : ℂ) * z i) :=
  (map_sum (lattice_submodule E).mkQ (fun i => a i • z i) Finset.univ).symm

theorem volume_monotone {n : ℕ} {A B : Submodule (is_real_vector E) (Fin n → is_real_vector E)} (box_scalar_multiple : etale_lifting E) (h : A ≤ B) : finrank_submodule_x A ≤ finrank_submodule_x B :=
  (box_scalar_multiple.1 (Fin n) B A).2.2.2.2.1 fun a ha => ⟨1, one_ne_zero, by rw [one_smul]; exact h ha⟩

theorem base_implies_property_germ_transcendence_degree : ∀ E {s} (κ : Fin s → ℂ), Base E κ → int_2x2_matrix E κ → conjecture_eventual_rank_bound E → small_height_null_vector E κ := by
  rintro E s κ bs rho_inv_mul_eq_one wz n P0 corollary_Q ⟨σ, η, hG, hO⟩
  have hb := (rho_inv_mul_eq_one.1 n P0 corollary_Q).1 σ
  have t1 : degree_of_polynomial_sequence_over_rationals η ≤ degree_of_polynomial_sequence_over_rationals fun m => apply_endo_to_family (σ m) (P0 m) := (transcendence_degree_germ_monotone _ _ hG).trans (transcendence_degree_germ_field_hom (fun m => co (P0 m))
    (fun m => co (apply_endo_to_family (σ m) (P0 m))) (fun m => (σ m).toAlgHom.toRingHom)
    (.of_forall fun m => alg_equiv_commutes_with_coefficient_map bs.act (σ m) (P0 m))).ge
  obtain ⟨P, hP⟩ : ∃ P, P = fun m => apply_endo_to_family (σ m) (P0 m) := ⟨_, rfl⟩
  replace hO : ∀ᶠ m in hyp, transcendence_measure_condition (P m) (η m) := by rw [hP]; exact hO
  rw [← hP] at hb t1
  obtain ⟨b, hi, hs, -⟩ := (bs.box_scalar_multiple.1 (Fin n) (eventually_algebraic_module η) ⊥).2.1
  obtain ⟨-, h1, -, h2⟩ := (bs.act.2.2.2.1 (Fin n)).2 η
  have t2 : degree_of_polynomial_sequence_over_rationals (fun m => family_weighted_sums b (η m)) = degree_of_polynomial_sequence_over_rationals fun m => family_weighted_sums b (P m) :=
    transcendence_degree_germ_field_hom _ _ (fun _ => RingHom.id ℂ) ((h2.and hO).mono fun m hm =>
      congrFun (congrArg co (funext fun l => hm.2.2.2 _ (hm.1 (hs l)))))
  have bound_on_bind_one_pow_height_bound_parameters : germ_transcendence_degree_roth_type_height_bounds algebraic_closure_Q_galois_stabilizer_arithmetic (fun m => co (η m)) + degree_of_polynomial_sequence_over_rationals (fun m => family_weighted_sums b (η m)) ≤ degree_of_polynomial_sequence_over_rationals η := by
    let _ := roth_type_height_bounds.germ_algebra_roth_type_height_bounds algebraic_closure_Q_galois_stabilizer_arithmetic ℂ
    refine transcendence_degree_subadditivity_germ_transcendence_degree (C := ideal_geometry_conjectures.Z.germ_abbrev algebraic_closure_Q_galois_stabilizer_arithmetic) _ _ (fun l => ?_) fun l => ?_
    · obtain ⟨θ, hat, h3, h4⟩ := bs.hat
      let F := (algebraicClosure (IntermediateField.adjoin ℚ (Set.range (succ_from_bound fun m => co (η m))))
        (ideal_geometry_conjectures.Z.germ_abbrev ℂ)).toSubfield.map θ.toRingHom
      have h5 : ∀ l, both_parts_in_set F (hat fun m => bounded_finite_sum (b l) (η m)) := fun l => by
        have reduction_coordinate_height_dichotomy := periodic_function_preserved bs.act F (fun i => ⟨ideal_geometry_conjectures.Z.complex_germ_coe (κ i), mem_algebraicClosure_iff.2
          (((bs.sum_lo_sq_times.1 i).algHom ideal_geometry_conjectures.Z.complex_germ_coe.toRatAlgHom).tower_top _), h3 _ (bs.sum_lo_sq_times.1 i)⟩) (b l)
          (P := fun i => hat fun m => η m i) fun i =>
          ⟨⟨_, mem_algebraicClosure_iff.2 (element_in_intermediate_field_is_algebraic_germ_transcendence_degree (adjoin_mem_subfield _ (Sum.inl i))), (h4 _).2.1.symm⟩,
            ⟨_, mem_algebraicClosure_iff.2 (element_in_intermediate_field_is_algebraic_germ_transcendence_degree (adjoin_mem_subfield _ (Sum.inr i))), (h4 _).2.2.symm⟩⟩
        simp only [bounded_finite_sum, ← map_smul, ← map_sum] at reduction_coordinate_height_dichotomy
        rwa [show (fun m => bounded_finite_sum (b l) (η m)) = ∑ i, b l i • fun m => η m i from
          funext fun m => by rw [Finset.sum_apply]; rfl]
      rcases l with l | l
      · obtain ⟨u, hu, e⟩ := (h5 l).1
        obtain rfl := θ.injective (e.trans (h4 _).2.1)
        exact mem_algebraicClosure_iff.1 hu
      · obtain ⟨u, hu, e⟩ := (h5 l).2
        obtain rfl := θ.injective (e.trans (h4 _).2.2)
        exact mem_algebraicClosure_iff.1 hu
    · have h3 : ∀ᶠ m in hyp, ∃ u : algebraic_closure_Q_galois_stabilizer_arithmetic, algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ℂ u = co (family_weighted_sums b (η m)) l := by
        rcases l with l | l
        · exact ((h1 _).1 (hs l)).mono fun m hm => ⟨⟨_, mem_algebraicClosure_iff.2 hm.1⟩, rfl⟩
        · exact ((h1 _).1 (hs l)).mono fun m hm => ⟨⟨_, mem_algebraicClosure_iff.2 hm.2⟩, rfl⟩
      obtain ⟨u, hu⟩ := h3.choice
      exact ⟨Germ.ofFun u, (germ_eq_iff_eventually_eq_germ_transcendence_degree _ _).mpr hu⟩
  have height_decrease_and_nor_bound_conclusion : finrank_submodule_x (eventually_algebraic_module η) < n := (h2.and hO).exists.elim fun m hm => (volume_monotone bs.box_scalar_multiple hm.1).trans_lt hm.2.1
  obtain ⟨m, ⟨⟨e2, phi_preserves_sum_condition⟩, bounded_rational_projection_from_linear_map⟩, bounded_height_and_index_main_implication⟩ := (((h2.and hO).and (wz _ η)).and (hb.2.2.2 _ b height_decrease_and_nor_bound_conclusion hi)).exists
  have relation_implies_algebraicity_lie_lattice_entry_bounds := (volume_monotone bs.box_scalar_multiple (sup_le_sup_right ((Submodule.span_le.mpr
    (Set.range_subset_iff.mpr hs)).trans e2) (relation_module (P m)))).trans phi_preserves_sum_condition.2.1
  omega

end

end weierstrass_height_lattice.germ_transcendence_degree
