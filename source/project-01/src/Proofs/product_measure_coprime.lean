module

public import Proofs.perturbation_independence

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace entropy_decomposition_determinant.measure_minkowski_constructions.transport_measure_bounds
open probabilistic_independence_bounds (valuation_subring_not_mem_iff coeff_in_W_of_sum_mem)

theorem product_measure_construction_transport_measure_bounds {π : Type} [Fintype π] [DecidableEq π] (q : π → ℕ) [∀ p, NeZero (q p)] (hq : ∀ p, 2 ≤ q p)
    (idx : π ↪ ℕ) : proper_analytic_action_data fun ω p => coeff_in_W_of_sum_mem (q p) (idx p) ω := by
  have h₁ : ∀ p, proper_analytic_action_data (coeff_in_W_of_sum_mem (q p) (idx p)) := fun p =>
    (probabilistic_independence_bounds.indep_pi_family_iff.1 (probabilistic_independence_bounds.well_behaved_via_embedding (hq p) (σ := Unit) ⟨fun _ => idx p, fun _ _ _ => rfl⟩)).1 ()
  refine probabilistic_independence_bounds.indep_pi_family_iff.2 ⟨h₁, fun p => (h₁ p).1, fun c => ?_⟩
  have hinj : Function.Injective fun p => valuation_subring_not_mem_iff (q p) (idx p) := fun p p' h => idx.injective (congrArg Prod.snd h)
  have hind : iIndepFun (fun (n : pair_index_type_entropy_decomposition_determinant) (ω : product_finite_type) => ω n) homogeneous_prime_annihilator :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h := (hind.precomp hinj).measure_inter_preimage_eq_mul Finset.univ
    (sets := fun p => {a | ((a : ℕ) : ZMod (q p)) = c p}) fun _ _ => MeasurableSet.of_discrete
  simp only [probability_x, measureReal_def, ← ENNReal.toReal_prod]
  refine congrArg ENNReal.toReal (Eq.trans (congrArg homogeneous_prime_annihilator ?_) h)
  ext ω
  simp [coeff_in_W_of_sum_mem]

theorem zmod_val_measure_pi {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {E : product_finite_type → ∀ α, ZMod (q α)} (h : proper_analytic_action_data E) :
    homogeneous_prime_annihilator.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun α => uniform_on_integer_interval (q α) := by
  have := fun α => uniform_on_integer_interval_is_probability (u := q α) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_2 l) MeasurableSet.of_discrete]
  have hc : ∀ α, (Set.Ico (0 : ℤ) (q α)).ncard = q α := fun α => by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset]
    simp
  simp only [← measureReal_def, uniform_on_singleton_measure_measure_minkowski_constructions_2 (Set.finite_Ico _ _), hc]
  by_cases opaque_X_property_from_group_data : ∀ α, c α ∈ Set.Ico (0 : ℤ) (q α)
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod (q α))} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (opaque_X_property_from_group_data α).1 (opaque_X_property_from_group_data α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [opaque_X_property_from_group_data]
  · obtain ⟨α, hα⟩ := not_forall.1 opaque_X_property_from_group_data
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]

variable {κ σ ι : Type} [Fintype κ] [Fintype σ] [DecidableEq ι] (main_existence_theorem_homogeneous_approximation_4 : σ → ι) (c : κ → ι) {Q : κ → ℕ}

theorem exists_tate_curve_reduced (hQ : ∀ b, 2 ≤ Q b) (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ F : product_finite_type → σ → ℤ, Loc F ∧ (homogeneous_prime_annihilator.map F = Measure.pi fun α => uniform_on_integer_interval (∏ b with c b = main_existence_theorem_homogeneous_approximation_4 α, Q b : ℕ)) ∧
      ∀ b α, main_existence_theorem_homogeneous_approximation_4 α = c b → ∀ ω ω' : product_finite_type, ω (valuation_subring_not_mem_iff (Q b) (idx (b, α))) = ω' (valuation_subring_not_mem_iff (Q b) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b] := by
  classical
  have e : ∀ α, ∏ b with c b = main_existence_theorem_homogeneous_approximation_4 α, Q b = ∏ b : {b // c b = main_existence_theorem_homogeneous_approximation_4 α}, Q b := fun α =>
    Finset.prod_subtype _ (by simp) _
  simp only [e]
  have : ∀ b, NeZero (Q b) := fun b => ⟨by have := hQ b; omega⟩
  have : ∀ α, NeZero (∏ b : {b // c b = main_existence_theorem_homogeneous_approximation_4 α}, Q b) := fun α => ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let polynomial_root_encard_bound := fun α => ZMod.prodEquivPi (fun b : {b // c b = main_existence_theorem_homogeneous_approximation_4 α} => Q b) fun b b' h => hc (Subtype.coe_ne_coe.2 h)
  let comap_finite_index : (Σ α, {b // c b = main_existence_theorem_homogeneous_approximation_4 α}) ↪ ℕ := ⟨fun p => idx (p.2, p.1), by
    rintro ⟨α, b, hb⟩ ⟨α', b', hb'⟩ h
    obtain ⟨rfl, rfl⟩ : b = b' ∧ α = α' := Prod.ext_iff.1 (idx.injective h)
    rfl⟩
  have hE := (product_measure_construction_transport_measure_bounds (fun p : Σ α, {b // c b = main_existence_theorem_homogeneous_approximation_4 α} => Q p.2) (fun p => hQ _) comap_finite_index).comp (probabilistic_independence_bounds.equiv_preserves_independence_probabilistic_independence_bounds
    ((Equiv.piCurry fun α (b : {b // c b = main_existence_theorem_homogeneous_approximation_4 α}) => ZMod (Q b)).trans
      (Equiv.piCongrRight fun α => (polynomial_root_encard_bound α).symm.toEquiv)))
  refine ⟨_, hE.1.comp fun x α => ((x α).val : ℤ), zmod_val_measure_pi hE, fun b α hb ω ω' h => ?_⟩
  have zmod_val_cast_eq : ∀ x, (((ZMod.val x : ℕ) : ℤ) : ZMod (Q b)) = polynomial_root_encard_bound α x ⟨b, hb.symm⟩ := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ((ZMod.prodEquivPi_apply (fun b : {b // c b = main_existence_theorem_homogeneous_approximation_4 α} => Q b) _ x ⟨b, hb.symm⟩).trans
      (ZMod.castHom_apply _)).symm
  have key : ∀ ω : product_finite_type, ((((polynomial_root_encard_bound α).symm fun b => coeff_in_W_of_sum_mem (Q b) (idx (b, α)) ω).val : ℤ) : ZMod (Q b)) =
      coeff_in_W_of_sum_mem (Q b) (idx (b, α)) ω := fun ω => by
    have := congrFun ((polynomial_root_encard_bound α).apply_symm_apply fun b => coeff_in_W_of_sum_mem (Q b) (idx (b, α)) ω) ⟨b, hb.symm⟩
    exact (zmod_val_cast_eq _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [coeff_in_W_of_sum_mem, h]

theorem elim_2 {Z : σ → product_finite_type → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b, 2 ≤ Q b)
    (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ g : exists_renaming_subgroup, ∀ b α, main_existence_theorem_homogeneous_approximation_4 α = c b → ∀ h : exists_renaming_subgroup,
      (∀ ω, (g⁻¹ * h * g : exists_renaming_subgroup).1 ω (valuation_subring_not_mem_iff (Q b) (idx (b, α))) = ω (valuation_subring_not_mem_iff (Q b) (idx (b, α)))) →
      homogeneous_prime_annihilator.real {ω | ¬ Z α ω ≡ loc_rename h (Z α) ω [ZMOD Q b]} ≤
        2 * commute_with_ring_hom (homogeneous_prime_annihilator.map fun ω α => Z α ω % (∏ b with c b = main_existence_theorem_homogeneous_approximation_4 α, Q b : ℕ))
          (Measure.pi fun α => uniform_on_integer_interval (∏ b with c b = main_existence_theorem_homogeneous_approximation_4 α, Q b : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := exists_tate_curve_reduced main_existence_theorem_homogeneous_approximation_4 c hQ hc idx
  have zmod_q_independence : Loc fun ω α => Z α ω % (∏ b with c b = main_existence_theorem_homogeneous_approximation_4 α, Q b : ℕ) :=
    (probabilistic_independence_bounds.Loc.Sub_prod l).comp fun x α => x α % (∏ b with c b = main_existence_theorem_homogeneous_approximation_4 α, Q b : ℕ)
  obtain ⟨g, hg⟩ := exists_approximating_function lF zmod_q_independence
  rw [hF, total_variation_symm] at hg
  refine ⟨g, fun b α hb h hh => ?_⟩
  set option_condition : product_finite_type → Prop := fun ω => loc_rename g F ω ≠ fun α => Z α ω % (∏ b with c b = main_existence_theorem_homogeneous_approximation_4 α, Q b : ℕ) with ht_result
  have h_loc_option : Loc option_condition := ((lF.loc_rename g).computable_pair_computable_function_closure_5_2 zmod_q_independence).comp fun v => v.1 ≠ v.2
  have cone_satisfaction_2 : ∀ ω, ¬ option_condition ω → F (g.1.symm ω) α ≡ Z α ω [ZMOD Q b] := fun ω hω => by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    refine (Int.mod_modEq _ _).of_dvd (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ ?_))
    simp [hb]
  have hsub : {ω | ¬ Z α ω ≡ loc_rename h (Z α) ω [ZMOD Q b]} ⊆ {ω | option_condition ω} ∪ {ω | loc_rename h option_condition ω} := fun ω hω => by
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    refine hω ((cone_satisfaction_2 ω h₁).symm.trans ((hres b α hb _ _ ?_).trans (cone_satisfaction_2 _ h₂)))
    rw [← hh (g.1.symm (h.1.symm ω))]
    simp [Equiv.Perm.inv_def]
  have homogeneous_component_preserved_under_move : homogeneous_prime_annihilator.real {ω | loc_rename h option_condition ω} = homogeneous_prime_annihilator.real {ω | option_condition ω} := probabilistic_independence_bounds.measure_invariant_under_reindexing h h_loc_option
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [homogeneous_component_preserved_under_move, two_mul]
  exact add_le_add hg hg

end entropy_decomposition_determinant.measure_minkowski_constructions.transport_measure_bounds
