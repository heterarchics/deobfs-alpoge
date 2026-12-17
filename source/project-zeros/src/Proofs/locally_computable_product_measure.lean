module

public import Proofs.ultrafilter_limit_independence

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace entropy_decomposition_determinant.measure_minkowski_constructions.transport_measure_bounds
open probabilistic_independence_bounds (index_split crt_push_filter)

theorem exists_local_function_product {π : Type} [Fintype π] [DecidableEq π] (q : π → ℕ) [∀ p, NeZero (q p)]
    (hq : ∀ p, 2 ≤ q p) (idx : π ↪ ℕ) : uniform_random_variable fun ω p => crt_push_filter (q p) (idx p) ω := by
  have hlt : ∀ p (x : Fin (class_with_size_at_least_two.size (index_split (q p) (idx p)))), (x : ℕ) < q p := fun p x => by
    have : (x : ℕ) < q p - 2 + 2 := x.isLt
    have := hq p
    omega
  let f : (∀ n : ↥(Finset.univ.image fun p => index_split (q p) (idx p)), Fin (class_with_size_at_least_two.size n.1)) →
      ∀ p, ZMod (q p) := fun x p => (x ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩ : ℕ)
  have hf : f.Injective := fun x y h => funext fun ⟨n, hn⟩ => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hn
    have e := congrFun h p
    simp only [f, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt p _)] at e
    exact Fin.ext e
  refine (probabilistic_independence_bounds.indep_finset_family _).comp (probabilistic_independence_bounds.equiv_is_valid (.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, ?_⟩)))
  simp only [Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_coe_sort]
  rw [Finset.prod_image (g := fun p => index_split (q p) (idx p))
    fun p _ p' _ h => idx.injective (congrArg Prod.snd h)]
  exact Finset.prod_congr rfl fun p _ => Nat.sub_add_cancel (hq p)
theorem map_equals_product_measure {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {E : product_finite_type → ∀ α, ZMod (q α)} (h : uniform_random_variable E) :
    well_typed_assignment.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun α => uniform_on_integer_interval (q α) := by
  have := fun α => uniform_mod_is_probability (u := q α) (by exact_mod_cast NeZero.one_le)
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    Measure.pi_singleton, ENNReal.toReal_prod, ← measureReal_def,
    map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_3 l) MeasurableSet.of_discrete]
  simp only [← measureReal_def, uniform_on_singleton_measure_measure_minkowski_constructions_3 (Set.finite_Ico _ _), Set.ncard_Ico,
    Int.toNat_natCast, sub_zero]
  by_cases opaque_X_property_from_group_data : ∀ α, c α ∈ Set.Ico (0 : ℤ) (q α)
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod (q α))} :=
      Set.ext fun ω => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, funext_iff]
        refine forall_congr' fun α => ⟨fun h' => ?_, fun h' => ?_⟩
        · simp [← h']
        · rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (opaque_X_property_from_group_data α).1 (opaque_X_property_from_group_data α).2]
    rw [e, ← probability_x, h.2]
    simp [opaque_X_property_from_group_data, Fintype.card_pi]
  · obtain ⟨α, hα⟩ := not_forall.1 opaque_X_property_from_group_data
    rw [Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα]), Set.preimage_eq_empty
      (Set.disjoint_singleton_left.2 fun ⟨ω, hω⟩ => hα (by
        rw [← hω]; exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩)),
      measureReal_empty]
variable {κ σ ι : Type} [Fintype κ] [Fintype σ] [DecidableEq ι] (block_diagonal_matrix_house_bound_infrastructure : σ → ι) (c : κ → ι) {Q : κ →
    ℕ}

theorem exists_local_function_crt (hQ : ∀ b, 2 ≤ Q b) (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b'))
    (idx : κ × σ ↪ ℕ) :
    ∃ F : product_finite_type → σ → ℤ, Loc F ∧
      (well_typed_assignment.map F = Measure.pi fun α => uniform_on_integer_interval (∏ b with c b = block_diagonal_matrix_house_bound_infrastructure α, Q b : ℕ)) ∧
      ∀ b α, block_diagonal_matrix_house_bound_infrastructure α = c b → ∀ ω ω' : product_finite_type, ω (index_split (Q b) (idx (b, α))) = ω' (index_split (Q b) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b] := by
  classical
  haveI : ∀ b, NeZero (Q b) := fun b => ⟨by linarith [hQ b]⟩
  let s α : Finset κ := Finset.univ.filter fun b => c b = block_diagonal_matrix_house_bound_infrastructure α
  let e α : ZMod (∏ b ∈ s α, Q b) ≃+* ∀ i : s α, ZMod (Q i) :=
    (ZMod.ringEquivCongr (Finset.prod_coe_sort _ Q).symm).trans
      (ZMod.prodEquivPi (fun i : s α => Q i) fun i j hij => hc fun h => hij (Subtype.ext h))
  haveI : ∀ α, NeZero (∏ b ∈ s α, Q b) := fun _ =>
    ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let f : (∀ p : κ × σ, ZMod (Q p.1)) →+ ∀ α, ZMod (∏ b ∈ s α, Q b) :=
    { toFun x α := (e α).symm fun i => x (i.1, α)
      map_zero' := funext fun α => (e α).symm.map_zero
      map_add' x y := funext fun α => (e α).symm.map_add _ _ }
  have hG := (exists_local_function_product (fun p => Q p.1) (fun p => hQ p.1) idx).comp (probabilistic_independence_bounds.surjective_add_hom_is_measurable f
    fun z => ⟨fun p => if hp : c p.1 = block_diagonal_matrix_house_bound_infrastructure p.2 then e p.2 (z p.2) ⟨p.1, by simp [s, hp]⟩ else 0,
      funext fun α => (e α).symm_apply_eq.2 (funext fun i => by
        simp [(Finset.mem_filter.1 i.2).2])⟩)
  refine ⟨_, hG.1.comp fun y α => ((y α).val : ℤ), map_equals_product_measure hG, fun b α hb ω ω' hω => ?_⟩
  have hmem : b ∈ s α := by simp [s, hb]
  have key ω : (((f (fun p => crt_push_filter (Q p.1) (idx p) ω) α).val : ℤ) : ZMod (Q b)) =
      crt_push_filter (Q b) (idx (b, α)) ω := by
    have := RingHom.congr_fun (Subsingleton.elim ((Pi.evalRingHom (fun i : s α => ZMod (Q i))
      ⟨b, hmem⟩).comp (e α)) (ZMod.castHom (Finset.dvd_prod_of_mem Q hmem) (ZMod (Q b))))
    rw [Int.cast_natCast, ZMod.natCast_val]
    simpa [f] using (this (f (fun p => crt_push_filter (Q p.1) (idx p) ω) α)).symm
  rw [← ZMod.intCast_eq_intCast_iff]
  exact (key ω).trans ((congrArg (fun v : Fin _ => ((v : ℕ) : ZMod (Q b))) hω).trans (key ω').symm)
theorem euclidean_realization_existence {Z : σ → product_finite_type → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b, 2 ≤ Q b)
    (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ g : exists_renaming_subgroup, ∀ b α, block_diagonal_matrix_house_bound_infrastructure α = c b → ∀ h : exists_renaming_subgroup,
      (∀ ω, (g⁻¹ * h * g : exists_renaming_subgroup).1 ω (index_split (Q b) (idx (b, α))) = ω (index_split (Q b) (idx (b, α)))) →
      well_typed_assignment.real {ω | ¬ Z α ω ≡ loc_action h (Z α) ω [ZMOD Q b]} ≤
        2 * total_variation_distance (well_typed_assignment.map fun ω α => Z α ω % (∏ b with c b = block_diagonal_matrix_house_bound_infrastructure α, Q b : ℕ))
          (Measure.pi fun α => uniform_on_integer_interval (∏ b with c b = block_diagonal_matrix_house_bound_infrastructure α, Q b : ℕ)) := by
  classical
  obtain ⟨F, lF, hF, hres⟩ := exists_local_function_crt block_diagonal_matrix_house_bound_infrastructure c hQ hc idx
  have lift_p_exists : Loc fun ω α => Z α ω % (∏ b with c b = block_diagonal_matrix_house_bound_infrastructure α, Q b : ℕ) :=
    (probabilistic_independence_bounds.Loc.iInf_mem_x l).comp fun x α => x α % (∏ b with c b = block_diagonal_matrix_house_bound_infrastructure α, Q b : ℕ)
  obtain ⟨g, hg⟩ := exists_approximating_function_bounded_by_tv lF lift_p_exists
  rw [hF, divergence_symmetric] at hg
  refine ⟨g, fun b α hb h hh => ?_⟩
  let A ω := loc_action g F ω ≠ fun α => Z α ω % (∏ b with c b = block_diagonal_matrix_house_bound_infrastructure α, Q b : ℕ)
  have Z_satisfies_relation ω (hω : ¬ A ω) : Z α ω ≡ F (g.1.symm ω) α [ZMOD Q b] := by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    exact (Int.mod_modEq _ _).symm.of_dvd (Int.natCast_dvd_natCast.2
      (Finset.dvd_prod_of_mem Q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb.symm⟩)))
  have inv ω : F (g.1.symm (h.1.symm ω)) α ≡ F (g.1.symm ω) α [ZMOD Q b] :=
    hres b α hb _ _ (by simpa [Equiv.Perm.inv_def] using (hh (g.1.symm (h.1.symm ω))).symm)
  have e2 : probability_x (loc_action h A) = probability_x A := probabilistic_independence_bounds.prob_action_invariant h (((lF.loc_action g).shifted_pair lift_p_exists).comp fun p => p.1 ≠ p.2)
  calc well_typed_assignment.real {ω | ¬ Z α ω ≡ loc_action h (Z α) ω [ZMOD Q b]}
    _ ≤ well_typed_assignment.real ({ω | A ω} ∪ {ω | loc_action h A ω}) := measureReal_mono fun ω hω => by_contra fun hn =>
        hω ((Z_satisfies_relation ω (not_or.1 hn).1).trans ((inv ω).symm.trans (Z_satisfies_relation _ (not_or.1 hn).2).symm))
    _ ≤ probability_x A + probability_x (loc_action h A) := measureReal_union_le _ _
    _ ≤ _ := by rw [e2]; unfold probability_x; linarith
end entropy_decomposition_determinant.measure_minkowski_constructions.transport_measure_bounds
