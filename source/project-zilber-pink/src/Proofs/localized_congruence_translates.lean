module

public import Proofs.locally_computable_product_measure

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace entropy_decomposition_determinant.measure_minkowski_constructions.shifted_lattice_and_kernel_approximation
open probabilistic_independence_bounds (trace_JAJA submodule_finite_support_basis)
open transport_measure_bounds

variable {κ σ : Type} [Fintype κ] [Fintype σ] {Q : κ → σ → ℕ}

theorem exists_modular_approximation_equidistribution_zeta_properties (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ F : saturation_set → σ → ℤ, Loc F ∧
      (e7_structure.map F = Measure.pi fun α => uniform_on_integer_interval (∏ b, Q b α : ℕ)) ∧
      ∀ b α, ∀ ω ω' : saturation_set,
        ω (trace_JAJA (Q b α) (idx (b, α))) = ω' (trace_JAJA (Q b α) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b α] := by
  classical
  have : ∀ b α, NeZero (Q b α) := fun b α => ⟨by have := hQ b α; omega⟩
  have : ∀ α, NeZero (∏ b, Q b α) := fun _ =>
    ⟨Finset.prod_ne_zero_iff.2 fun _ _ => NeZero.ne _⟩
  let e : ∀ α, ZMod (∏ b, Q b α) ≃+* ∀ b, ZMod (Q b α) := fun α =>
    ZMod.prodEquivPi _ (hc α)
  let E : saturation_set → ∀ α, ZMod (∏ b, Q b α) := fun ω α =>
    (e α).symm fun b => submodule_finite_support_basis (Q b α) (idx (b, α)) ω
  have hE : proper_analytic_action_data E := probabilistic_independence_bounds.independent_family_measure.equiv_preserves_valid_config
    (exists_local_function_product (π := κ × σ) _ (fun p => hQ p.1 p.2) idx)
    ⟨fun x α => (e α).symm fun b => x (b, α), fun c p => e p.2 (c p.2) p.1,
      fun x => by ext; simp, fun c => funext fun α => (e α).symm_apply_apply (c α)⟩
  refine ⟨fun ω α => ((E ω α).val : ℤ), hE.1.comp fun x α => ((x α).val : ℤ),
    map_equals_product_measure hE, fun b α ω ω' hω => ?_⟩
  have hk : ∀ x : ZMod (∏ b, Q b α), ((x.val : ℤ) : ZMod (Q b α)) = e α x b := fun x => by
    have hd : Q b α ∣ ∏ b, Q b α := Finset.dvd_prod_of_mem _ (Finset.mem_univ b)
    rw [Int.cast_natCast, ZMod.natCast_val, ← ZMod.castHom_apply (h := hd)]
    exact congrArg (· x) (RingHom.ext_zmod _ ((Pi.evalRingHom _ b).comp (e α).toRingHom))
  rw [← ZMod.intCast_eq_intCast_iff, hk, hk]
  simp [E, submodule_finite_support_basis, hω]

theorem euclidean_realization_existence {Z : σ → saturation_set → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ g : exists_renaming_subgroup, ∀ b α, ∀ h : exists_renaming_subgroup,
      (∀ ω, (g⁻¹ * h * g : exists_renaming_subgroup).1 ω (trace_JAJA (Q b α) (idx (b, α))) =
        ω (trace_JAJA (Q b α) (idx (b, α)))) →
      e7_structure.real {ω | ¬ Z α ω ≡ loc_action h (Z α) ω [ZMOD Q b α]} ≤
        2 * trace_sequence (e7_structure.map fun ω α => Z α ω % (∏ b, Q b α : ℕ))
          (Measure.pi fun α => uniform_on_integer_interval (∏ b, Q b α : ℕ)) := by
  classical
  obtain ⟨F, hF, analyticity_hyp_2, hres⟩ := exists_modular_approximation_equidistribution_zeta_properties hQ hc idx
  let vanishing_on_ideal : saturation_set → σ → ℤ := fun ω α => Z α ω % (∏ b, Q b α : ℕ)
  have is_loc_isom : Loc vanishing_on_ideal := by
    choose I hI using l
    exact ⟨Finset.univ.biUnion I, fun x y hxy => funext fun α =>
      congrArg (· % _) (hI α fun i hi => hxy i (by simpa using ⟨α, hi⟩))⟩
  obtain ⟨g, hg⟩ := exists_approximating_function_bounded_by_tv hF is_loc_isom
  refine ⟨g, fun b α h hh => ?_⟩
  let A := {ω | loc_action g F ω ≠ vanishing_on_ideal ω}
  have hA : e7_structure.real A ≤ trace_sequence (e7_structure.map vanishing_on_ideal) (Measure.pi fun α => uniform_on_integer_interval (∏ b, Q b α : ℕ)) := by
    rw [divergence_symmetric, ← analyticity_hyp_2]; exact hg
  have hpre : e7_structure.real (h.1.symm ⁻¹' A) ≤ e7_structure.real A := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    have := Measure.le_map_apply (group_action_measurable h⁻¹).aemeasurable (μ := e7_structure) A
    rwa [measure_invariant_under_group] at this
  have hd : ((Q b α : ℕ) : ℤ) ∣ ((∏ b, Q b α : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ (Finset.mem_univ b))
  have hsub : {ω | ¬ Z α ω ≡ loc_action h (Z α) ω [ZMOD Q b α]} ⊆ A ∪ h.1.symm ⁻¹' A := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, Set.mem_preimage, A, Set.mem_ofPred_eq, not_or, not_not] at hn
    have h1 := congrFun hn.1 α
    have h2 := congrFun hn.2 α
    refine hω (((Int.mod_modEq _ _).symm.of_dvd hd).trans ?_)
    simp only [loc_action, Function.comp_apply, vanishing_on_ideal] at h1 h2 ⊢
    rw [← h1]
    have hn' := hh (g.1.symm (h.1.symm ω))
    simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] at hn'
    exact (hres b α _ _ hn').trans (h2 ▸ (Int.mod_modEq _ _).of_dvd hd)
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

theorem existence_of_good_translates {R : ultrafilter_growth_data} {Z : σ → indexed_integer_family_abbrev} (l : ∀ α i, Loc (Z α i))
    (Q : κ → σ → ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i))
    (hu : R.modular_uniform_product Z fun α i => ∏ b, Q b α i) :
    ∃ H : κ → Set ideal_saturation_main_theorems, ultrafilter_growth_data.simultaneously_diagonalizable H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, R.SubmoduleRelation (Q b α) (Z α) (g • Z α) := by
  classical
  let idx : κ × σ ↪ ℕ := (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  have := fun i => euclidean_realization_existence (Q := fun b α => Q b α i) (fun α => l α i)
  choose! g hg using fun i (hi : _ ∧ _) => this i hi.1 hi.2 idx
  let I : κ → ℕ → Finset pair_index_type_entropy_decomposition_determinant := fun b i =>
    Finset.univ.image fun α => trace_JAJA (Q b α i) (idx (b, α))
  refine ⟨fun b => {h | ∀ i ω, ∀ m ∈ I b i, ((g i)⁻¹ * h i * g i : exists_renaming_subgroup).1 ω m = ω m},
    ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α => ?_⟩
  · simp only [I, Finset.disjoint_left, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    rintro _ ⟨α, rfl⟩ α' he
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd he))).symm
  · refine (hu.small_scalar_mul 2).mono' (.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hQ] with i hi
    exact hg i hi b α (h i) fun ω => hh i ω _ (by simp [I])

end entropy_decomposition_determinant.measure_minkowski_constructions.shifted_lattice_and_kernel_approximation
