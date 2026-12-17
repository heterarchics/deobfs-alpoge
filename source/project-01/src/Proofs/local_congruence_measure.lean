module

public import Proofs.product_measure_coprime

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace entropy_decomposition_determinant.measure_minkowski_constructions.shifted_lattice_and_kernel_approximation
open probabilistic_independence_bounds (valuation_subring_not_mem_iff coeff_in_W_of_sum_mem)
open transport_measure_bounds

variable {κ σ : Type} [Fintype κ] [Fintype σ] {Q : κ → σ → ℕ}

theorem exists_tate_curve_reduced (hQ : ∀ b α, 2 ≤ Q b α) (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α))
    (idx : κ × σ ↪ ℕ) :
    ∃ F : product_finite_type → σ → ℤ, Loc F ∧ (homogeneous_prime_annihilator.map F = Measure.pi fun α => uniform_on_integer_interval (∏ b, Q b α : ℕ)) ∧
      ∀ b α, ∀ ω ω' : product_finite_type, ω (valuation_subring_not_mem_iff (Q b α) (idx (b, α))) = ω' (valuation_subring_not_mem_iff (Q b α) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b α] := by
  classical
  have : ∀ b α, NeZero (Q b α) := fun b α => ⟨by have := hQ b α; omega⟩
  have : ∀ α, NeZero (∏ b, Q b α) := fun α => ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let polynomial_root_encard_bound := fun α => ZMod.prodEquivPi (fun b => Q b α) (hc α)
  let comap_finite_index : (Σ _ : σ, κ) ↪ ℕ := ⟨fun p => idx (p.2, p.1), by
    rintro ⟨α, b⟩ ⟨α', b'⟩ h
    obtain ⟨rfl, rfl⟩ : b = b' ∧ α = α' := Prod.ext_iff.1 (idx.injective h)
    rfl⟩
  have hE := (product_measure_construction_transport_measure_bounds (fun p : Σ _ : σ, κ => Q p.2 p.1) (fun p => hQ _ _) comap_finite_index).comp (probabilistic_independence_bounds.equiv_preserves_independence_probabilistic_independence_bounds
    ((Equiv.piCurry fun α (b : κ) => ZMod (Q b α)).trans (Equiv.piCongrRight fun α => (polynomial_root_encard_bound α).symm.toEquiv)))
  refine ⟨_, hE.1.comp fun x α => ((x α).val : ℤ), zmod_val_measure_pi hE, fun b α ω ω' h => ?_⟩
  have zmod_val_cast_eq : ∀ x, (((ZMod.val x : ℕ) : ℤ) : ZMod (Q b α)) = polynomial_root_encard_bound α x b := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ((ZMod.prodEquivPi_apply (fun b => Q b α) _ x b).trans (ZMod.castHom_apply _)).symm
  have key : ∀ ω : product_finite_type, ((((polynomial_root_encard_bound α).symm fun b => coeff_in_W_of_sum_mem (Q b α) (idx (b, α)) ω).val : ℤ) : ZMod (Q b α)) =
      coeff_in_W_of_sum_mem (Q b α) (idx (b, α)) ω := fun ω => by
    have := congrFun ((polynomial_root_encard_bound α).apply_symm_apply fun b => coeff_in_W_of_sum_mem (Q b α) (idx (b, α)) ω) b
    exact (zmod_val_cast_eq _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [coeff_in_W_of_sum_mem, h]

theorem elim_2 {Z : σ → product_finite_type → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ g : exists_renaming_subgroup, ∀ b α, ∀ h : exists_renaming_subgroup,
      (∀ ω, (g⁻¹ * h * g : exists_renaming_subgroup).1 ω (valuation_subring_not_mem_iff (Q b α) (idx (b, α))) = ω (valuation_subring_not_mem_iff (Q b α) (idx (b, α)))) →
      homogeneous_prime_annihilator.real {ω | ¬ Z α ω ≡ loc_rename h (Z α) ω [ZMOD Q b α]} ≤
        2 * commute_with_ring_hom (homogeneous_prime_annihilator.map fun ω α => Z α ω % (∏ b, Q b α : ℕ)) (Measure.pi fun α => uniform_on_integer_interval (∏ b, Q b α : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := exists_tate_curve_reduced hQ hc idx
  have zmod_q_independence : Loc fun ω α => Z α ω % (∏ b, Q b α : ℕ) := (probabilistic_independence_bounds.Loc.Sub_prod l).comp fun x α => x α % (∏ b, Q b α : ℕ)
  obtain ⟨g, hg⟩ := exists_approximating_function lF zmod_q_independence
  rw [hF, total_variation_symm] at hg
  refine ⟨g, fun b α h hh => ?_⟩
  set option_condition : product_finite_type → Prop := fun ω => loc_rename g F ω ≠ fun α => Z α ω % (∏ b, Q b α : ℕ) with ht_result
  have h_loc_option : Loc option_condition := ((lF.loc_rename g).computable_pair_computable_function_closure_5_2 zmod_q_independence).comp fun v => v.1 ≠ v.2
  have cone_satisfaction_2 : ∀ ω, ¬ option_condition ω → F (g.1.symm ω) α ≡ Z α ω [ZMOD Q b α] := fun ω hω => by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    exact (Int.mod_modEq _ _).of_dvd
      (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem (fun b => Q b α) (Finset.mem_univ b)))
  have hsub : {ω | ¬ Z α ω ≡ loc_rename h (Z α) ω [ZMOD Q b α]} ⊆ {ω | option_condition ω} ∪ {ω | loc_rename h option_condition ω} := fun ω hω => by
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    refine hω ((cone_satisfaction_2 ω h₁).symm.trans ((hres b α _ _ ?_).trans (cone_satisfaction_2 _ h₂)))
    rw [← hh (g.1.symm (h.1.symm ω))]
    simp [Equiv.Perm.inv_def]
  have homogeneous_component_preserved_under_move : homogeneous_prime_annihilator.real {ω | loc_rename h option_condition ω} = homogeneous_prime_annihilator.real {ω | option_condition ω} := probabilistic_independence_bounds.measure_invariant_under_reindexing h h_loc_option
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [homogeneous_component_preserved_under_move, two_mul]
  exact add_le_add hg hg

theorem filter_congruence_existence {R : ultrafilter_growth_data} {Z : σ → indexed_integer_family_abbrev} (l : ∀ α i, Loc (Z α i)) (Q : κ → σ → ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i))
    (hu : R.modular_uniform_product Z fun α i => ∏ b, Q b α i) :
    ∃ H : κ → Set ideal_saturation_main_theorems, ultrafilter_growth_data.simultaneously_diagonalizable H ∧ ∀ b, ∀ g ∈ H b, ∀ α, R.sub_module_monotone_structure (Q b α) (Z α) (g • Z α) := by
  classical
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset pair_index_type_entropy_decomposition_determinant := fun b i => Finset.univ.image fun α => valuation_subring_not_mem_iff (Q b α i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i)) =>
    elim_2 (Q := fun b α => Q b α i) (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (ultrafilter_growth_data.negligible_vs_inverse_J.fourier_series_smul hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg)
      (hQ.mono fun i hi => ?_)
    exact hg i hi b α (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))

end entropy_decomposition_determinant.measure_minkowski_constructions.shifted_lattice_and_kernel_approximation
