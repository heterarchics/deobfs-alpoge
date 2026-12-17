import Proofs.schanuel_height_condition
import Proofs.height_bound_lift_transfer

namespace bounded_height_framework.algebraic_independence_derivations

open MvPolynomial NumberField Height Module V.algebraic_independence_bounding transcendence_height_bounds valuation_transcendence IntermediateField

theorem exists_ring_hom_extending_sequence (dual : computable_polynomial_axioms_and_schanuel.derivations_existence_statement) {L : Type} [Field L] [CharZero L] {M : ℕ} (w : Fin (M + 1) → L)
    (one : w 0 = 1) : ∃ (X : transcendence_data_transcendence_height_bounds_2 M) (ι : X.K →+* L), ι ∘ X.x = w := by
  let x (i) : adjoin ℚ (Set.range w) := ⟨w i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have top : adjoin ℚ (Set.range x) = ⊤ := lift_injective _ (by rw [lift_adjoin, lift_top, ← Set.range_comp]; rfl)
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) (adjoin ℚ (Set.range w)) :=
    isAlgebraic_adjoin_iff_top.1 ⟨fun a => isAlgebraic_algebraMap (⟨a, top.ge trivial⟩ : adjoin ℚ (Set.range x))⟩
  obtain ⟨t, sub, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range x)
  have := ((Set.finite_range x).subset sub).fintype
  choose T hT using fun i : Fin (Fintype.card t) => sub ((Fintype.equivFin t).symm i).2
  have basis : IsTranscendenceBasis ℚ (x ∘ T) := (funext hT : x ∘ T = _).symm ▸ ht.comp_equiv (Fintype.equivFin t).symm
  obtain ⟨D, hD⟩ := (dual _ _ _ basis).1
  exact ⟨⟨_, _, x, T, D, Subtype.ext one, top, basis, hD⟩, algebraMap _ L, rfl⟩

theorem aeval_int_ring_hom_invariant {K L σ : Type} [Field K] [Field L] (ι : K →+* L) (x : σ → K) (P : MvPolynomial σ ℤ) :
    aeval (ι ∘ x) P = 0 ↔ aeval x P = 0 :=
  (comp_aeval_apply x ι.toIntAlgHom P).symm.congr_left.trans (map_eq_zero ι)

theorem lift_growth_property (dual : computable_polynomial_axioms_and_schanuel.derivations_existence_statement) (all : transcendence_degree_implies_schanuel_condition_algebraic_independence_derivations_3_3) {G G₁ G' : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (le : ∀ b, G b ≤ G₁ b)
    (hL : Lift G₁ G') (f_is_additive : size_bound_class.entropy_admissibility G) (reduce_to_single_pivot : dual_extension_main_theorem G G₁) (field : schanuel_height_bound_condition G) : schanuel_height_condition G' := by
  intro g t M N π L _ _ Y F _ _ j y hM hN ht π₀ one above gen
  obtain ⟨s, Z, a, b, morphism_evaluation_at_points, sp, free⟩ := reduce_to_single_pivot (g + 3) M L Y (by omega) one
  have h₁ := hL.1
  have top : G^[9] s ≤ G₁^[3] g := b.trans (h₁.iterate_bound_apply_g (le_trans (by omega)
    (h₁.c_plus_8_le_C (h₁.grows_at_least_b_plus_two g) (h₁.grows_at_least_b_plus_two g))))
  have up : ∀ i, s ≤ G^[i] s := fun i => hG.le_iterate_self i s
  have hn := Z.pair_size_bound
  have lift : ∀ P, main_estimates_and_descent (G^[5] s) P → aeval Y P = 0 → aeval Z.x P = 0 := fun P hP h => by
    by_contra o
    obtain ⟨H, H₀, H₁, H₂⟩ := f_is_additive.2.2.2.2.2.2.2.2.1 Z.cone_mk _ _ Z.x Z.T P rfl (morphism_evaluation_at_points.mono (up 5)) hP o
    exact free ⟨H, H₀, poly_degree_monotone_algebraic_independence_bounding (hG.up (hG.iterate_bound_apply_g le_rfl) (by norm_num)) H₁, H₂ L Y sp h⟩
  obtain ⟨X, ι, hι⟩ := exists_ring_hom_extending_sequence dual (Z.x ∘ π) (by simp [π₀, Z.one])
  have hn' := X.pair_size_bound
  have down : val_in_adjoin X.x y := fun P h => by
    rw [← aeval_int_ring_hom_invariant j, above, ← aeval_rename]
    exact sp _ (by rwa [aeval_rename, ← hι, aeval_int_ring_hom_invariant])
  have dep : ∀ (γ : Type) [Fintype γ] (c : γ → Fin (N + 1)), X.n < Fintype.card γ → Fintype.card γ ≤ s →
      bounded_algebraic_dependence (G s) (X.x ∘ c) := fun γ _ c lt h => by
    obtain ⟨H, H₀, H₁, H₂⟩ := f_is_additive.2.2.1 Z.cone_mk s _ (ι ∘ X.x ∘ c) ⟨(Fintype.card_fin _).trans_le (by omega), h,
      fun l => (congrFun hι (c l)).symm ▸ morphism_evaluation_at_points _⟩ fun h => lt.not_ge (by
        simpa using (h.of_comp ι.toRatAlgHom).cardinalMk_le_trdeg.trans X.basis.cardinalMk_eq_trdeg.ge)
    exact ⟨H, H₀, H₁, (aeval_int_ring_hom_invariant ι _ H).1 H₂⟩
  rcases lt_or_ge X.n t with lt | ge
  · refine .inl fun c => ?_
    obtain ⟨H, H₀, H₁, H₂⟩ := dep _ c (by simpa using lt) (by simpa using (by omega : t ≤ s))
    exact ⟨H, H₀, poly_degree_monotone_algebraic_independence_bounding (hL.le ((hG.up (i := 1) le_rfl (by norm_num)).trans top) (by norm_num)) H₁, by
      rw [← aeval_rename] at H₂ ⊢
      exact down _ H₂⟩
  have hX : X.size_bound_class (G s) := fun i => by
    have := dep (Option (Fin X.n)) (fun o => o.elim i X.T) (by simp) (by simpa using (by omega : X.n + 1 ≤ s))
    unfold bounded_dependence_with_constant
    convert this using 2 with o
    cases o <;> rfl
  have hb : G (G s + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le ((le _).trans (h₁.iterate_bound_apply_g (h₁.c_plus_8_le_C
    (((hG.up (i := 1) le_rfl (by norm_num)).trans top).trans (h₁.lift_iterate_monotone le_rfl (Nat.le_add_right _ _)))
      ((Nat.le_add_left _ _).trans (h₁.le_iterate_self 3 _))))) (by norm_num)
  refine .inr (((field (G s) N X (le_trans (by omega) (up 1)) hX (fun _ => all N X (gen Z.K Z.x sp
    (fun P hP => lift P (poly_degree_monotone_algebraic_independence_bounding (le_trans (by omega) (up 5)) hP)) X ι hι ge)) F y down).resolve_left ?_).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) (zero_le_one.trans (log_discriminant_bound_valuation_transcendence F))))
  rintro ⟨H, H₀, H₁, H₂⟩
  have zero := lift (rename (π ∘ X.T) H) (height_rename_algebraic_independence_bounding (poly_degree_monotone_algebraic_independence_bounding (hG.up (i := 2) le_rfl (by norm_num)) H₁) _)
    (by rwa [aeval_rename, ← Function.comp_assoc, ← above, Function.comp_assoc, aeval_int_ring_hom_invariant])
  rw [aeval_rename, ← Function.comp_assoc, ← hι, Function.comp_assoc, aeval_int_ring_hom_invariant] at zero
  exact H₀ ((X.basis.1.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero H zero)

end bounded_height_framework.algebraic_independence_derivations
