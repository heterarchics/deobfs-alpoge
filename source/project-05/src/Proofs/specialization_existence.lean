module
public import Proofs.adjoin_derivation_transfer
public import Proofs.derivation_dependence_bound
public import Proofs.algebraic_dependence_pullback
import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding derivation_basis_and_linear_systems

theorem derivation_basis_and_linear_systems {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : derivation_height_bounds G) (abs_fp_eq_fp : derivation_expansion_property_derivation_height_main) (S : number_field_setup)
    (hΛ : ∀ b, S.ω.Λ b = ∅) {g : ℕ} {θ : S.k} (hS : S.setup_satisfies_conditions g θ) (K : Type) [Field K] [Algebra S.k K]
    (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K) (hgen : S.ω.good_point_condition_good_points_derivations o₁ ζ) {Ω : Type} [Field Ω]
    [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.pointed_stalk_hom Ω}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {C : IntermediateField S.E Ω} (Γ : S.transcendence_data_transcendence_setup g θ P o ξ C) :
    ∃ (γ : Type) (_ : Fintype γ) (k' K' : Type) (_ : Field k') (_ : CharZero k') (_ : Field K') (_ : CharZero K')
      (_ : Algebra k' K') (f : S.k →+* k') (c : γ → k') (j₀ : γ) (index_map_2 : Fin (S.r + 1) → K') (φ : K' →+* Ω)
      (Φ : (S.ω.base_change_along_field_ext f).good_basis_structure_derivation_height_main o index_map_2) (U : Finset γ) (T : Finset (Fin (S.r + 1))),
      Φ.setup_satisfies_conditions (G^[3] g) c U T ∧ c j₀ = f θ ∧ (∀ l, φ (index_map_2 l) = ξ l) ∧
      (∀ a, φ (algebraMap k' K' (f a)) = algebraMap S.k Ω a) ∧
      (∀ j, bounded_dependence_with_constant (G^[3] g) (vars_avoiding_subgroup c U index_map_2 T) (algebraMap k' K' (c j))) ∧
      gen (Sum.elim (fun j => algebraMap k' K' (c j)) index_map_2) = ⊤ ∧
      ∀ j, φ (algebraMap k' K' (c j)) = algebraMap S.k Ω θ ∨
        (∃ i, φ (algebraMap k' K' (c j)) = algebraMap C Ω (Γ.u i)) ∨
          ∃ i b, φ (algebraMap k' K' (c j)) = algebraMap S.E Ω (Γ.lam i b) := by
  classical
  have hS' := hS
  obtain ⟨_, hD, -⟩ := hS
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨n, D, e, σ, hδ, e_in_omega, h_tuple_eq_2, h_dual_deriv_2, h_pred_trace⟩ := chain_factorization S Γ
  let omega_map : Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g) → Ω := fun j => j.elim (algebraMap S.k Ω θ)
    (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun x => algebraMap S.E Ω (Γ.lam x.1 x.2))
  let k' : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ (Set.range omega_map)
  have h_pair_elim : ∀ j, omega_map j ∈ k' := fun j => IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have h_nonneg_prod_4 : ∀ a : S.k, algebraMap S.k Ω a ∈ k' := by
    intro a
    let φ₀ := IsScalarTower.toAlgHom ℚ S.k Ω
    have h : φ₀ a ∈ (IntermediateField.adjoin ℚ {θ}).map φ₀ :=
      (IntermediateField.mem_map _).2 ⟨a, hD.1 ▸ IntermediateField.mem_top, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h
    exact IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 (h_pair_elim none)) h
  let f : S.k →+* k' := (algebraMap S.k Ω).codRestrict k' h_nonneg_prod_4
  have hf : ∀ a, (f a : Ω) = algebraMap S.k Ω a := fun a => rfl
  have mul_ineq : ∀ i, ∀ x ∈ k', D i x = 0 := by
    intro i x hx
    refine derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure ((D i).restrictScalars ℚ) (S := Set.range omega_map) ?_
      (isAlgebraic_algebraMap (⟨x, hx⟩ : k'))
    rintro _ ⟨j | j | j, rfl⟩
    · change D i (algebraMap S.k Ω θ) = 0
      rw [IsScalarTower.algebraMap_apply S.k S.E Ω, Derivation.map_algebraMap]
    · exact h_dual_deriv_2 i j
    · exact (D i).map_algebraMap _
  have he : ∀ i a, algebraMap S.E Ω (e i a) ∈ k' := fun i a =>
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨x, rfl⟩; exact h_pair_elim (some (Sum.inr x))) (e_in_omega i a)
  have h_deformation : ∀ D' : Derivation S.E Ω Ω, (∀ x ∈ k', D' x = 0) → D' = ∑ s, S.derivation_component D' P (σ s) • D s :=
    fun D' h => h_pred_trace D' fun j => h _ (h_pair_elim (some (Sum.inl j)))
  obtain ⟨Φ, a', ha', phi_in_coset⟩ := derivation_basis_transfer_derivation_basis_and_linear_systems S k' ξ abs_fp_eq_fp hΛ K o₁ ζ hgen Γ.rename_to_expanded_vars_extension_existence_and_growth_bounds Γ.map_4 f hf D e σ hδ
    he h_tuple_eq_2 mul_ineq h_deformation
  let K' := IntermediateField.adjoin k' (Set.range ξ)
  let index_map_2 := adjoin_inclusion_derivation_basis_and_linear_systems S k' ξ
  let c : Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g) → k' := fun j => ⟨omega_map j, h_pair_elim j⟩
  let U : Finset (Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g)) :=
    Finset.univ.map ⟨fun i => some (Sum.inl i), fun i j h => by simpa using h⟩
  have hU : ∀ i, some (Sum.inl i) ∈ U := fun i => Finset.mem_map_of_mem _ (Finset.mem_univ i)
  let nat_equiv_unit_finsupp : Fin Γ.a ≃ U := Equiv.ofBijective (fun i => ⟨_, hU i⟩) ⟨fun i j h => by simpa using h, fun j => by
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 j.2
    exact ⟨i, Subtype.ext hi⟩⟩
  let E : U ⊕ Γ.T ≃ Fin Γ.a ⊕ Γ.T := Equiv.sumCongr nat_equiv_unit_finsupp.symm (Equiv.refl _)
  let y : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t
  have h_generic : ∀ x, K'.val (vars_avoiding_subgroup c U index_map_2 Γ.T x) = y (E x) := by
    rintro (j | t)
    · change omega_map j.1 = algebraMap C Ω (Γ.u (nat_equiv_unit_finsupp.symm j))
      have hj : j.1 = some (Sum.inl (nat_equiv_unit_finsupp.symm j)) := congrArg Subtype.val (nat_equiv_unit_finsupp.apply_symm_apply j).symm
      rw [hj]
      rfl
    · rfl
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ {z : K'} {m : ℕ}, bounded_dependence_with_constant m y (K'.val z) → bounded_dependence_with_constant m (vars_avoiding_subgroup c U index_map_2 Γ.T) z := by
    intro z m h
    have h3 := invariant_under_equiv_aeval_homogeneous_invariance E h
    have h4 : (y ∘ E) = fun t => K'.val.toRingHom (vars_avoiding_subgroup c U index_map_2 Γ.T t) := funext fun t => (h_generic t).symm
    rw [h4] at h3
    exact algebraic_dependence_injective_pullback K'.val.toRingHom.injective h3
  have coeff_zero_ne : ∀ b, b ≤ G b := fun b =>
    le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  have field_descent_to_valuation : ∀ b, G b ≤ G^[3] b := fun b => by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le coeff_zero_ne 2 _
  have hg3 : g ≤ G^[3] g := (coeff_zero_ne g).trans (field_descent_to_valuation g)
  have h23 : 2 ≤ G^[3] g := by
    refine le_trans ?_ (field_descent_to_valuation g)
    exact le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (g + 2)) (hG.2 g))
  have h_smul_eq_2 : ∀ j, bounded_dependence_with_constant (G^[3] g) y (omega_map j) := by
    rintro (_ | i | x)
    · exact (approx_bound_unit_implies (algebraMap S.k Ω) hD.2.1 y).mono hg3
    · exact (singleton_element y (Sum.inl i)).mono h23
    · exact (approx_bound_unit_implies (algebraMap S.E Ω) (Γ.bounded_algebraic_dependence_2 x.1 x.2).1 y).mono hg3
  have shifted_eval_eq : ∀ i j, S.derivation_component (D i) P (σ j) = if i = j then 1 else 0 := fun i j => by
    rw [h_tuple_eq_2 i]
    change algebraMap S.E Ω (e i (σ j)) = _
    rw [hδ i j]
    split_ifs <;> simp
  refine ⟨Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g), inferInstance, k', K', inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, f, c, none, index_map_2, K'.val.toRingHom, Φ, U, Γ.T,
    ⟨?_, ?_, ?_, ⟨a', ha'⟩, ?_, ?_, fun l => ⟨?_, fun i => ?_⟩⟩, rfl, fun l => rfl, fun a => rfl,
    fun j => log_height_upper_bound_height_bounds_and_monotonicity (h_smul_eq_2 j), ?_, ?_⟩
  ·
    exact adjoin_full_if_image_adjoin_full k'.val c fun z => z.2
  ·
    have hcard : Fintype.card (Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g)) = Γ.a + Γ.p * S.ω.g + 1 := by
      simp [Fintype.card_option, Fintype.card_sum, Fintype.card_prod]
    change Fintype.card _ + S.r + S.ω.g + 1 ≤ G^[3] g
    rw [hcard]
    have hc := Γ.card
    have h_remainder_13 := hD.2.2.2.2.2.1
    have hpg : Γ.p * S.ω.g ≤ g * g := Nat.mul_le_mul (by omega) h_remainder_13
    have hsq : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsq_sum : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
    have term_rpkfem := hG.2 g
    have h_10 := field_descent_to_valuation g
    linarith
  ·
    intro a b l
    obtain ⟨q, hq, hqp⟩ := hD.2.2.2.2.2.2.2 a b l
    let ρ' : Option (Fin (S.r + 1)) → Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g) ⊕ Fin (S.r + 1) :=
      fun x => x.elim (Sum.inl none) Sum.inr
    have hq' : bounded_height_number_field_structure g (rename ρ' q) := hq.rename ρ'
    refine ⟨rename ρ' q, hq'.mono hg3, ?_⟩
    change _ = map f (S.ω.c a b l)
    rw [← hqp, aeval_rename]
    unfold derivations_and_power_series_independence.main_theorem_41
    refine Eq.trans ?_ (aeval_ring_hom_commute_polynomial_size_bounds (MvPolynomial.map f : MvPolynomial (Fin (S.r + 1)) S.k →+* MvPolynomial (Fin (S.r + 1)) k')
      (fun x : Option (Fin (S.r + 1)) => x.elim (MvPolynomial.C θ) X) q)
    refine congrArg (fun v => aeval v q) (funext fun x => ?_)
    rcases x with _ | i
    · change MvPolynomial.C (c none) = map f (MvPolynomial.C θ)
      rw [map_C]
      rfl
    · change X i = map f (X i)
      rw [map_X]
  ·
    refine AlgebraicIndependent.of_comp (K'.val : K' →+* Ω).toRatAlgHom ?_
    have h1 := Γ.basis.1.comp E E.injective
    convert h1 using 1
    funext x
    exact h_generic x
  ·
    intro j
    refine algebraic_dependence_injective_pullback (φ := k'.val.toRingHom) k'.val.toRingHom.injective ?_
    rcases j with _ | i | x
    · exact (approx_bound_unit_implies (algebraMap S.k Ω) hD.2.1 _).mono hg3
    · have h := (singleton_element (fun j : U => k'.val.toRingHom (c j)) (nat_equiv_unit_finsupp i)).mono h23
      exact h
    · exact (approx_bound_unit_implies (algebraMap S.E Ω) (Γ.bounded_algebraic_dependence_2 x.1 x.2).1 _).mono hg3
  · exact log_height_upper_bound_height_bounds_and_monotonicity ((Γ.size l).mono hg3)
  · obtain ⟨j, hj⟩ := phi_in_coset i l
    refine log_height_upper_bound_height_bounds_and_monotonicity ?_
    rw [show K'.val (Φ.D i (index_map_2 l)) = D j (ξ l) from hj]
    exact iterate_ten_height_bound hG hT S hS' Γ D σ shifted_eval_eq h_dual_deriv_2 h_pred_trace j l
  ·
    refine adjoin_full_if_image_adjoin_full (K'.val : K' →+* Ω).toRatAlgHom _ fun z => ?_
    have hr : (Set.range fun i => (K'.val : K' →+* Ω).toRatAlgHom
        (Sum.elim (fun j => algebraMap k' K' (c j)) index_map_2 i)) = Set.range omega_map ∪ Set.range ξ := by
      rw [← Set.Sum.elim_range]
      congr 1
      funext i
      rcases i with i | i <;> rfl
    rw [hr, ← IntermediateField.adjoin_adjoin_left]
    exact z.2
  · rintro (_ | i | x)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr ⟨x.1, x.2, rfl⟩)

end valuation_height_bounds_4.derivation_height_main
