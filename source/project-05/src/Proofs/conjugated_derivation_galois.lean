module
public import Proofs.valuation_poly_annihilation
public import Proofs.transcendence_derivation
public import Proofs.derivation_lifting

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.galois_torsion_and_derivations
open bounded_height_framework.V.algebraic_independence_bounding

section Conj
variable {S : number_field_setup} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

private def conjugate_derivation_galois_torsion_and_derivations (σ : Ω ≃ₐ[S.E] Ω) (D : Derivation S.E Ω Ω) : Derivation S.E Ω Ω where
  toFun x := σ (D (σ.symm x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by simp only [map_smul, Derivation.map_smul, RingHom.id_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show σ (D (σ.symm (x * y))) = x * σ (D (σ.symm y)) + y * σ (D (σ.symm x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]

private theorem conj_equiv_commutes_map (σ : Ω ≃ₐ[S.E] Ω) (D : Derivation S.E Ω Ω) (Q : S.G.pointed_stalk_hom Ω) (b : Fin S.ω.g) :
    S.derivation_component (conjugate_derivation_galois_torsion_and_derivations σ D) (S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Q) b =
      σ (S.derivation_component D Q b) :=
  S.G.monic_preserved_under_field_map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) b (D.restrictScalars S.k)
    ((conjugate_derivation_galois_torsion_and_derivations σ D).restrictScalars S.k) (fun t => by
      show σ (D (σ.symm (σ t))) = σ (D t)
      rw [AlgEquiv.symm_apply_apply]) Q

private theorem extended_derivation_additive (D : Derivation S.E Ω Ω) (A B : S.G.pointed_stalk_hom Ω) :
    S.derivation_component D (A + B) = S.derivation_component D A + S.derivation_component D B := by
  funext a
  simp [number_field_setup.derivation_component, map_add]

end Conj

open transcendence_derivation_height in
theorem transcendence_basis_independence_iteration {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : derivation_height_bounds G) {S : number_field_setup} {g : ℕ} {θ : S.k}
    (hS : S.setup_satisfies_conditions g θ) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.good_tuple_condition_transcendence_setup g P o ξ T) (hbasis : IsTranscendenceBasis S.E fun t : T => ξ t)
    {C : IntermediateField S.E Ω} (Γ : S.transcendence_data_transcendence_setup (G g) θ P o ξ C) :
    ∃ (a : ℕ) (w : Fin a → Ω), AlgebraicIndependent ℚ w ∧
      (∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.pointed_stalk_hom S.E),
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) P = P + S.const Ω s → ∀ i, σ (w i) = w i) ∧
      ∀ (m : ℕ) (x : C), g ≤ m → bounded_dependence_with_constant m (fun t : T => ξ t) (algebraMap C Ω x) →
        bounded_dependence_with_constant (G^[40] m) w (algebraMap C Ω x) := by
  classical
  obtain ⟨hch, height_bound_6, -, log_height_upper_bound_height_bounds_and_monotonicity⟩ := hP
  obtain ⟨_, matrix_step_data, -⟩ := id hS
  have hr : S.r + 1 ≤ g := matrix_step_data.2.2.2.1
  have hL : size_bound_class.entropy_admissibility G := hT.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have a_mem_q : IsTranscendenceBasis ℚ (fun t : T => ξ t) := transcendence_basis_algebraic_extension hbasis
  have hy₁ : AlgebraicIndependent ℚ (fun t : T => ξ t) := a_mem_q.1
  have hTcard : Fintype.card T ≤ S.r + 1 := by
    rw [Fintype.card_coe]
    simpa using T.card_le_univ
  have bound_monotone_exponent : ∀ {x : ℕ} (k : ℕ), 1 ≤ k → x ≤ g + 1 → x ≤ G^[k] g := fun k hk hx =>
    hx.trans ((hG.iterate_growth_bound_growing_function_iteration_bounds 1 g).trans (hG.lift_iterate_monotone hk le_rfl))
  have hgk : ∀ k : ℕ, g ≤ G^[k] g := fun k => hG.le_iterate_self k g
  let W : Option (Fin (S.r + 1)) → Ω := fun j => j.elim (algebraMap S.k Ω θ) ξ
  let K0 : IntermediateField ℚ Ω := gen W
  have h_theta_in_k0 : algebraMap S.k Ω θ ∈ K0 := IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have h_xi_in_k0 : ∀ l, ξ l ∈ K0 := fun l => IntermediateField.subset_adjoin _ _ ⟨some l, rfl⟩
  have hg3 : 3 ≤ G g := by have := hG.grows_at_least_b_plus_two g; omega
  obtain ⟨b, hb⟩ := derivation_extension_and_kernel_structure.dual_basis_existence_and_ratio (K := Ω) hbasis
  have hd : ∀ t l, b t (ξ l) ∈ K0 ∧ bounded_dependence_with_constant (G (G g)) (fun t : T => ξ t) (b t (ξ l)) := by
    intro t l
    refine derivation_preserves_field_and_degree_bound hL hy₁ (g := G g) (bound_monotone_exponent 1 le_rfl (by omega)) K0 (fun s => h_xi_in_k0 s)
      ((b t).restrictScalars ℚ) (fun s => ?_) (h_xi_in_k0 l) ((log_height_upper_bound_height_bounds_and_monotonicity l).mono (hG.lower_tail_sup g).le)
    show b t (ξ s) ∈ K0 ∧ bounded_dependence_with_constant (G g) (fun t : T => ξ t) (b t (ξ s))
    rw [hb t s]
    split_ifs
    · exact ⟨one_mem _, idempotent_implies_bounded_dependence _ hg3 (mul_one 1)⟩
    · exact ⟨zero_mem _, idempotent_implies_bounded_dependence _ hg3 (mul_zero 0)⟩
  let psi_beta := derivation_coefficient_map.derivation_to_coefficient_map (E := S.E) S.ω o ξ
  have h_tuple_eq_2 : ∀ D, S.derivation_component D P = psi_beta D := derivation_component_equals_coefficient_map S height_bound_6 hch
  have hV₁ : ∀ (t : T) a, S.derivation_component (b t) P a ∈ K0 ∧
      bounded_dependence_with_constant (G^[2] (G (G g))) (fun t : T => ξ t) (S.derivation_component (b t) P a) := by
    intro t a
    have h := derivative_preserves_height_bound_transcendence_derivation_height hL hG S hS hy₁ (m := G (G g)) (hgk 2) K0 h_theta_in_k0 o ξ
      (fun l => ⟨h_xi_in_k0 l, (log_height_upper_bound_height_bounds_and_monotonicity l).mono (hgk 2)⟩) (b t) (hd t) a
    rw [h_tuple_eq_2]
    exact h
  have derivation_basis_eq : ∀ D : Derivation S.E Ω Ω, D = ∑ t : T, D (ξ t) • b t := fun D =>
    derivation_basis_expansion_transcendence_derivation_height hbasis (fun t => b t) hb D
  have hrange : LinearMap.range psi_beta = Submodule.span Ω (Set.range fun (t : T) a => S.derivation_component (b t) P a) := by
    apply le_antisymm
    · rintro _ ⟨D, rfl⟩
      rw [derivation_basis_eq D, map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [h_tuple_eq_2]⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact ⟨b t, by funext a; simp only [h_tuple_eq_2]⟩
  obtain ⟨q, e, h_partition_block, he, hδ, homogeneous_submodule_as_span⟩ := derivation_extension_and_kernel_structure.submodule_dual_basis_decomposition (LinearMap.range psi_beta)
  obtain ⟨-, hY⟩ := dual_basis_height_bound_transcendence_derivation_height hL hG hy₁ (m := G^[2] (G (G g))) K0
    (fun (t : T) a => S.derivation_component (b t) P a) (bound_monotone_exponent 4 (by norm_num) (by omega)) hV₁ e h_partition_block
    (fun s => by rw [← hrange]; exact he s) hδ (fun v boolean_component_weight => homogeneous_submodule_as_span v (by rw [hrange]; exact boolean_component_weight))
  obtain ⟨A, T', -, hcard, hB, halg⟩ :=
    split_transcendence_basis (fun p : Fin q × Fin S.ω.g => e p.1 p.2) ξ T a_mem_q
  let a := A.card
  let w : Fin a → Ω := fun i => e (A.equivFin.symm i).1.1 (A.equivFin.symm i).1.2
  have hgen : gen w = gen (fun j : A => e j.1.1 j.1.2) := by
    show IntermediateField.adjoin ℚ (Set.range w) = IntermediateField.adjoin ℚ (Set.range fun j : A => e j.1.1 j.1.2)
    congr 1
    exact A.equivFin.symm.surjective.range_comp (fun j : A => e j.1.1 j.1.2)
  have linear_indep_scaling : AlgebraicIndependent ℚ w :=
    hB.1.comp (Sum.inl ∘ A.equivFin.symm) (Sum.inl_injective.comp A.equivFin.symm.injective)
  have ha : a ≤ Fintype.card T := by
    rw [Fintype.card_coe]
    omega
  have h_algebraic_independence : ∀ s a', IsAlgebraic (gen w) (e s a') := fun s a' => hgen ▸ halg (s, a')
  have derivation_vanishes : ∀ D : Derivation ℚ Ω Ω, (∀ i, D (w i) = 0) → ∀ s a', D (e s a') = 0 := fun D hD s a' =>
    derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure D (S := Set.range w) (by rintro _ ⟨i, rfl⟩; exact hD i)
      (h_algebraic_independence s a')
  have h_deriv_zero : ∀ D : Derivation ℚ Ω Ω, (∀ i, D (w i) = 0) → ∀ x : C, D (algebraMap C Ω x) = 0 := by
    intro D hD x
    have hE : ∀ c : S.E, D (algebraMap S.E Ω c) = 0 := fun c => derivation_extension_and_kernel_structure.derivation_vanishes_on_algebraic_derivation_extension_and_kernel_structure D
      (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω) (Algebra.IsAlgebraic.isAlgebraic c))
    obtain ⟨D', hD'⟩ := derivation_extension_and_kernel_structure.exists_over_prime (E := ℚ) (C := S.E) (K := Ω) D hE
    have hu : ∀ i, D (algebraMap C Ω (Γ.u i)) = 0 := by
      intro i
      rw [← hD']
      refine (Γ.stationary D').1 ((derivation_vanishes_iff_on_basis S height_bound_6 hch e h_partition_block he hδ homogeneous_submodule_as_span D').2 fun s a' => ?_) i
      rw [hD']
      exact derivation_vanishes D hD s a'
    exact derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure D
      (S := Set.range fun i => algebraMap C Ω (Γ.u i)) (by rintro _ ⟨i, rfl⟩; exact hu i) ((Γ.closure _).1 ⟨x, rfl⟩)
  have h_is_algebraic_4 : ∀ x : C, IsAlgebraic (Algebra.adjoin ℚ (Set.range w)) (algebraMap C Ω x) := by
    intro x
    have h : IsAlgebraic (gen w) (algebraMap C Ω x) := by
      refine derivation_extension_and_kernel_structure.algebraic_iff_all_derivations_vanish fun D => ?_
      have h_witness_55 : ∀ i, D.restrictScalars ℚ (w i) = 0 := fun i =>
        D.map_algebraMap (⟨w i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : gen w)
      exact h_deriv_zero (D.restrictScalars ℚ) h_witness_55 x
    rwa [gen, IntermediateField.isAlgebraic_adjoin_iff] at h
  have hinv : ∀ (τ : Ω ≃ₐ[S.E] Ω) (s₀ : S.G.pointed_stalk_hom S.E),
      S.G.map S.homogeneous ((τ : Ω →ₐ[S.E] Ω).restrictScalars S.k) P = P + S.const Ω s₀ →
        ∀ s a', τ (e s a') = e s a' := by
    intro τ s₀ hτ
    have hmem : ∀ v ∈ LinearMap.range psi_beta, (fun a' => τ (v a')) ∈ LinearMap.range psi_beta := by
      rintro _ ⟨D, rfl⟩
      refine ⟨conjugate_derivation_galois_torsion_and_derivations τ D, funext fun a' => ?_⟩
      rw [← h_tuple_eq_2 (conjugate_derivation_galois_torsion_and_derivations τ D), ← h_tuple_eq_2 D]
      have h1 := conj_equiv_commutes_map τ D P a'
      rw [hτ, extended_derivation_additive, number_field_setup.derivation_extension_lifting.derivation_const_is_zero_transcendence_setup, add_zero] at h1
      exact h1
    intro s a'
    have h_tau_orthogonality : ∀ s', τ (e s (h_partition_block s')) = if s = s' then 1 else 0 := by
      intro s'
      rw [hδ]
      split_ifs <;> simp
    rw [congrFun (homogeneous_submodule_as_span _ (hmem _ (he s))) a']
    simp [Finset.sum_apply, h_tau_orthogonality, ite_apply]
  have hsize : ∀ s a' m, g ≤ m → bounded_dependence_with_constant (G^[8] m) (fun t : T => ξ t) (e s a') := by
    intro s a' m hgm
    have h7 : G^[3] (G^[2] (G (G g))) = G^[7] g := rfl
    exact ((hY s a').2).mono (by rw [h7]; exact hG.lift_iterate_monotone (by norm_num) hgm)
  refine ⟨a, w, linear_indep_scaling, fun τ s₀ hτ i => hinv τ s₀ hτ _ _, fun m x hgm hx => ?_⟩
  have iterate_grow_bound_2 := hG.iterate_growth_bound_growing_function_iteration_bounds 8 m
  have hD := (hL.2.2.1 : size_bound_class.non_indep_bounded_is_small G) { K := Ω, τ := T, y := fun t : T => ξ t, indep := hy₁ } (G^[8] m)
    (Option (Fin a)) (fun o => o.elim (algebraMap C Ω x) w) ⟨by
      show Fintype.card T ≤ G^[8] m
      omega, by
      rw [Fintype.card_option, Fintype.card_fin]
      omega, by
      rintro (_ | i)
      · exact hx.mono (hG.le_iterate_self 8 m)
      · exact hsize _ _ m hgm⟩
    fun h => ((linear_indep_scaling.option_iff_transcendental _).1 h) (h_is_algebraic_4 x)
  have iterate_bound_9 : G (G^[8] m) ≤ G^[40] m := by
    rw [← Function.iterate_succ_apply' G 8 m]
    exact hG.lift_iterate_monotone (by norm_num) le_rfl
  exact bounded_dependence_with_constant.mono iterate_bound_9 hD

end valuation_height_bounds_4.derivation_height_main.galois_torsion_and_derivations
