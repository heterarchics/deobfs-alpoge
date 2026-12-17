module
public import Proofs.prime_annihilation_module
import Proofs.group_action_on_subspaces
import Proofs.shift_monotone_convexity

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant additive_combinatorics_sieve.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

variable {Γ : Type} [Group Γ]

theorem sub_object_structure.pi_group_action_lift {B : field_bridge_data 𝔽 O M P 𝔓} (l : sub_object_structure B) (a : B.T.group_action_on_matroid Γ)
    (base_result_concludes_main_package : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
      ∀ S ∈ B.T.C κ, a.app g (B.entropy_dual_of t S) = B.entropy_dual_of t (a.app g S)) :
    ∃ truncated_measurable_bounded_integrals : finite_strict_complete_distance.group_action_on_matroid Γ l.N, ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ),
      l.above ((truncated_measurable_bounded_integrals.hom g).app κ X) = a.app g (l.above X) := by
  have hC : ∀ {κ : Type} [Fintype κ] (X : l.N.Sub κ), l.above X ∈ B.T.C κ :=
    fun X => ((l.range _).1 ⟨X, rfl⟩).1
  have ideal_restriction_norm_bound : ∀ (g : Γ) {κ : Type} [Fintype κ],
      a.app g (submodule_lattice_lift.low B.T κ) = submodule_lattice_lift.low B.T κ := by
    intro g κ _
    exact a.smul_pow_decomposition g 1
  have hR : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), ∃ Y, l.above Y = a.app g (l.above X) := by
    intro g κ _ X
    obtain ⟨hX, hlo, hhi⟩ := (l.range (l.above X)).1 ⟨X, rfl⟩
    refine (l.range _).2 ⟨a.mem g _ hX, ?_, ?_⟩
    · have h := (a.phi_app_le_iff g submodule_lattice_lift.low_mem_C hX).2 hlo
      rwa [ideal_restriction_norm_bound] at h
    · have h := (a.phi_app_le_iff g hX ring_like_structure_on_relation.pow_in_class).2 hhi
      rwa [a.o g κ] at h
  have hspec : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ),
      l.above (hR g X).choose = a.app g (l.above X) := by
    intro g κ _ X
    exact (hR g X).choose_spec
  have hinv : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), (hR g⁻¹ (hR g X).choose).choose = X := by
    intro g κ _ X
    apply l.above.injective
    rw [hspec, hspec, a.group_action_left_inverse g (hC X)]
  have hinv' : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), (hR g (hR g⁻¹ X).choose).choose = X := by
    intro g κ _ X
    apply l.above.injective
    rw [hspec, hspec, a.group_action_right_inverse g (hC X)]
  let φ : Γ → ∀ (κ : Type) [Fintype κ], l.N.Sub κ ≃o l.N.Sub κ := fun g κ _ =>
    { toFun := fun X => (hR g X).choose
      invFun := fun X => (hR g⁻¹ X).choose
      left_inv := fun X => hinv g X
      right_inv := fun X => hinv' g X
      map_rel_iff' := by
        intro X Y
        change (hR g X).choose ≤ (hR g Y).choose ↔ X ≤ Y
        rw [← l.above.le_iff_le, hspec, hspec, a.phi_app_le_iff g (hC X) (hC Y), l.above.le_iff_le] }
  have hφ : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), l.above (φ g κ X) = a.app g (l.above X) := by
    intro g κ _ X
    exact hspec g X
  have h_extra_35 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (Y : B.T.Sub κ)
      (S' : B.T.Sub κ'), Y ≤ B.bridge_backward_map t S' ↔ B.entropy_dual_of t Y ≤ S' := by
    intro κ κ' _ _ t Y S'
    have h1 : Y ≤ B.bridge_backward_map t S' ↔ (B.iso κ).symm Y ≤ ((B.iso κ').symm S').preimage_2 t :=
      (B.iso κ).symm.le_symm_apply
    have h2 : B.entropy_dual_of t Y ≤ S' ↔ ((B.iso κ).symm Y).map t ≤ (B.iso κ').symm S' :=
      (B.iso κ').le_symm_apply.symm
    rw [h1, h2]
    exact Submodule.map_le_iff_le_comap.symm
  have complement_exists_2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S' : B.T.Sub κ'),
      S' ∈ B.T.C κ' → B.bridge_backward_map t S' ⊓ B.T.o.pow κ ∈ B.T.C κ := by
    intro κ κ' _ _ t S' hS'
    rw [inf_comm]
    exact B.matrix_sieve_property t _ ring_like_structure_on_relation.pow_in_class S' hS'
  have v_le_bound_expr : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S' : B.T.Sub κ'),
      S' ∈ B.T.C κ' → a.app g (B.bridge_backward_map t S' ⊓ B.T.o.pow κ) ≤ B.bridge_backward_map t (a.app g S') ⊓ B.T.o.pow κ := by
    intro g κ κ' _ _ t S' hS'
    have hU := complement_exists_2 t S' hS'
    refine le_inf ?_ ?_
    · rw [h_extra_35, ← base_result_concludes_main_package g t _ hU, a.phi_app_le_iff g (show B.entropy_dual_of t _ ∈ B.T.C κ' from B.field_bridge t _ hU) hS', ← h_extra_35]
      exact inf_le_left
    · have h := (a.phi_app_le_iff g hU ring_like_structure_on_relation.pow_in_class).2 inf_le_right
      rwa [a.o g κ] at h
  have hcop : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S' : B.T.Sub κ'),
      S' ∈ B.T.C κ' → a.app g (B.bridge_backward_map t S' ⊓ B.T.o.pow κ) = B.bridge_backward_map t (a.app g S') ⊓ B.T.o.pow κ := by
    intro g κ κ' _ _ t S' hS'
    refine le_antisymm (v_le_bound_expr g t S' hS') ?_
    have hS'' := a.mem g S' hS'
    have hV := complement_exists_2 t _ hS''
    have h1 := v_le_bound_expr g⁻¹ t _ hS''
    rw [a.group_action_left_inverse g hS'] at h1
    rw [← a.group_action_right_inverse g hV]
    exact (a.phi_app_le_iff g (a.mem g⁻¹ _ hV) (complement_exists_2 t S' hS')).2 h1
  let hom : Γ → l.N.tomatroid_structure_entropy_decomposition_determinant_4.Hom l.N.tomatroid_structure_entropy_decomposition_determinant_4 := fun g =>
    { app := fun κ _ =>
        { toFun := φ g κ
          map_sup' := fun X Y => SupHomClass.map_sup (φ g κ) X Y
          map_inf' := fun X Y => InfHomClass.map_inf (φ g κ) X Y
          map_top' := TopHomClass.map_top (φ g κ)
          map_bot' := BotHomClass.map_bot (φ g κ) }
      graded_component_homomorphism_compat := by
        intro κ κ' _ _ t X
        change φ g κ' (X.map t) = (φ g κ X).map t
        apply l.above.injective
        rw [hφ, l.map, l.map, hφ, a.sup g _ (show B.entropy_dual_of t (l.above X) ∈ B.T.C κ' from B.field_bridge t _ (hC X)) _ submodule_lattice_lift.low_mem_C, base_result_concludes_main_package g t _ (hC X),
          ideal_restriction_norm_bound]
      reindex_t_app := by
        intro κ κ' _ _ t X
        change φ g κ (X.preimage_2 t) = (φ g κ' X).preimage_2 t
        apply l.above.injective
        rw [hφ, l.comap, l.comap, hφ, hcop g t _ (hC X)] }
  refine ⟨{ hom := hom, one := ?_, mul := ?_, is_pow_of_succ := ?_ }, ?_⟩
  · intro κ _ X
    change φ 1 κ X = X
    apply l.above.injective
    rw [hφ, a.one _ (hC X)]
  · intro g g' κ _ X
    change φ (g * g') κ X = φ g κ (φ g' κ X)
    apply l.above.injective
    rw [hφ, hφ, hφ, a.mul g g' _ (hC X)]
  · intro g κ _ X
    change finite_strict_complete_distance.is_pow_of_succ (φ g κ X) = finite_strict_complete_distance.is_pow_of_succ X
    rw [l.is_pow_of_succ, l.is_pow_of_succ, hφ]
    have h := a.rel g _ (hC X) _ (submodule_lattice_lift.low_mem_C (T := B.T) (ι := κ))
    rw [ideal_restriction_norm_bound] at h
    exact congrArg ENNReal.toReal h
  · intro g κ _ X
    exact hφ g X

theorem reduce_galois_module_mod_p {N : finite_strict_complete_distance.{0} O} {N' : finite_strict_complete_distance.{0} (O ⧸ 𝔓)} (e : finite_strict_complete_distance.matroid_extension N N')
    (truncated_measurable_bounded_integrals : finite_strict_complete_distance.group_action_on_matroid Γ N) :
    ∃ h_galois_reduction : finite_strict_complete_distance.group_action_on_matroid Γ N', ∀ (g : Γ) {κ : Type} [Fintype κ] (X : N.Sub κ),
      e.app κ ((truncated_measurable_bounded_integrals.hom g).app κ X) = (h_galois_reduction.hom g).app κ (e.app κ X) := by
  have hlift : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (O ⧸ 𝔓)),
      ∃ t₀ : Matrix κ ι O, t₀.map (algebraMap O (O ⧸ 𝔓)) = t := by
    intro ι κ _ _ t
    refine ⟨fun i j => (Ideal.Quotient.mk_surjective (t i j)).choose, ?_⟩
    ext i j
    simp only [Matrix.map_apply, Ideal.Quotient.algebraMap_eq]
    exact (Ideal.Quotient.mk_surjective (t i j)).choose_spec
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t₀ : Matrix κ ι O) (A : N'.Sub ι),
      (e.app κ).symm (A.map (t₀.map (algebraMap O (O ⧸ 𝔓)))) = ((e.app ι).symm A).map t₀ := by
    intro ι κ _ _ t₀ A
    rw [OrderIso.symm_apply_eq, e.graded_component_homomorphism_compat, OrderIso.apply_symm_apply]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t₀ : Matrix κ ι O) (B : N'.Sub κ),
      (e.app ι).symm (B.preimage_2 (t₀.map (algebraMap O (O ⧸ 𝔓)))) = ((e.app κ).symm B).preimage_2 t₀ := by
    intro ι κ _ _ t₀ B
    rw [OrderIso.symm_apply_eq, e.reindex_t_app, OrderIso.apply_symm_apply]
  let h : Γ → N'.tomatroid_structure_entropy_decomposition_determinant_4.Hom N'.tomatroid_structure_entropy_decomposition_determinant_4 := fun g =>
    { app := fun ι _ =>
        { toFun := fun A => e.app ι ((truncated_measurable_bounded_integrals.hom g).app ι ((e.app ι).symm A))
          map_sup' := fun A B => by
            change e.app ι ((truncated_measurable_bounded_integrals.hom g).app ι ((e.app ι).symm (A ⊔ B))) = _
            rw [SupHomClass.map_sup, SupHomClass.map_sup, SupHomClass.map_sup]
          map_inf' := fun A B => by
            change e.app ι ((truncated_measurable_bounded_integrals.hom g).app ι ((e.app ι).symm (A ⊓ B))) = _
            rw [InfHomClass.map_inf, InfHomClass.map_inf, InfHomClass.map_inf]
          map_top' := by
            change e.app ι ((truncated_measurable_bounded_integrals.hom g).app ι ((e.app ι).symm ⊤)) = ⊤
            rw [TopHomClass.map_top, TopHomClass.map_top, TopHomClass.map_top]
          map_bot' := by
            change e.app ι ((truncated_measurable_bounded_integrals.hom g).app ι ((e.app ι).symm ⊥)) = ⊥
            rw [BotHomClass.map_bot, BotHomClass.map_bot, BotHomClass.map_bot] }
      graded_component_homomorphism_compat := by
        intro ι κ _ _ t A
        obtain ⟨t₀, rfl⟩ := hlift t
        show e.app κ ((truncated_measurable_bounded_integrals.hom g).app κ ((e.app κ).symm (A.map _))) =
          (e.app ι ((truncated_measurable_bounded_integrals.hom g).app ι ((e.app ι).symm A))).map _
        rw [aeval_homogeneous_scaling_span_integrality_transcendence, (truncated_measurable_bounded_integrals.hom g).graded_component_homomorphism_compat, e.graded_component_homomorphism_compat]
      reindex_t_app := by
        intro ι κ _ _ t B
        obtain ⟨t₀, rfl⟩ := hlift t
        show e.app ι ((truncated_measurable_bounded_integrals.hom g).app ι ((e.app ι).symm (B.preimage_2 _))) =
          (e.app κ ((truncated_measurable_bounded_integrals.hom g).app κ ((e.app κ).symm B))).preimage_2 _
        rw [eval2_homogeneous_scaling_compatible_embedding_lifting, (truncated_measurable_bounded_integrals.hom g).reindex_t_app, e.reindex_t_app] }
  refine ⟨{ hom := h, one := ?_, mul := ?_, is_pow_of_succ := ?_ }, ?_⟩
  · intro ι _ A
    show e.app ι ((truncated_measurable_bounded_integrals.hom 1).app ι ((e.app ι).symm A)) = A
    rw [truncated_measurable_bounded_integrals.one, OrderIso.apply_symm_apply]
  · intro g g' ι _ A
    show e.app ι ((truncated_measurable_bounded_integrals.hom (g * g')).app ι ((e.app ι).symm A)) =
      e.app ι ((truncated_measurable_bounded_integrals.hom g).app ι ((e.app ι).symm (e.app ι ((truncated_measurable_bounded_integrals.hom g').app ι ((e.app ι).symm A)))))
    rw [truncated_measurable_bounded_integrals.mul, OrderIso.symm_apply_apply]
  · intro g ι _ A
    show finite_strict_complete_distance.is_pow_of_succ (e.app ι ((truncated_measurable_bounded_integrals.hom g).app ι ((e.app ι).symm A))) = finite_strict_complete_distance.is_pow_of_succ A
    rw [e.log_cubed_bound_app, truncated_measurable_bounded_integrals.is_pow_of_succ, ← e.log_cubed_bound_app, OrderIso.apply_symm_apply]
  · intro g κ _ X
    show _ = e.app κ ((truncated_measurable_bounded_integrals.hom g).app κ ((e.app κ).symm (e.app κ X)))
    rw [OrderIso.symm_apply_apply]

end spectral_character_approximation.matroid_extension
