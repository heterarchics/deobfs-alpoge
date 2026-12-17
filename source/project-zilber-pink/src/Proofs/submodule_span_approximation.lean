module
public import Proofs.tau_r_rank_valuation

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.tau_r_rank_valuation
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
universe u

section Span
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

private theorem mem_smul_map_unit {v : ρ → R} {U : M.Sub Unit} {x : ρ → M.W} :
    x ∈ (vec_single_of_vanishing v U).1 ↔ ∃ y ∈ U.1, (fun k => v k • y ()) = x := by
  simp [vec_single_of_vanishing, Sub.map, funext_iff, mulVec_apply_x]

theorem span_identity_matrix [DecidableEq ρ] (V : M.Sub Unit) : matrix_image (1 : Matrix ρ ρ R) (fun _ => V) = V.pow ρ := by
  have house_pow_le_pow_house : ∀ x : ρ → M.W, x ∈ (V.pow ρ).1 ↔ ∀ k, (fun _ : Unit => x k) ∈ V.1 := fun x => by
    simp only [Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
    rfl
  apply le_antisymm
  · refine Finset.sup_le fun i _ x hx => ?_
    obtain ⟨y, hy, rfl⟩ := mem_smul_map_unit.1 hx
    exact (house_pow_le_pow_house _).2 fun k => V.1.smul_mem ((1 : Matrix ρ ρ R) k i) hy
  · intro x hx
    rw [show x = ∑ k, fun j => (1 : Matrix ρ ρ R) j k • x k by
      funext j
      simp [Finset.sum_apply, Matrix.one_apply]]
    refine Submodule.sum_mem _ fun k _ => ?_
    exact Finset.le_sup (f := fun i => vec_single_of_vanishing (fun j => (1 : Matrix ρ ρ R) j i) V) (Finset.mem_univ k)
      (mem_smul_map_unit.2 ⟨_, (house_pow_le_pow_house x).1 hx k, rfl⟩)

theorem span_from_cols_decomposition_tau_r_rank_valuation_3 [DecidableEq ρ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (V : M.Sub Unit) :
    matrix_image (Matrix.fromCols v (1 : Matrix ρ ρ R)) (Sum.elim U fun _ => V) = matrix_image v U ⊔ V.pow ρ := by
  rw [← span_identity_matrix]
  simp only [matrix_image, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem span_map_hom_commute {N : matroid_structure_entropy_decomposition_determinant_4.{u} R} (ψ : M.Hom N) (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    ψ.app ρ (matrix_image v U) = matrix_image v fun i => ψ.app Unit (U i) := by
  simp only [matrix_image, Hom.hom_map_finset_sup_hom_submodule_lattice_action_3, Hom.hom_map_smul_family]

variable {I : Type} {N : I → matroid_structure_entropy_decomposition_determinant_4.{u} R}

theorem span_commutes_with_pi (v : Matrix ρ κ R) (U : ∀ p, κ → (N p).Sub Unit) :
    matrix_image v (fun i => pi_submodule_lift_algebraic_endomorphism_submodule fun p => U p i) = pi_submodule_lift_algebraic_endomorphism_submodule fun p => matrix_image v (U p) := by
  simp only [matrix_image, vec_single_of_vanishing, ← pi_submodule_map_matrix_algebraic_endomorphism_submodule_3]
  exact (map_finset_sup (⟨⟨pi_submodule_lift_algebraic_endomorphism_submodule, pi_submodule_sup⟩, pi_submodule_lift_preserves_bot⟩ : SupBotHom (∀ p, (N p).Sub ρ) _) _ _).symm.trans
    (congrArg pi_submodule_lift_algebraic_endomorphism_submodule (funext fun p => Finset.sup_apply _ _ p))

theorem pi_pow_commutes (V : ∀ p, (N p).Sub Unit) : (pi_submodule_lift_algebraic_endomorphism_submodule V).pow ρ = pi_submodule_lift_algebraic_endomorphism_submodule fun p => (V p).pow ρ := by
  simp only [sub_unit_pow_eq_inf_comap, ← pi_submodule_comap_matrix_algebraic_endomorphism_submodule_3]
  exact (map_finset_inf (⟨⟨pi_submodule_lift_algebraic_endomorphism_submodule, pi_submodule_inf⟩, pi_submodule_lift_preserves_top⟩ : InfTopHom (∀ p, (N p).Sub ρ) _) _ _).symm.trans
    (congrArg pi_submodule_lift_algebraic_endomorphism_submodule (funext fun p => Finset.inf_apply _ _ p))
end Span

variable {T : Type} [Preorder T] (τ : rank_function_structure_entropy_decomposition_determinant_2 T)

theorem existence_approximate_bound (𝓛 : Finset T) (n : ℝ) : ∃ (M : finite_strict_complete_distance.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), 𝓛.Nonempty → (∀ i, morphism_structure 𝓛 (l i)) →
      finite_strict_complete_distance.theta_log_map (M := M) (matrix_image v fun i => U (l i)) = τ.r n v l := by
  obtain ⟨M, U, hU, -, hlg⟩ := (rank_instance_construction τ 𝓛 n).exists_faithful_embedding
  refine ⟨M, fun l => U l, hU.comp WithTop.coe_mono, fun v l size_param hl => ?_⟩
  have h := hlg (fun i => (l i : WithTop T)) v
  rw [← Finset.sup_univ_eq_iSup] at h
  rw [matrix_image, h, ← valuation_finite_levels_eq_tau_r τ 𝓛 n size_param hl v]
  rfl

theorem exists_monotone_submodule_relation (𝓛 : Finset T) (n : ℝ) : ∃ (M : finite_strict_complete_distance.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ φ ≤ n, ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), τ.sh (-φ) τ.o ∈ 𝓛 →
      (∀ i, l i ∈ 𝓛) →
      M.rel (matrix_image v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l) := by
  obtain ⟨M, U, hU, hlg⟩ := existence_approximate_bound τ 𝓛 n
  refine ⟨M, U, hU, fun φ hφ ρ κ _ _ v l hw hl => ?_⟩
  classical
  set w := τ.sh (-φ) τ.o
  have key : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → T),
      (∀ i, l i ∈ 𝓛) → finite_strict_complete_distance.theta_log_map (M := M) (matrix_image v (fun i => U (l i)) ⊔ (U w).pow ρ) =
        τ.r φ v l + Fintype.card ρ * (n - φ) := by
    intro ρ κ _ _ _ v l hl
    rw [← span_from_cols_decomposition_tau_r_rank_valuation_3, ← τ.rank_additive_in_parameter φ n hφ v l, ← hlg _ _ ⟨w, hw⟩]
    · congr 2
      funext i
      cases i <;> rfl
    · rintro (i | i)
      exacts [⟨⟨_, hl i⟩, le_rfl⟩, ⟨⟨_, hw⟩, le_rfl⟩]
  have hw1 : finite_strict_complete_distance.theta_log_map (M := M) (U w) = n - φ := by
    have h := key (ρ := Unit) (κ := Empty) (fun _ e => e.elim) (fun e => e.elim) (fun e => e.elim)
    have hr := τ.eval_empty_index_matrix φ (fun (_ : Unit) (e : Empty) => (e.elim : ℤ)) fun e => (e.elim : T)
    simpa [matrix_image, hr, finite_strict_complete_distance.sub_measure_pow_scaling] using h
  rw [finite_strict_complete_distance.rel_eq_ofReal_rel, valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_3, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold, key v l hl, finite_strict_complete_distance.sub_measure_pow_scaling, hw1,
    add_sub_cancel_right]

end entropy_decomposition_determinant.tau_r_rank_valuation
