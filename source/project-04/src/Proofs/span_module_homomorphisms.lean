module

public import Proofs.tau_r_valuation_bounds

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.tau_r_rank_valuation
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
universe u

section Span
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem one_matrix_pow [DecidableEq ρ] (V : M.Sub Unit) : matrix_image (1 : Matrix ρ ρ R) (fun _ => V) = V.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ x hx => ?_) fun x hx => ?_
  · obtain ⟨w, hw, rfl⟩ := mem_vector_image_iff.1 hx
    exact mem_sub_pow.2 fun j => V.1.smul_mem _ hw
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine Finset.le_sup (f := fun i => mod_index (fun j => (1 : Matrix ρ ρ R) j i) V) (Finset.mem_univ i) ?_
    refine mem_vector_image_iff.2 ⟨x i, mem_sub_pow.1 hx i, funext fun j => ?_⟩
    simp [Pi.single_apply, Matrix.one_apply]

theorem span_from_cols_decomposition_tau_r_rank_valuation_2 [DecidableEq ρ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (V : M.Sub Unit) :
    matrix_image (Matrix.fromCols v (1 : Matrix ρ ρ R)) (Sum.elim U fun _ => V) = matrix_image v U ⊔ V.pow ρ := by
  rw [← one_matrix_pow, matrix_image, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem span_commutes_with_hom {N : matroid_structure_entropy_decomposition_determinant_2.{u} R} (ψ : M.Hom N) (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    ψ.app ρ (matrix_image v U) = matrix_image v fun i => ψ.app Unit (U i) := by
  simp only [matrix_image, map_finset_sup, Function.comp_def, ψ.hom_commutes_with_smul_span]

variable {I : Type} {N : I → matroid_structure_entropy_decomposition_determinant_2.{u} R}

private theorem span_unique_by_homomorphisms {A : (Sub_prod N).Sub ρ} {S : ∀ p, (N p).Sub ρ}
    (h : ∀ p (π : (Sub_prod N).Hom (N p)), (∀ ι [Fintype ι] S, π.app ι (pi_submodule_lift_algebraic_endomorphism_submodule S) = S p) → π.app ρ A = S p) :
    A = pi_submodule_lift_algebraic_endomorphism_submodule S := by
  obtain ⟨S', rfl⟩ := pi_submodule_lift_bijective.2 A
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨π, hπ⟩ := piLift_proj (N := N) p
  rw [← h p π hπ, hπ]

theorem span_commutes_with_pi_lift (v : Matrix ρ κ R) (U : ∀ p, κ → (N p).Sub Unit) :
    matrix_image v (fun i => pi_submodule_lift_algebraic_endomorphism_submodule fun p => U p i) = pi_submodule_lift_algebraic_endomorphism_submodule fun p => matrix_image v (U p) :=
  span_unique_by_homomorphisms fun p π hπ => by simp only [span_commutes_with_hom, hπ]

theorem pi_lift_pow_commutes (V : ∀ p, (N p).Sub Unit) : (pi_submodule_lift_algebraic_endomorphism_submodule V).pow ρ = pi_submodule_lift_algebraic_endomorphism_submodule fun p => (V p).pow ρ :=
  span_unique_by_homomorphisms fun p π hπ => by simp only [π.hom_commutes_with_pow, hπ]
end Span

variable {T : Type} [Preorder T] (τ : rank_function_structure_entropy_decomposition_determinant_2 T)

theorem bracketing_existence_bound (𝓛 : Finset T) (n : ℝ) : ∃ (M : finite_strict_complete_distance.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), 𝓛.Nonempty → (∀ i, equiv_structure 𝓛 (l i)) →
      finite_strict_complete_distance.log_cubed_bound (M := M) (matrix_image v fun i => U (l i)) = τ.r n v l := by
  obtain ⟨M, U, mono, -, h⟩ := (rank_instance_construction τ 𝓛 n).uniform_rank_formula
  refine ⟨M, fun l => U l, mono.comp WithTop.coe_mono, fun v l size_param hl => ?_⟩
  rw [← rank_finite_valued_equals_r τ 𝓛 n size_param hl v]
  refine Eq.trans (congrArg _ (Subtype.ext ?_)) (h (fun i => (l i : WithTop T)) v)
  rw [finite_strict_complete_distance.sub_sup_val_eq_iSup_val, matrix_image, finset_sup_sub_coe, Finset.sup_univ_eq_iSup]

theorem exists_monotone_span_relation_rank (𝓛 : Finset T) (n : ℝ) : ∃ (M : finite_strict_complete_distance.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ φ ≤ n, ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), τ.sh (-φ) τ.o ∈ 𝓛 →
      (∀ i, l i ∈ 𝓛) →
      M.rel (matrix_image v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l) := by
  classical
  obtain ⟨M, U, mono, h⟩ := bracketing_existence_bound τ 𝓛 n
  refine ⟨M, U, mono, fun φ hφ ρ κ _ _ v l ho hl => ?_⟩
  have quadratic_form_main_multivariable_approximation : ∀ {κ : Type} [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), (∀ i, l i ∈ 𝓛) →
      finite_strict_complete_distance.log_cubed_bound (M := M) (matrix_image v (fun i => U (l i)) ⊔ (U (τ.sh (-φ) τ.o)).pow ρ) =
        τ.r φ v l + Fintype.card ρ * (n - φ) := fun v l hl => by
    rw [← span_from_cols_decomposition_tau_r_rank_valuation_2, ← τ.rank_column_extension_formula φ n hφ, ← h _ _ ⟨_, ho⟩]
    · congr 2
      ext1 (i | j) <;> rfl
    · rintro (i | j)
      exacts [⟨⟨_, hl i⟩, le_rfl⟩, ⟨⟨_, ho⟩, le_rfl⟩]
  have empty := quadratic_form_main_multivariable_approximation (0 : Matrix ρ Empty ℤ) Empty.elim fun i => i.elim
  rw [matrix_image, Finset.univ_eq_empty, Finset.sup_empty, bot_sup_eq, τ.empty_index_sum_is_zero, zero_add] at empty
  rw [finite_strict_complete_distance.rel_eq_ofReal, valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_2, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold, empty]
  exact congrArg _ (sub_eq_of_eq_add (quadratic_form_main_multivariable_approximation v l hl))

end entropy_decomposition_determinant.tau_r_rank_valuation
