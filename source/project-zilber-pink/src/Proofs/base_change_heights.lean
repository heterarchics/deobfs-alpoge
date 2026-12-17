module

public import Proofs.cover_quotient_matroid
public import Proofs.ultraproduct_module_limits
import Proofs.rational_submodule_weight
import Proofs.lattice_approximation_hom

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

structure finite_strict_complete_distance.BaseChange {K K' : Type} [Field K] [Field K'] [Algebra K K'] (M : finite_strict_complete_distance.{u} K)
    (N : finite_strict_complete_distance.{u} K') where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  log_cubed_bound_app : ∀ ι [Fintype ι] A, finite_strict_complete_distance.theta_log_map (app ι A) = finite_strict_complete_distance.theta_log_map A
  eval_map_commutes_group_action_estimates : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap K K'))
  reindex_t_app : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) B,
    app ι (B.preimage_2 t) = (app κ B).preimage_2 (t.map (algebraMap K K'))
  reg : ∀ (F : IntermediateField K K') {n : Type} [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι F) (A : M.Sub ι),
    Fintype.card n * finite_strict_complete_distance.theta_log_map (M := N) ((app ι A).map (t.map F.val)) = finite_strict_complete_distance.theta_log_map (M := M)
      ((matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : n => A).map
        (Matrix.of fun (k : κ × n) (i : ι × n) => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2))
  dense : ∀ ι [Fintype ι] (B : N.Sub ι), ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ)
    (t : Matrix ι κ K'), valued_lattice.D1_lt_d B ((app κ A).map t) < ε

private theorem rel_implies_distance_small {R : Type} [CommRing R] {N : finite_strict_complete_distance.{u} R} {ι : Type} [Fintype ι]
    {C X : N.Sub ι} {ε : ℝ} (h : N.rel X C + N.rel C X < ENNReal.ofReal ε) : valued_lattice.D1_lt_d C X < ε := by
  rw [valued_lattice.dist_eq_rel_add, ← finite_strict_complete_distance.rel_toReal_eq_rel, ← finite_strict_complete_distance.rel_toReal_eq_rel, add_comm,
    ← ENNReal.toReal_add (finite_strict_complete_distance.rel_C_L_finite _ _) (finite_strict_complete_distance.rel_C_L_finite _ _)]
  exact ENNReal.toReal_lt_of_lt_ofReal h

theorem finite_strict_complete_distance.base_change_exists_entropy_decomposition_determinant_3 {K K' : Type} [Field K] [Field K'] [Algebra K K']
    [Algebra.IsAlgebraic K K'] (M : finite_strict_complete_distance.{u} K) :
    ∃ N : finite_strict_complete_distance.{u} K', Nonempty (finite_strict_complete_distance.BaseChange M N) := by
  classical
  obtain ⟨N, φ, hd, hrel⟩ := distance_structure_entropy_decomposition_determinant.exists_hom_preserving_rel (galois_correspondence_rank.relative_volume_measure K' M)
  have hfin : N.rel (⊤ : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) ⊥ ≠ ∞ := by
    rw [← matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_top_hom_submodule_lattice_action_3 φ (ι := Unit), ← matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_bot_hom_submodule_lattice_action_3 φ (ι := Unit), hrel]
    exact galois_correspondence_rank.rel_C_L_finite _ _
  refine ⟨⟨N, hfin⟩, ⟨⟨fun ι _ => (φ.app ι).comp (galois_correspondence_rank.submodule_lattice_hom_to_relative K' M ι), ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro ι _ A
    show (N.rel _ ⊥).toReal = _
    rw [BoundedLatticeHom.comp_apply, ← matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_bot_hom_submodule_lattice_action_3 φ (ι := ι), hrel]
    exact galois_correspondence_rank.relative_volume_bot_eq_vol A
  · intro ι κ _ _ t A
    simp [galois_correspondence_rank.lattice_hom_map_compat, φ.eval_map_commutes_group_action_estimates]
  · intro ι κ _ _ t C
    simp [galois_correspondence_rank.lattice_hom_comap_compat, φ.reindex_t_app]
  · intro F n _ _ b ι κ _ _ t A
    show (_ : ℝ) * (N.rel _ ⊥).toReal = _
    rw [BoundedLatticeHom.comp_apply, ← φ.eval_map_commutes_group_action_estimates, ← matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_bot_hom_submodule_lattice_action_3 φ (ι := κ), hrel]
    exact galois_correspondence_rank.relative_volume_matrix_map_eq b t A
  · intro ι _ C ε hε
    obtain ⟨S, hS⟩ := hd ι C (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    obtain ⟨κ, _, A, t, rfl⟩ := galois_correspondence_rank.submodule_exists_matrix_factorization S
    refine ⟨κ, inferInstance, A, t, ?_⟩
    rw [BoundedLatticeHom.comp_apply, ← φ.eval_map_commutes_group_action_estimates]
    exact rel_implies_distance_small hS

namespace finite_strict_complete_distance.BaseChange
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {M M' : finite_strict_complete_distance.{u} K} {N N' : finite_strict_complete_distance.{u} K'}
  (B : BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem hom_map_quotient_map (A : M.Sub ι) (C : M.Sub κ) :
    B.app _ (A.sum_submodule C) = (B.app ι A).sum_submodule (B.app κ C) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_eq_inf_comap_inl_inr, InfHomClass.map_inf, B.reindex_t_app, B.reindex_t_app, diagonal_matrix_map, diagonal_matrix_map,
    ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_eq_inf_comap_inl_inr]

theorem hom_map_sSup {J : Type} [Fintype J] (A : J → M.Sub ι) :
    B.app _ (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A) = matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j => B.app ι (A j) := by
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.of_special_T, map_finset_inf, Function.comp_def, B.reindex_t_app, diagonal_matrix_map]

variable [Algebra.IsAlgebraic K K']

private theorem base_change_height_congr (B' : BaseChange M' N') (A : M.Sub ι) (A' : M'.Sub ι)
    (t : Matrix κ ι K')
    (h : ∀ (F : IntermediateField K K') (n : ℕ) (b : Module.Basis (Fin n) K F) (s : Matrix κ ι F),
      theta_log_map (M := M) ((matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : Fin n => A).map (galois_correspondence_rank.blockExpand b s)) =
        theta_log_map (M := M') ((matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : Fin n => A').map (galois_correspondence_rank.blockExpand b s))) :
    theta_log_map (M := N) ((B.app ι A).map t) = theta_log_map (M := N') ((B'.app ι A').map t) := by
  classical
  obtain ⟨F, hF, s, -, rfl⟩ := galois_correspondence_rank.exists_finite_dim_extension_matrix_lift t (⊥ : IntermediateField K K')
  let b := Module.finBasis K F
  refine mul_left_cancel₀ (galois_correspondence_rank.card_D_pos b).ne' ?_
  rw [B.reg F b s A, B'.reg F b s A']
  exact h F _ b s

theorem base_change_sup_congr (B' : BaseChange M' N') {T : Type} (U : T → M.Sub Unit) (U' : T → M'.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      theta_log_map (M := M) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun r => t r i) (U (a i))) =
      theta_log_map (M := M') (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    theta_log_map (M := N) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun r => t r i) (B.app Unit (U (a i)))) =
      theta_log_map (M := N') (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun r => t r i) (B'.app Unit (U' (a i)))) := by
  classical
  rw [finite_strict_complete_distance.sup_diagonal_map_eq_map_pi, finite_strict_complete_distance.sup_diagonal_map_eq_map_pi, ← B.hom_map_sSup, ← B'.hom_map_sSup]
  refine base_change_height_congr B B' _ _ _ fun F n b s => ?_
  obtain ⟨s', rfl⟩ : ∃ s' : Matrix ρ κ F, s = Matrix.of fun k (p : Unit × κ) => s' k p.2 :=
    ⟨fun k i => s k ((), i), by ext k ⟨⟨⟩, i⟩; rfl⟩
  rw [galois_correspondence_rank.basis_matrix_sup_eq_iSup, galois_correspondence_rank.basis_matrix_sup_eq_iSup]
  exact h (galois_correspondence_rank.blockExpand b s') fun p => a p.1

theorem congr {T : Type} (U U' : T → M.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K) (a : κ → T),
      theta_log_map (M := M) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun r => t r i) (U (a i))) =
      theta_log_map (M := M) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun r => t r i) (U' (a i))))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ κ K') (a : κ → T) :
    theta_log_map (M := N) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun r => t r i) (B.app Unit (U (a i)))) =
      theta_log_map (M := N) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun r => t r i) (B.app Unit (U' (a i)))) :=
  B.base_change_sup_congr B U U' h t a

theorem base_change_unique_lift_base_change_2_3 (B' : BaseChange M' N') (ψ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4) (hψ : preserves_length ψ) :
    ∃! χ : N.tomatroid_structure_entropy_decomposition_determinant_4.Hom N'.tomatroid_structure_entropy_decomposition_determinant_4, preserves_length χ ∧
      ∀ ι [Fintype ι] A, χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) := by
  classical
  let P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop := fun ι _ C C' =>
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'),
      C = (B.app κ A).map t ∧ C' = (B'.app κ (ψ.app κ A)).map t
  have house_one_le_one_house_function_and_theta_polynomials (ι : Type) [Fintype ι] (A : M.Sub ι) : P ι (B.app ι A) (B'.app ι (ψ.app ι A)) :=
    ⟨ι, inferInstance, A, 1, by simp, by simp⟩
  have hlg {ι : Type} [Fintype ι] {C C'} : P ι C C' → theta_log_map C' = theta_log_map C := by
    rintro ⟨κ, _, A, t, rfl, rfl⟩
    refine (base_change_height_congr B B' A (ψ.app κ A) t fun F n b s => ?_).symm
    rw [← ψ.hom_map_sSup, ← ψ.eval_map_commutes_group_action_estimates]
    exact (hψ _ _).symm
  have hsup {ι : Type} [Fintype ι] {C C' D D'} : P ι C C' → P ι D D' → P ι (C ⊔ D) (C' ⊔ D') := by
    rintro ⟨κ₁, _, A₁, t₁, rfl, rfl⟩ ⟨κ₂, _, A₂, t₂, rfl, rfl⟩
    exact ⟨κ₁ ⊕ κ₂, inferInstance, A₁.sum_submodule A₂, Matrix.fromCols t₁ t₂,
      by rw [B.hom_map_quotient_map, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup],
      by rw [ψ.hom_map_quotient_map, B'.hom_map_quotient_map, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup]⟩
  have is_unit_preserved_under_ring_map {ι κ' : Type} [Fintype ι] [Fintype κ'] (s : Matrix κ' ι K') {C C'} :
      P ι C C' → P κ' (C.map s) (C'.map s) := by
    rintro ⟨κ, _, A, t, rfl, rfl⟩
    exact ⟨κ, inferInstance, A, s * t, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp _ _ _, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp _ _ _⟩
  have h_second_component_12 (ι : Type) [Fintype ι] (C : N.Sub ι) : C ∈ valued_lattice.definable_x {D | ∃ D', P ι D D'} := by
    intro ε hε
    obtain ⟨κ, _, A, t, hd⟩ := B.dense ι C ε hε
    exact ⟨(B.app κ A).map t, ⟨_, κ, inferInstance, A, t, rfl, rfl⟩, hd⟩
  obtain ⟨χ, hχ, h_chi_aeval⟩ := galois_correspondence_rank.natural_transform_from_dense_relation hlg
    (fun ι _ => by simpa using house_one_le_one_house_function_and_theta_polynomials ι ⊤) hsup is_unit_preserved_under_ring_map h_second_component_12
  have chi_app_eq (ι : Type) [Fintype ι] (A : M.Sub ι) : χ.app ι (B.app ι A) = B'.app ι (ψ.app ι A) :=
    h_chi_aeval ι _ _ (house_one_le_one_house_function_and_theta_polynomials ι A)
  refine ⟨χ, ⟨hχ, chi_app_eq⟩, fun χ' ⟨hχ', h_eq_rel_sum⟩ => matroid_structure_entropy_decomposition_determinant_4.Hom.ext fun ι _ C => valued_lattice.edist_eq_zero_implies_eq ?_⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (valued_lattice.dist_nonneg_modular_lattice_metric _ _)
  obtain ⟨κ, _, A, t, hd⟩ := B.dense ι C (ε / 2) (half_pos hε)
  have h₁ := valued_lattice.edist_triangle_inequality (χ'.app ι C) (χ'.app ι ((B.app κ A).map t)) (χ.app ι C)
  rw [hχ'.D1_lt_d, χ'.eval_map_commutes_group_action_estimates, h_eq_rel_sum, ← chi_app_eq, ← χ.eval_map_commutes_group_action_estimates, hχ.D1_lt_d, valued_lattice.dist_comm_modular_lattice_metric_3 _ C] at h₁
  linarith

theorem pi_group_action_lift {G : Type} [Group G] (a : group_action_on_matroid G M) :
    ∃ b : group_action_on_matroid G N, ∀ g ι [Fintype ι] A,
      (b.hom g).app ι (B.app ι A) = B.app ι ((a.hom g).app ι A) := by
  have hE (g : G) := B.base_change_unique_lift_base_change_2_3 B (a.hom g) (a.hom_is_group_hom g)
  choose χ hχ using fun g => (hE g).exists
  have fiber_product_construction : χ 1 = matroid_structure_entropy_decomposition_determinant_4.Hom.identity_is_polynomial_growth N.tomatroid_structure_entropy_decomposition_determinant_4 :=
    (hE 1).unique (hχ 1) ⟨preserves_length.identity_is_polynomial_growth N, fun ι _ A => by rw [matroid_structure_entropy_decomposition_determinant_4.Hom.hom_id_app, a.one]⟩
  have hmul (g h : G) : χ (g * h) = (χ g).comp (χ h) :=
    (hE (g * h)).unique (hχ (g * h)) ⟨(hχ h).1.comp (hχ g).1, fun ι _ A => by
      rw [matroid_structure_entropy_decomposition_determinant_4.Hom.hom_comp_app_hom_submodule_lattice_action_3, (hχ h).2 ι A, (hχ g).2 ι _, a.mul]⟩
  exact ⟨⟨⟨χ, fun ι _ A => by rw [fiber_product_construction, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_id_app], fun g h ι _ A => by
    rw [hmul, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_comp_app_hom_submodule_lattice_action_3]⟩, fun g => (hχ g).1⟩, fun g ι _ A => (hχ g).2 ι A⟩
end finite_strict_complete_distance.BaseChange

end entropy_decomposition_determinant
