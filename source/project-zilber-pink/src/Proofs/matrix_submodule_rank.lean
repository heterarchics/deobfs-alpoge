module

public import Proofs.ultrafilter_limit_structure
public import Proofs.bounded_linear_equivalence
public import Proofs.submodule_lattice_preserve
public import Proofs.indicator_matrix_lattice
public import Proofs.lipschitz_valuation_extension

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

section Sums
variable {K : Type} [Field K] {M N P : finite_strict_complete_distance.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev matrix_sup_submodule (t : Matrix κ ι K) (A : ι → M.Sub Unit) : M.Sub κ :=
  ⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun k => t k i) (A i)

private theorem submodule_antisymm_by_rank {μ : Type} [Fintype μ] {A B : M.Sub μ} (h : A ≤ B)
    (h' : finite_strict_complete_distance.theta_log_map B = finite_strict_complete_distance.theta_log_map A) : A = B :=
  h.eq_or_lt.resolve_right fun hlt => (finite_strict_complete_distance.val_strictMono_x hlt).ne' h'

omit [Fintype ι] in
theorem rank_monotone_under_map (c : finite_strict_complete_distance.chain_transfer_class M N) (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    finite_strict_complete_distance.theta_log_map (matrix_sup_submodule t fun i => c.to_onnf_abbrev Unit (A i)) ≤ finite_strict_complete_distance.theta_log_map (matrix_sup_submodule t A) := by
  rw [← c.length_preserved_by_graded κ (matrix_sup_submodule t A)]
  refine finite_strict_complete_distance.val_strictMono_x.monotone (iSup_le fun i => (c.map_le _ (A i)).trans ((c.to_onnf_abbrev κ).mono ?_))
  exact le_iSup (fun j => matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun k => t k j) (A j)) i

omit [Fintype ι] in
theorem rank_invariant_under_submatrix_probabilistic_independence_bounds_3 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (r : κ' ≃ κ) (s : ι' ≃ ι)
    (t : Matrix κ ι K) (A : ι → M.Sub Unit) :
    finite_strict_complete_distance.theta_log_map (matrix_sup_submodule (t.submatrix r s) (A ∘ s)) = finite_strict_complete_distance.theta_log_map (matrix_sup_submodule t A) := by
  classical
  have hsum : matrix_sup_submodule (t.submatrix r s) (A ∘ s) = (matrix_sup_submodule t A).map (ite_choice K r) := by
    rw [matrix_sup_submodule, matrix_sup_submodule, finite_strict_complete_distance.map_sup_commutes, ← s.surjective.iSup_comp]
    refine iSup_congr fun i => ?_
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
    congr 1
    ext k' u
    simp [ite_choice, Matrix.mul_apply]
  have generic_point_eq : ite_choice K r.symm * ite_choice K r = 1 := by rw [diagonal_matrix_mul, r.self_comp_symm, diagonal_matrix_id]
  rw [hsum, finite_strict_complete_distance.rank_map_decomposition (ite_choice K r) (matrix_sup_submodule t A), matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_bot_preimage_eq_bot generic_point_eq, inf_bot_eq, finite_strict_complete_distance.rank_bot_zero,
    add_zero]

theorem hom_agrees_on_generated_submodule (c : finite_strict_complete_distance.chain_transfer_class M N) (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ ι [Fintype ι] (A : M.Sub ι), finite_strict_complete_distance.theta_log_map (M := N) (φ.app ι A) = finite_strict_complete_distance.theta_log_map A)
    {𝒰 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U = c.to_onnf_abbrev Unit U) {A : M.Sub κ}
    (hA : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 κ A) : φ.app κ A = c.to_onnf_abbrev κ A := by
  induction hA with
  | gen hU => exact h _ hU
  | bot ι => rw [matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_bot_hom_submodule_lattice_action_3, finite_strict_complete_distance.chain_transfer_class.determinant_bot_eq_bot]
  | inf _ _ hA hB =>
    refine (submodule_antisymm_by_rank ?_ (by rw [hφ, c.length_preserved_by_graded])).symm
    rw [φ.hom_map_inf_hom_submodule_lattice_action_3, hA, hB]
    exact le_inf ((c.to_onnf_abbrev _).mono inf_le_left) ((c.to_onnf_abbrev _).mono inf_le_right)
  | sup _ _ hA hB =>
    refine submodule_antisymm_by_rank ?_ (by rw [hφ, c.length_preserved_by_graded])
    rw [φ.hom_map_sup_hom_submodule_lattice_action_3, hA, hB]
    exact sup_le ((c.to_onnf_abbrev _).mono le_sup_left) ((c.to_onnf_abbrev _).mono le_sup_right)
  | map t _ hA =>
    exact submodule_antisymm_by_rank (by rw [φ.eval_map_commutes_group_action_estimates, hA]; exact c.map_le t _) (by rw [hφ, c.length_preserved_by_graded])
  | comap t _ hB =>
    exact (submodule_antisymm_by_rank (by rw [φ.reindex_t_app, hB]; exact c.le_comap t _) (by rw [hφ, c.length_preserved_by_graded])).symm

theorem exists_hom_extending_rank_preserving_map (c : finite_strict_complete_distance.chain_transfer_class M N) {𝒰 : Set (M.Sub Unit)} (top : ⊤ ∈ 𝒰)
    (hgen : ∀ κ [Fintype κ], M.compatible_subring_structure 𝒰 κ = Set.univ)
    (h : ∀ (m n : ℕ) (t : Matrix (Fin m) (Fin n) K) (A : Fin n → M.Sub Unit), (∀ i, A i ∈ 𝒰) →
      finite_strict_complete_distance.theta_log_map (matrix_sup_submodule t fun i => c.to_onnf_abbrev Unit (A i)) = finite_strict_complete_distance.theta_log_map (matrix_sup_submodule t A)) :
    ∃ φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4, ∀ κ [Fintype κ] (A : M.Sub κ), φ.app κ A = c.to_onnf_abbrev κ A := by
  classical
  let V : Option 𝒰 → M.Sub Unit := fun o => o.elim ⊤ Subtype.val
  obtain ⟨φ, h_good_limit, hφ⟩ := finite_strict_complete_distance.ultrapower_hom_exists M N V (fun o => c.to_onnf_abbrev Unit (V o)) rfl (c.quotient_top_decomposition Unit)
    (fun ι _ => Set.eq_univ_of_univ_subset ((hgen ι).ge.trans (finite_strict_complete_distance.compatible_subring_structure.mono fun u hu =>
      finite_strict_complete_distance.cover_membership_implies_cover_op (.gen ⟨some ⟨u, hu⟩, rfl⟩))))
    fun {ι κ} _ _ a t => by
      let e := (Fintype.equivFin ι).symm
      let f := (Fintype.equivFin κ).symm
      have hl := h _ _ (t.submatrix f e) (fun i => V (a (e i))) fun i => by
        rcases a (e i) with _ | ⟨u, hu⟩; exacts [top, hu]
      exact (rank_invariant_under_submatrix_probabilistic_independence_bounds_3 f e t fun i => V (a i)).symm.trans
        (hl.symm.trans (rank_invariant_under_submatrix_probabilistic_independence_bounds_3 f e t fun i => c.to_onnf_abbrev Unit (V (a i))))
  refine ⟨φ, fun κ _ A => valued_lattice.lipschitz_extension_to_linear (s := {B | matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 κ B}) (f := φ.app κ)
    (g := c.to_onnf_abbrev κ) (fun A => (hgen κ).ge (Set.mem_univ A)) (fun A B => (finite_strict_complete_distance.lattice_join_preservation φ (hφ κ) A B).le)
    (valued_lattice.monotone_lipschitz_distance_bound (c.to_onnf_abbrev κ).monotone fun A B _ => by
      simp only [finite_strict_complete_distance.val_unfold, c.length_preserved_by_graded, le_refl])
    (fun B hB => hom_agrees_on_generated_submodule c φ hφ (fun U hU => h_good_limit (some ⟨U, hU⟩)) hB) A⟩

abbrev matrix_submodule_data (M : finite_strict_complete_distance.{0} K) : Type := Σ m n : ℕ, Matrix (Fin m) (Fin n) K × (Fin n → M.Sub Unit)
def rank_of_matrix_submodule_pair (d : finite_strict_complete_distance.chain_transfer_class M N) (q : matrix_submodule_data M) : ℝ :=
  finite_strict_complete_distance.theta_log_map (matrix_sup_submodule q.2.2.1 fun i => d.to_onnf_abbrev Unit (q.2.2.2 i))

variable {I : Type} {𝒰 : Ultrafilter I} {N' : I → finite_strict_complete_distance.{0} K} {Ω : finite_strict_complete_distance.{0} K} (U : ultrafilter_limit_structure_probabilistic_independence_bounds_3 𝒰 N' Ω)
theorem ultrafilter_limit_structure_probabilistic_independence_bounds_3.cls_commutes_with_matrix_sup (t : Matrix κ ι K) (A : ι → ∀ i, (N' i).Sub Unit) :
    U.cls κ (fun i => matrix_sup_submodule t fun k => A k i) = matrix_sup_submodule t fun k => U.cls Unit (A k) := by
  classical
  have key : ∀ (B : ι → ∀ i, (N' i).Sub κ) (s : Finset ι),
      U.cls κ (fun i => s.sup fun k => B k i) = s.sup fun k => U.cls κ (B k) := by
    intro B s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using U.ultraproduct_cls_bot κ
    | insert k s _ ih => simp only [Finset.sup_insert]; rw [U.ultraproduct_map_preserves_sup, ih]
  simp only [matrix_sup_submodule, ← Finset.sup_univ_eq_iSup]
  rw [key]
  exact congrArg _ (funext fun k => U.ultraproduct_map_commutes_with_linear_map _ _)

end Sums

variable {K : Type} [Field K] {G : Type} [Group G]

theorem ultrafilter_limit_exists_probabilistic_independence_bounds_3 (O : equivariant_module K G) {I : Type} (𝒰 : Ultrafilter I) (O' : I → equivariant_module K G)
    (d : ∀ i, equivariant_matroid_morphism O.a (O' i).a) : ∃ (Ω : equivariant_module K G) (D : equivariant_matroid_morphism O.a Ω.a),
      (∀ x x', (∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((d i).to_module_map x) ((d i).to_module_map x')) → step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (D.to_module_map x) (D.to_module_map x')) ∧
      ∀ q, Tendsto (fun i => rank_of_matrix_submodule_pair (d i).tochain_transfer_class q) 𝒰 (𝓝 (rank_of_matrix_submodule_pair D.tochain_transfer_class q)) := by
  have house_one_le_one_house_function_and_theta_polynomials : ∀ i, (O' i).M.lift_sum_formula = 1 := fun i => (O' i).one
  obtain ⟨Ω, ⟨U⟩⟩ := limit_exists_for_unit_rank 𝒰 (fun i => (O' i).M) house_one_le_one_house_function_and_theta_polynomials
  obtain ⟨a, ha⟩ := U.pi_group_action_lift house_one_le_one_house_function_and_theta_polynomials (fun _ => ⊤) (fun _ => .of_forall fun _ => Subgroup.mem_top _)
    fun i => (O' i).a.comp (⊤ : Subgroup G).subtype
  obtain ⟨D, hgr, h_filter_eq⟩ := U.exists_ultra_limit_morphism house_one_le_one_house_function_and_theta_polynomials Set.univ Filter.univ_mem fun i _ => (d i).tochain_transfer_class
  have hD : ∀ ι [Fintype ι] (S : O.M.Sub ι), D.to_onnf_abbrev ι S = U.cls ι fun i => (d i).to_onnf_abbrev ι S :=
    fun ι _ S => hgr ι S (fun i => (d i).to_onnf_abbrev ι S) fun _ _ => rfl
  refine ⟨⟨Ω, a, U.lift_sum_formula house_one_le_one_house_function_and_theta_polynomials⟩, ⟨D, fun g ι _ S => ?_⟩, fun y y' hy => ?_, fun q => ?_⟩
  · rw [hD, hD]
    exact ha g ι _ _ (.of_forall fun i => ⟨Subgroup.mem_top g, (d i).r_equivariance_under_sl2z g ι S⟩)
  · obtain ⟨ht, e⟩ := h_filter_eq y _ fun _ _ => rfl
    obtain ⟨ht', e'⟩ := h_filter_eq y' _ fun _ _ => rfl
    have hz := U.lim_smul house_one_le_one_house_function_and_theta_polynomials 0 ht
    simp only [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] at hz
    show D.to_module_map y ⊞₂ D.to_module_map y' = 0
    rw [e, e', ← U.lim_add_x house_one_le_one_house_function_and_theta_polynomials ht ht', ← hz]
    exact congrArg _ (funext hy)
  · obtain ⟨m, n, t, A⟩ := q
    simp only [rank_of_matrix_submodule_pair, hD Unit]
    rw [← U.cls_commutes_with_matrix_sup t fun k i => (d i).to_onnf_abbrev Unit (A k), U.ultralimit_map_preserves_rank]
    refine tendsto_to_supremum 𝒰 (C := m) (.of_forall fun i => abs_le.2 ⟨(neg_nonpos.2 m.cast_nonneg).trans
      ENNReal.toReal_nonneg, (finite_strict_complete_distance.val_strictMono_x.monotone le_top).trans_eq ?_⟩)
    rw [finite_strict_complete_distance.rank_top_formula, house_one_le_one_house_function_and_theta_polynomials]
    simp

theorem directed_limit_exists_probabilistic_independence_bounds_3 (O : equivariant_module K G) {I : Type} [Nonempty I] (O' : I → equivariant_module K G)
    (d : ∀ i, equivariant_matroid_morphism O.a (O' i).a) (dir : Directed (· ≥ ·) fun i => rank_of_matrix_submodule_pair (d i).tochain_transfer_class) :
    ∃ (Ω : equivariant_module K G) (D : equivariant_matroid_morphism O.a Ω.a),
      (∀ x x', (∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((d i).to_module_map x) ((d i).to_module_map x')) → step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (D.to_module_map x) (D.to_module_map x')) ∧
      ∀ i, rank_of_matrix_submodule_pair D.tochain_transfer_class ≤ rank_of_matrix_submodule_pair (d i).tochain_transfer_class := by
  let L := fun i => rank_of_matrix_submodule_pair (d i).tochain_transfer_class
  let F : Filter I := ⨅ i, 𝓟 {j | L j ≤ L i}
  have : F.NeBot := by
    refine iInf_neBot_of_directed' (fun i i' => ?_)
      fun i => principal_neBot_iff.2 ⟨i, le_refl (L i)⟩
    obtain ⟨k, hk, hk'⟩ := dir i i'
    exact ⟨k, principal_mono.2 fun j hj => le_trans hj hk,
      principal_mono.2 fun j hj => le_trans hj hk'⟩
  obtain ⟨Ω, D, h_le_two_s_minus_t, hlim⟩ := ultrafilter_limit_exists_probabilistic_independence_bounds_3 O (Ultrafilter.of F) O' d
  refine ⟨Ω, D, h_le_two_s_minus_t, fun i q => le_of_tendsto (hlim q) ?_⟩
  exact mem_of_superset (Ultrafilter.of_le F (mem_iInf_of_mem i (mem_principal_self _)))
    fun j (hj : L j ≤ L i) => hj q

private theorem chain_has_greatest_lower_bound {α : Type*} [Preorder α] (s : Set α) (ne : s.Nonempty)
    (h : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ r ∈ s, ∀ z ∈ c, r ≤ z) :
    ∃ m ∈ s, ∀ y ∈ s, y ≤ m → m ≤ y := by
  obtain ⟨x, hx⟩ := ne
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ (α := αᵒᵈ) s (fun c hc hch y hy => h c hc hch y hy) x hx
  exact ⟨m, hm.1, fun y hy integrality_result => hm.2 hy integrality_result⟩

theorem separation_with_rank_stabilization (O : equivariant_module K G) {J : Type} (x x' : J → O.M.F)
    (h : ∀ j, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (x j) (x' j)) :
    ∃ (O₁ : equivariant_module K G) (d : equivariant_matroid_morphism O.a O₁.a), (∀ j, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map (x j)) (d.to_module_map (x' j))) ∧
      ∀ (O₂ : equivariant_module K G) (c : equivariant_matroid_morphism O₁.a O₂.a),
        (∀ j, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (c.to_module_map (d.to_module_map (x j))) (c.to_module_map (d.to_module_map (x' j)))) →
        rank_of_matrix_submodule_pair (d.trans c).tochain_transfer_class = rank_of_matrix_submodule_pair d.tochain_transfer_class := by
  let S : Set (matrix_submodule_data O.M → ℝ) := {f | ∃ (O₁ : equivariant_module K G) (d : equivariant_matroid_morphism O.a O₁.a),
    (∀ j, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map (x j)) (d.to_module_map (x' j))) ∧ rank_of_matrix_submodule_pair d.tochain_transfer_class = f}
  obtain ⟨f, ⟨O₁, d, hd, rfl⟩, exists_orthogonal_nilpotent_element⟩ := chain_has_greatest_lower_bound S ⟨_, O, (equivariant_morphism_structure.identity_2 O.a).map_gen_x, h, rfl⟩
    fun c hc hch y hy => by
    choose O' d hd e using fun z : c => hc z.2
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    have dir : Directed (· ≥ ·) fun z : c => rank_of_matrix_submodule_pair (d z).tochain_transfer_class := by
      simp only [e]
      exact hch.directedOn.directed_val
    obtain ⟨Ω, D, h_le_two_s_minus_t, hle⟩ := directed_limit_exists_probabilistic_independence_bounds_3 O O' d dir
    exact ⟨_, ⟨Ω, D, fun j => h_le_two_s_minus_t _ _ fun z => hd z j, rfl⟩,
      fun z hz => (hle ⟨z, hz⟩).trans_eq (e ⟨z, hz⟩)⟩
  refine ⟨O₁, d, hd, fun O₂ c hc => ?_⟩
  have hle : rank_of_matrix_submodule_pair (d.trans c).tochain_transfer_class ≤ rank_of_matrix_submodule_pair d.tochain_transfer_class := fun q =>
    rank_monotone_under_map c.tochain_transfer_class q.2.2.1 fun i => d.to_onnf_abbrev Unit (q.2.2.2 i)
  exact le_antisymm hle (exists_orthogonal_nilpotent_element _ ⟨O₂, d.trans c, hc, rfl⟩ hle)

end entropy_decomposition_determinant.probabilistic_independence_bounds
