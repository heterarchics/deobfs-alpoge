module
public import Proofs.module_map_filtration_bounds
public import Proofs.indicator_matrix_lattice
public import Proofs.empty_module_7
public import Proofs.submodule_invariant_endomorphism

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_step_filtration_foundations
variable {K : Type} [Field K] {M N P : finite_strict_complete_distance.{0} K}

theorem pi_unit_id (A : M.Sub Unit) : (singletons_iInf fun _ : Unit => A) = A := by
  refine (iInf_unique _).trans (matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.trans (Iff.of_eq ?_))
  exact congrArg (· ∈ A.1) (funext fun _ => (mulVec_apply_x _ _ _).trans (by simp))

theorem comp_left_commutes_with_matrix_transform {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] (f : W →ₗ[K] W')
    {ι κ : Type} [Fintype ι] (t : Matrix κ ι K) :
    multiplicative_action_instance W' t ∘ₗ f.compLeft ι = f.compLeft κ ∘ₗ multiplicative_action_instance W t :=
  LinearMap.ext fun x => funext fun k => by simp [mulVec_apply_x, map_sum]

def sub_module_morphism_matrix_step_filtration_foundations.morphism_of_submodule_structures (f : M.W →ₗ[K] N.W)
    (mem : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), A.1.map (f.compLeft ι) ∈ N.D ι)
    (rel : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), B ≤ A → N.rel ⟨_, mem ι A⟩ ⟨_, mem ι B⟩ ≤ M.rel A B) :
    sub_module_morphism_matrix_step_filtration_foundations M N where
  app ι _ := ⟨fun A => ⟨_, mem ι A⟩, fun _ _ h => Submodule.map_mono h⟩
  hom_map_sup_hom_submodule_lattice_action_3 A B := Subtype.ext <| by
    change Submodule.map _ (A ⊔ B).1 = (_ ⊔ _ : N.Sub _).1
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_sup_carrier, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_sup_carrier, Submodule.map_sup]
    rfl
  eval_map_commutes_group_action_estimates t A := Subtype.ext <| by
    refine (Submodule.map_comp _ _ _).symm.trans ?_
    rw [← comp_left_commutes_with_matrix_transform, Submodule.map_comp]
    rfl
  minimizer_stability {ι} _ A B h := by
    rw [← finite_strict_complete_distance.rel_toReal_eq_rank_diff h, ← finite_strict_complete_distance.rel_toReal_eq_rank_diff (Submodule.map_mono h)]
    exact ENNReal.toReal_mono (finite_strict_complete_distance.rel_C_L_finite _ _) (rel ι A B h)
  hom_map_bot_hom_submodule_lattice_action_3 ι _ := Subtype.ext <| by
    change Submodule.map _ (⊥ : M.Sub ι).1 = (⊥ : N.Sub ι).1
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.map_bot]

section neighborhood_structure
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

omit [Fintype κ] in
theorem quotient_submodule_order_iff {A B : M.Sub κ} {ι : Type} {S T : Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    matroid_structure_entropy_decomposition_determinant_4.lift_submodule_algebraic_endomorphism_submodule A B S ≤ matroid_structure_entropy_decomposition_determinant_4.lift_submodule_algebraic_endomorphism_submodule A B T ↔ S ≤ T := by
  refine ⟨fun h s hs => ?_, fun h _ ⟨hA, hS⟩ => ⟨hA, h hS⟩⟩
  choose v boolean_component_weight using fun i => Submodule.Quotient.mk_surjective _ (s i)
  obtain rfl : (fun i => Submodule.Quotient.mk (v i)) = s := funext boolean_component_weight
  exact (h (x := fun p => (v p.1).1 p.2) ⟨fun i => (v i).2, hs⟩).2

theorem bottom_quotient_membership_characterization {A B : M.Sub κ} (h : B ≤ A) {ι : Type} {x : ι × κ → M.W} :
    x ∈ matroid_structure_entropy_decomposition_determinant_4.lift_submodule_algebraic_endomorphism_submodule A B (⊥ : Submodule K (ι → _)) ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 := by
  refine ⟨fun ⟨_, h0⟩ i => (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun ((Submodule.mem_bot K).1 h0) i),
    fun hB => ⟨fun i => matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 h (hB i), (Submodule.mem_bot K).2 (funext fun i => ?_)⟩⟩
  exact (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).2 (hB i)

open Classical in
def basis_ring_hom_matrix (ι : Type) (t : Matrix κ' κ K) : Matrix (ι × κ') (ι × κ) K :=
  fun p q => if q.1 = p.1 then t p.2 q.2 else 0
omit [Fintype κ'] in
theorem map_matrix_index_swap {ι : Type} [Fintype ι] (t : Matrix κ' κ K) (x : ι × κ → M.W) (i : ι) :
    (fun k => multiplicative_action_instance M.W (basis_ring_hom_matrix ι t) x (i, k)) = multiplicative_action_instance M.W t fun k => x (i, k) := by
  funext k
  simp only [mulVec_apply_x, basis_ring_hom_matrix, Fintype.sum_prod_type, ite_smul, zero_smul]
  exact (Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)).trans (by simp)

private def quotient_map_between_submodules {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    (M.tostrict_complete_distance.e_is_idempotent A B hBA (finite_strict_complete_distance.rel_C_L_finite _ _)).W →ₗ[K] (M.tostrict_complete_distance.e_is_idempotent P Q hQP (finite_strict_complete_distance.rel_C_L_finite _ _)).W :=
  Submodule.mapQ _ _ ((multiplicative_action_instance M.W t).restrict fun _ hx => matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 hA (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨_, hx, rfl⟩))
    fun _ hx => matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 hB (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨_, hx, rfl⟩)

theorem quotient_map_characterization {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    ∃ ρ : sub_module_morphism_matrix_step_filtration_foundations (M.tostrict_complete_distance.e_is_idempotent A B hBA (finite_strict_complete_distance.rel_C_L_finite _ _)) (M.tostrict_complete_distance.e_is_idempotent P Q hQP (finite_strict_complete_distance.rel_C_L_finite _ _)),
      ∀ (T) (x : Unit × κ' → M.W), x ∈ matroid_structure_entropy_decomposition_determinant_4.lift_submodule_algebraic_endomorphism_submodule P Q (ρ.app Unit T).1 ↔
        ∃ y ∈ matroid_structure_entropy_decomposition_determinant_4.lift_submodule_algebraic_endomorphism_submodule A B T.1, ((fun k => x ((), k)) - multiplicative_action_instance M.W t fun k => y ((), k)) ∈ Q.1 := by
  set F := quotient_map_between_submodules hBA hQP t hA hB
  have key : ∀ (ι : Type) (S : Submodule K (ι → _)) (x : ι × κ' → M.W), x ∈ matroid_structure_entropy_decomposition_determinant_4.lift_submodule_algebraic_endomorphism_submodule P Q (S.map (F.compLeft ι)) ↔
      ∃ y ∈ matroid_structure_entropy_decomposition_determinant_4.lift_submodule_algebraic_endomorphism_submodule A B S, ∀ i, ((fun k => x (i, k)) - multiplicative_action_instance M.W t fun k => y (i, k)) ∈ Q.1 := by
    refine fun ι S x => ⟨fun ⟨hx, s, hs, he⟩ => ?_, fun ⟨y, ⟨hy, hs⟩, hxy⟩ => ?_⟩
    · choose v boolean_component_weight using fun i => Submodule.Quotient.mk_surjective _ (s i)
      obtain rfl : (fun i => Submodule.Quotient.mk (v i)) = s := funext boolean_component_weight
      exact ⟨fun p => (v p.1).1 p.2, ⟨fun i => (v i).2, hs⟩,
        fun i => (Submodule.Quotient.eq (Q.1.comap P.1.subtype)).1 (congrFun he i).symm⟩
    · have hx : ∀ i, (fun k => x (i, k)) ∈ P.1 := fun i => by
        simpa using P.1.add_mem (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 hQP (hxy i)) (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 hA (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨_, hy i, rfl⟩))
      exact ⟨hx, _, hs, funext fun i => ((Submodule.Quotient.eq (Q.1.comap P.1.subtype)).2 (hxy i)).symm⟩
  have eq : ∀ (ι : Type) [Fintype ι] (S : (M.tostrict_complete_distance.e_is_idempotent A B hBA (finite_strict_complete_distance.rel_C_L_finite _ _)).Sub ι),
      matroid_structure_entropy_decomposition_determinant_4.lift_submodule_algebraic_endomorphism_submodule P Q (S.1.map (F.compLeft ι)) = ((strict_complete_distance.lift S).map (basis_ring_hom_matrix ι t) ⊔ Q.row_at_label ι).1 := by
    intro ι _ S
    ext x
    have e : ∀ y i, (fun k => (x - multiplicative_action_instance M.W (basis_ring_hom_matrix ι t) y) (i, k)) = (fun k => x (i, k)) - multiplicative_action_instance M.W t fun k => y (i, k) :=
      fun y i => by rw [← map_matrix_index_swap]; rfl
    rw [key, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_sup_carrier, Submodule.mem_sup]
    refine ⟨fun ⟨y, hy, hxy⟩ => ⟨_, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨y, hy, rfl⟩, _, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_kernel_matrix_iff.2 fun i => e y i ▸ hxy i,
      add_sub_cancel _ _⟩, fun ⟨_, hz, q, hq, hx⟩ => ?_⟩
    obtain ⟨y, hy, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hz
    exact ⟨y, hy, fun i => e y i ▸ (eq_sub_of_add_eq' hx ▸ matroid_structure_entropy_decomposition_determinant_4.Sub.mem_kernel_matrix_iff.1 hq i)⟩
  refine ⟨sub_module_morphism_matrix_step_filtration_foundations.morphism_of_submodule_structures F (fun ι _ S => (congrArg (· ∈ M.D (ι × κ')) (eq ι S)).mpr (Subtype.prop _)) fun ι _ S T _ => ?_,
    fun T x => (key Unit _ x).trans (exists_congr fun _ => and_congr_right fun _ => Unique.forall_iff)⟩
  rw [strict_complete_distance.product_module_rel_eq_lift_rel]
  calc _ = M.rel ((strict_complete_distance.lift S).map (basis_ring_hom_matrix ι t) ⊔ Q.row_at_label ι) ((strict_complete_distance.lift T).map (basis_ring_hom_matrix ι t) ⊔ Q.row_at_label ι) :=
        congrArg₂ _ (Subtype.ext (eq ι S)) (Subtype.ext (eq ι T))
    _ ≤ _ := (M.rel_join_contract _ _ _).trans (M.rel_monotone_map_le _ _ _)
end neighborhood_structure

end entropy_decomposition_determinant.matrix_step_filtration_foundations
