module

public import Proofs.submodule_morphism_bounds
public import Proofs.indicator_matrix_submodule
public import Proofs.empty_module_17
public import Proofs.submodule_invariance

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_step_filtration_foundations
variable {K : Type} [Field K] {M N P : finite_strict_complete_distance.{0} K}

theorem pi_unit_const (A : M.Sub Unit) : (singletons_iInf fun _ : Unit => A) = A :=
  matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => (pi_sub_mem_iff _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem comp_left_matrix_commute {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] (f : W →ₗ[K] W')
    {ι κ : Type} [Fintype ι] (t : Matrix κ ι K) :
    base_tag_true W' t ∘ₗ f.compLeft ι = f.compLeft κ ∘ₗ base_tag_true W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [mulVec_apply_x, map_sum]

def sub_module_morphism_matrix_step_filtration_foundations.degree_preserving_morphism_construction (f : M.W →ₗ[K] N.W)
    (mem : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), A.1.map (f.compLeft ι) ∈ N.D ι)
    (rel : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), B ≤ A → N.rel ⟨_, mem ι A⟩ ⟨_, mem ι B⟩ ≤ M.rel A B) :
    sub_module_morphism_matrix_step_filtration_foundations M N where
  app ι _ := ⟨fun A => ⟨_, mem ι A⟩, fun _ _ h => Submodule.map_mono h⟩
  hom_map_sup_hom_submodule_lattice_action_2 A B := Subtype.ext (Submodule.map_sup _ _ _)
  graded_component_homomorphism_compat t A := Subtype.ext <| by
    change (A.1.map _).map _ = (A.1.map _).map _
    rw [← Submodule.map_comp, ← Submodule.map_comp, comp_left_matrix_commute]
  realized_L_lipschitz {ι} _ A B h := by
    rw [← finite_strict_complete_distance.rel_toReal_eq_rank_sub h, ← finite_strict_complete_distance.rel_toReal_eq_rank_sub (M := N) (Submodule.map_mono h)]
    exact ENNReal.toReal_mono (finite_strict_complete_distance.rank_relation_finite _ _) (rel ι A B h)
  hom_map_bot_hom_submodule_lattice_action_2 ι _ := Subtype.ext (Submodule.map_bot _)

section degree_bound_structure
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

omit [Fintype κ] in
theorem quotient_map_le_iff {A B : M.Sub κ} {ι : Type} {S T : Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule A B S ≤ matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule A B T ↔ S ≤ T := by
  refine ⟨fun h q hq => ?_, fun h x ⟨hx, hS⟩ => ⟨hx, h hS⟩⟩
  choose y hy using fun i => Submodule.Quotient.mk_surjective _ (q i)
  obtain rfl : q = fun i => Submodule.Quotient.mk (y i) := funext fun i => (hy i).symm
  exact (h (show (fun p : ι × κ => (y p.1).1 p.2) ∈ matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule A B S from ⟨fun i => (y i).2, hq⟩)).2

theorem mem_quotient_map_bot_iff {A B : M.Sub κ} (h : B ≤ A) {ι : Type} {x : ι × κ → M.W} :
    x ∈ matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule A B (⊥ : Submodule K (ι → _)) ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 := by
  constructor
  · rintro ⟨hx, h0⟩ i
    exact (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun (show _ = 0 from h0) i)
  · exact fun hx => ⟨fun i => h (hx i), funext fun i => (Submodule.Quotient.mk_eq_zero _).2 (hx i)⟩

open Classical in
def block_diagonal_matrix_matrix_step_filtration_foundations (ι : Type) (t : Matrix κ' κ K) : Matrix (ι × κ') (ι × κ) K :=
  fun p q => if q.1 = p.1 then t p.2 q.2 else 0
omit [Fintype κ'] in
theorem block_diag_matrix_action {ι : Type} [Fintype ι] (t : Matrix κ' κ K) (x : ι × κ → M.W) (i : ι) :
    (fun k => base_tag_true M.W (block_diagonal_matrix_matrix_step_filtration_foundations ι t) x (i, k)) = base_tag_true M.W t fun k => x (i, k) := by
  funext k
  rw [mulVec_apply_x, Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ hj => by simp [block_diagonal_matrix_matrix_step_filtration_foundations, hj]) (by simp)]
  simp [mulVec_apply_x, block_diagonal_matrix_matrix_step_filtration_foundations]

theorem exists_quotient_map_lift {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    ∃ ρ : sub_module_morphism_matrix_step_filtration_foundations (M.tostrict_complete_distance.product_matroid A B hBA (finite_strict_complete_distance.rank_relation_finite _ _)) (M.tostrict_complete_distance.product_matroid P Q hQP (finite_strict_complete_distance.rank_relation_finite _ _)),
      ∀ (T) (x : Unit × κ' → M.W), x ∈ matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule P Q (ρ.app Unit T).1 ↔
        ∃ y ∈ matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule A B T.1, ((fun k => x ((), k)) - base_tag_true M.W t fun k => y ((), k)) ∈ Q.1 := by
  let g : A.1 →ₗ[K] P.1 := ((base_tag_true M.W t).domRestrict A.1).codRestrict P.1 fun a => hA ⟨a.1, a.2, rfl⟩
  let f : (A.1 ⧸ B.1.comap A.1.subtype) →ₗ[K] (P.1 ⧸ Q.1.comap P.1.subtype) :=
    Submodule.mapQ _ _ g fun a ha => hB ⟨a.1, ha, rfl⟩
  have key : ∀ (ι : Type) [Fintype ι] (T : Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)),
      matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule P Q (T.map (f.compLeft ι)) = (matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule A B T).map (base_tag_true M.W (block_diagonal_matrix_matrix_step_filtration_foundations ι t)) ⊔ matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule P Q ⊥ := by
    intro ι _ T
    refine le_antisymm ?_ (sup_le ?_ (quotient_map_le_iff.2 bot_le))
    · rintro x ⟨hx, q, hq, e⟩
      choose y hy using fun i => Submodule.Quotient.mk_surjective _ (q i)
      obtain rfl : q = fun i => Submodule.Quotient.mk (y i) := funext fun i => (hy i).symm
      refine Submodule.mem_sup.2 ⟨_, ⟨fun p => (y p.1).1 p.2, ⟨fun i => (y i).2, hq⟩, rfl⟩,
        x - base_tag_true M.W (block_diagonal_matrix_matrix_step_filtration_foundations ι t) fun p => (y p.1).1 p.2, (mem_quotient_map_bot_iff hQP).2 fun i => ?_, add_sub_cancel _ _⟩
      have := (Submodule.Quotient.eq _).1 (show Submodule.Quotient.mk _ = Submodule.Quotient.mk (g (y i)) from
        (congrFun e i).symm)
      have e' := block_diag_matrix_action t (fun p => (y p.1).1 p.2) i
      change ((fun k => x (i, k)) - fun k => base_tag_true M.W (block_diagonal_matrix_matrix_step_filtration_foundations ι t) (fun p => (y p.1).1 p.2) (i, k)) ∈ Q.1
      rw [e']
      exact this
    · rintro _ ⟨y, ⟨hy, hT⟩, rfl⟩
      refine ⟨fun i => block_diag_matrix_action t y i ▸ hA ⟨_, hy i, rfl⟩, _, hT, funext fun i => ?_⟩
      exact congrArg Submodule.Quotient.mk (Subtype.ext (block_diag_matrix_action t y i).symm)
  have mem : ∀ (ι : Type) [Fintype ι] (T : (M.tostrict_complete_distance.product_matroid A B hBA (finite_strict_complete_distance.rank_relation_finite _ _)).Sub ι),
      T.1.map (f.compLeft ι) ∈ (M.tostrict_complete_distance.product_matroid P Q hQP (finite_strict_complete_distance.rank_relation_finite _ _)).D ι := fun ι _ T => by
    have := M.sup_mem (M.map_mem (block_diagonal_matrix_matrix_step_filtration_foundations ι t) T.2) ((matroid_structure_entropy_decomposition_determinant_2.product_matroid P Q hQP).bot_mem ι)
    exact (congrArg (· ∈ M.D (ι × κ')) (key ι T.1)).mpr this
  refine ⟨sub_module_morphism_matrix_step_filtration_foundations.degree_preserving_morphism_construction f mem fun ι _ T T' _ => ?_, fun T x => ?_⟩
  · let O : M.Sub (ι × κ') := ⟨matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule P Q ⊥, (matroid_structure_entropy_decomposition_determinant_2.product_matroid P Q hQP).bot_mem ι⟩
    have := (M.rel_join_le _ _ O).trans (M.rel_le_of_monotone_val_preserving (block_diagonal_matrix_matrix_step_filtration_foundations ι t) ⟨matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule A B T.1, T.2⟩ ⟨matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule A B T'.1, T'.2⟩)
    refine le_of_eq_of_le ?_ this
    exact congrArg₂ M.rel (Subtype.ext (key ι T.1)) (Subtype.ext (key ι T'.1))
  · refine (iff_of_eq (congrArg (x ∈ ·) (key Unit T.1))).trans ⟨fun hx => ?_, fun ⟨y, hy, hx⟩ => ?_⟩
    · obtain ⟨_, ⟨y, hy, rfl⟩, c, hc, rfl⟩ := Submodule.mem_sup.1 hx
      refine ⟨y, hy, ?_⟩
      rw [← block_diag_matrix_action]
      convert (mem_quotient_map_bot_iff hQP).1 hc () using 1
      funext k
      simp
    · refine Submodule.mem_sup.2 ⟨_, ⟨y, hy, rfl⟩, x - base_tag_true M.W (block_diagonal_matrix_matrix_step_filtration_foundations Unit t) y,
        (mem_quotient_map_bot_iff hQP).2 fun i => ?_, add_sub_cancel _ _⟩
      rw [← block_diag_matrix_action] at hx
      exact hx
end degree_bound_structure

end entropy_decomposition_determinant.matrix_step_filtration_foundations
