module

public import Proofs.scaled_product_modules
public import Proofs.empty_module_7

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u
variable {R : Type} [CommRing R] {ι ι' : Type}

open Classical in
def block_diagonal_matrix_entropy_decomposition_determinant (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if q.2 = p.2 then t p.1 q.1 else 0

section Module
variable {W : Type u} [AddCommGroup W] [Module R W] {κ : Type}

def curry_submodule_order_iso : Submodule R (ι → κ → W) ≃o Submodule R (ι × κ → W) :=
  (Submodule.orderIsoMapComap (LinearEquiv.curry R W ι κ)).symm

theorem curry_submodule_membership {A : Submodule R (ι → κ → W)} {x : ι × κ → W} :
    x ∈ curry_submodule_order_iso A ↔ (fun i k => x (i, k)) ∈ A := Iff.rfl

variable [Fintype ι] [Fintype κ]

theorem curried_matrix_mul_commute (t : Matrix ι' ι R) (x : ι × κ → W) :
    (fun j k => multiplicative_action_instance W (block_diagonal_matrix_entropy_decomposition_determinant κ t) x (j, k)) = multiplicative_action_instance (κ → W) t fun i k => x (i, k) := by
  funext j k
  classical
  simp [mulVec_apply_x, block_diagonal_matrix_entropy_decomposition_determinant, Finset.sum_apply, Fintype.sum_prod_type, ite_smul]

theorem flatten_commutes_comap (t : Matrix ι' ι R) (B : Submodule R (ι' → κ → W)) :
    curry_submodule_order_iso (B.comap (multiplicative_action_instance (κ → W) t)) = (curry_submodule_order_iso B).comap (multiplicative_action_instance W (block_diagonal_matrix_entropy_decomposition_determinant κ t)) := by
  ext x
  simp only [curry_submodule_membership, Submodule.mem_comap, curried_matrix_mul_commute]

theorem flatten_commutes_map (t : Matrix ι' ι R) (A : Submodule R (ι → κ → W)) :
    curry_submodule_order_iso (A.map (multiplicative_action_instance (κ → W) t)) = (curry_submodule_order_iso A).map (multiplicative_action_instance W (block_diagonal_matrix_entropy_decomposition_determinant κ t)) := by
  ext x
  simp only [curry_submodule_membership, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact ⟨fun p => y p.1 p.2, hy, funext fun (j, k) =>
      congrFun (congrFun ((curried_matrix_mul_commute t fun p => y p.1 p.2).trans hyx) j) k⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, (curried_matrix_mul_commute t z).symm⟩
end Module

namespace matroid_structure_entropy_decomposition_determinant_4
variable (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (κ : Type) [Fintype κ]

theorem flat_galois_connection_bot_mem : DistinguishedSubmoduleSet R (κ → M.W) fun ι => {A | curry_submodule_order_iso A ∈ M.D (ι × κ)} where
  bot_mem ι _ := by simpa using M.bot_mem _
  inf_mem hA hB := by simpa using M.inf_mem hA hB
  sup_mem hA hB := by simpa using M.sup_mem hA hB
  map_mem t _ hA := by simpa [flatten_commutes_map] using M.map_mem _ hA
  mem_comap_of_mem_valuation_subring t _ hB := by simpa [flatten_commutes_comap] using M.mem_comap_of_mem_valuation_subring _ hB

def exists_homomorphism_with_evaluation_property : matroid_structure_entropy_decomposition_determinant_4.{u} R := of_exists_and_bound (κ → M.W) (fun ι => {A | curry_submodule_order_iso A ∈ M.D (ι × κ)}) (flat_galois_connection_bot_mem M κ)

variable {M κ} [Fintype ι] [Fintype ι']

def flat : (M.exists_homomorphism_with_evaluation_property κ).Sub ι ≃o M.Sub (ι × κ) where
  toFun A := ⟨curry_submodule_order_iso (W := M.W) A.1, A.2⟩
  invFun B := ⟨(curry_submodule_order_iso (W := M.W)).symm B.1, 
    (congrArg (· ∈ M.D _) (curry_submodule_order_iso.apply_symm_apply B.1)).mpr B.2⟩
  left_inv A := Subtype.ext (curry_submodule_order_iso.symm_apply_apply A.1)
  right_inv B := Subtype.ext (curry_submodule_order_iso.apply_symm_apply B.1)
  map_rel_iff' := curry_submodule_order_iso.le_iff_le

theorem mem_comap_sum_map_iff {A : (M.exists_homomorphism_with_evaluation_property κ).Sub ι} {x : ι × κ → M.W} :
    x ∈ (flat A).1 ↔ (fun i k => x (i, k)) ∈ A.1 := Iff.rfl

theorem flat_symm_mem_iff {B : M.Sub (ι × κ)} {x : ι → κ → M.W} :
    x ∈ (flat.symm B : (M.exists_homomorphism_with_evaluation_property κ).Sub ι).1 ↔ (fun p : ι × κ => x p.1 p.2) ∈ B.1 := by
  simpa using (mem_comap_sum_map_iff (A := flat.symm B) (x := fun p : ι × κ => x p.1 p.2)).symm

theorem flat_map_eq (t : Matrix ι' ι R) (A : (M.exists_homomorphism_with_evaluation_property κ).Sub ι) :
    flat (A.map t) = (flat A).map (block_diagonal_matrix_entropy_decomposition_determinant κ t) :=
  Subtype.ext (flatten_commutes_map t A.1)

theorem flat_comap_eq (t : Matrix ι' ι R) (B : (M.exists_homomorphism_with_evaluation_property κ).Sub ι') :
    flat (B.preimage_2 t) = (flat B).preimage_2 (block_diagonal_matrix_entropy_decomposition_determinant κ t) :=
  Subtype.ext (flatten_commutes_comap t B.1)

def diagonal_submodule (κ : Type) [Fintype κ] (A : M.Sub ι) : (M.exists_homomorphism_with_evaluation_property κ).Sub ι :=
  flat.symm (Sub.iInf_mem_x fun _ : κ => A)

theorem flat_diagonal_submodule_eq (A : M.Sub ι) : flat (diagonal_submodule κ A) = Sub.iInf_mem_x fun _ : κ => A :=
  flat.apply_symm_apply _

theorem diagonal_submodule_mem_iff {A : M.Sub ι} {x : ι → κ → M.W} :
    x ∈ (diagonal_submodule κ A).1 ↔ ∀ k, (fun i => x i k) ∈ A.1 := by
  rw [diagonal_submodule, flat_symm_mem_iff, Sub.mem_sub_iSup]

omit [Fintype κ] [Fintype ι'] in
theorem matrix_mul_slice_commute (t : Matrix ι' ι R) (x : ι → κ → M.W) (k : κ) :
    (fun j => multiplicative_action_instance (κ → M.W) t x j k) = multiplicative_action_instance M.W t fun i => x i k := by
  funext j
  simp only [mulVec_apply_x, Finset.sum_apply, Pi.smul_apply]

theorem diagonal_submodule_comap_eq (t : Matrix ι' ι R) (B : M.Sub ι') :
    diagonal_submodule κ (B.preimage_2 t) = (diagonal_submodule κ B).preimage_2 t := by
  ext x
  exact diagonal_submodule_mem_iff.trans ((Sub.mem_preimage_iff_x.trans diagonal_submodule_mem_iff).trans (forall_congr' fun k =>
    (congrArg (· ∈ B.1) (matrix_mul_slice_commute t x k)).to_iff.trans Sub.mem_preimage_iff_x.symm)).symm

theorem diagonal_submodule_map_eq (t : Matrix ι' ι R) (A : M.Sub ι) :
    diagonal_submodule κ (A.map t) = (diagonal_submodule κ A).map t := by
  refine Sub.ext fun x => ⟨fun h => ?_, fun h => ?_⟩
  · choose y hy hyx using fun k => Sub.mem_map_iff_exists.mp (diagonal_submodule_mem_iff.mp h k)
    refine Sub.mem_map_iff_exists.mpr ⟨fun i k => y k i, diagonal_submodule_mem_iff.mpr hy, ?_⟩
    exact funext fun j => funext fun k =>
      (congrFun (matrix_mul_slice_commute t (fun i k => y k i) k) j).trans (congrFun (hyx k) j)
  · obtain ⟨z, hz, rfl⟩ := Sub.mem_map_iff_exists.mp h
    exact diagonal_submodule_mem_iff.mpr fun k =>
      Sub.mem_map_iff_exists.mpr ⟨_, diagonal_submodule_mem_iff.mp hz k, (matrix_mul_slice_commute t z k).symm⟩

def lattice_hom_from_flat (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (κ : Type) [Fintype κ] : M.Hom (M.exists_homomorphism_with_evaluation_property κ) where
  app _ _ :=
    { toFun := diagonal_submodule κ
      map_sup' A B := flat.injective <| by simp [flat_diagonal_submodule_eq, Sub.pi_sup_distrib]
      map_inf' A B := flat.injective <| by simp [flat_diagonal_submodule_eq, Sub.pi_inf_distrib]
      map_top' := flat.injective <| by simp [flat_diagonal_submodule_eq]
      map_bot' := flat.injective <| by simp [flat_diagonal_submodule_eq] }
  eval_map_commutes_group_action_estimates := diagonal_submodule_map_eq
  reindex_t_app := diagonal_submodule_comap_eq
end matroid_structure_entropy_decomposition_determinant_4

namespace finite_strict_complete_distance
variable (M : finite_strict_complete_distance.{u} R) (κ : Type) [Fintype κ]
open matroid_structure_entropy_decomposition_determinant_4

theorem rel_on_flat_is_well_defined : distance_axioms_entropy_decomposition_determinant (M.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property κ) fun A B => M.rel (flat A) (flat B) where
  rel_zero_of_le h := M.rel_zero_of_le (flat.monotone h)
  rel_inf_eq_rel A B := by simpa using M.rel_inf_eq_rel (flat A) (flat B)
  rel_add hCB hBA := M.rel_add (flat.monotone hCB) (flat.monotone hBA)
  rel_map t A B := by simpa [flat_map_eq, flat_comap_eq] using M.rel_map (block_diagonal_matrix_entropy_decomposition_determinant κ t) (flat A) (flat B)

theorem rel_on_flat_is_strict :
    strict_complete_finite_distance (distance_structure_entropy_decomposition_determinant.of_exists_and_bound (M.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property κ) (fun A B => M.rel (flat A) (flat B))
      (rel_on_flat_is_well_defined M κ)) where
  strict h := flat.le_iff_le.mp (M.strict h)
  complete :=
    { up := fun A hA h => by
        obtain ⟨B, h1, h2⟩ := M.complete.up (fun n => flat (A n)) (flat.monotone.comp hA) h
        rw [← flat.apply_symm_apply B] at h1 h2
        exact ⟨_, h1, h2⟩
      down := fun A hA h => by
        obtain ⟨B, h1, h2⟩ :=
          M.complete.down (fun n => flat (A n)) (flat.monotone.comp_antitone hA) h
        rw [← flat.apply_symm_apply B] at h1 h2
        exact ⟨_, h1, h2⟩ }
  fin := finite_strict_complete_distance.rel_C_L_finite _ _

def exists_homomorphism_with_evaluation_property : finite_strict_complete_distance.{u} R :=
  finite_strict_complete_distance.of_exists_and_bound (distance_structure_entropy_decomposition_determinant.of_exists_and_bound (M.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property κ) (fun A B => M.rel (flat A) (flat B)) (rel_on_flat_is_well_defined M κ))
    (rel_on_flat_is_strict M κ)

variable {M κ} [Fintype ι]

theorem flat_commutes (A : (M.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property κ).Sub ι) : theta_log_map (M := M.exists_homomorphism_with_evaluation_property κ) A = theta_log_map (M := M) (flat A) :=
  congrArg (fun B => (M.rel (flat A) B).toReal) flat.map_bot
end finite_strict_complete_distance
end entropy_decomposition_determinant
