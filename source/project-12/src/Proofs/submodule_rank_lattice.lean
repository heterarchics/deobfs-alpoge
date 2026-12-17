module

public import Proofs.polynomial_closure_family
public import Proofs.indicator_matrix_submodule
public import Proofs.empty_module_17

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace cocycle_rotation_degree_bounds
open matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem mem_iInf_iff_forall_mem {J : Type} [Fintype J] {A : J → M.Sub ι} {x} : x ∈ (⨅ j, A j).1 ↔ ∀ j, x ∈ (A j).1 := by
  rw [← Finset.inf_univ_eq_iInf]
  exact submodule_inf_mem_iff_submodule_lattice_operations_3.trans (by simp)

theorem map_iSup_commutes {J : Type} (t : Matrix κ ι K) (A : J → M.Sub ι) :
    matroid_structure_entropy_decomposition_determinant_2.Sub.map t (⨆ j, A j : M.Sub ι) = (⨆ j, (A j).map t : M.Sub κ) :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub κ) (map_comap_galois_connection t)

theorem submodule_antisymm_via_rank {A B : M.Sub ι} (h : A ≤ B) (h' : log_cubed_bound B ≤ log_cubed_bound A) : A = B :=
  valued_lattice.val_antisymm (L := M.Sub ι) h h'

theorem map_add_le_sup_cocycle_rotation_degree_bounds (s t : Matrix κ ι K) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact submodule_sup_mem_iff.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (mulVec_add_2 s t x).symm⟩

theorem map_finset_sum_le_cocycle_rotation_degree_bounds {J : Type} (s : Finset J) (t : J → Matrix κ ι K) {A : M.Sub ι} {B : M.Sub κ}
    (h : ∀ j ∈ s, A.map (t j) ≤ B) : A.map (∑ j ∈ s, t j) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (map_add_le_sup_cocycle_rotation_degree_bounds _ _ A).trans (sup_le (h j (Finset.mem_insert_self j s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem rank_map_eq_rank_of_ker_trivial {t : Matrix κ ι K} (ht : reindex_T t (⊥ : M.Sub κ) = ⊥) (A : M.Sub ι) :
    log_cubed_bound (M := M) (A.map t) = log_cubed_bound A := by
  rw [entropy_map_add_comap t A, ht, inf_bot_eq, val_bot_eq_zero_matroid_filtration_valuation, add_zero]

theorem ker_injective_matrix_is_bot [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) : reindex_T t (⊥ : M.Sub ι) = ⊥ :=
  sub_comap_bot_eq_bot (Matrix.nonsing_inv_mul t ht.isUnit)

theorem comap_map_id_of_invertible [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.map t).reindex_T t = A := by
  rw [sub_comap_map, ker_injective_matrix_is_bot ht, sup_bot_eq]

theorem comap_eq_map_inv_of_invertible [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    A.reindex_T t = A.map t⁻¹ :=
  (sub_map_eq_comap_of_inverse_submodule_lattice_operations_2 (Matrix.nonsing_inv_mul t ht.isUnit) (Matrix.mul_nonsing_inv t ht.isUnit) A).symm

theorem map_comap_id_of_invertible [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.reindex_T t).map t = A := by
  rw [comap_eq_map_inv_of_invertible ht, sub_map_map, Matrix.mul_nonsing_inv t ht.isUnit, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]

theorem rank_decomposition_via_kernel_image {μ : Type} [Fintype μ] {J : Matrix μ κ K} {t : Matrix κ ι K}
    (ht : reindex_T t (⊥ : M.Sub κ) = ⊥) (left_kernel_of_one_minus_eps : reindex_T J (⊥ : M.Sub μ) = (⊤ : M.Sub ι).map t) (B : M.Sub κ) :
    log_cubed_bound B = log_cubed_bound (M := M) (B.map J) + log_cubed_bound (M := M) (B.reindex_T t) := by
  rw [entropy_map_add_comap J B, left_kernel_of_one_minus_eps, inf_comm, ← sub_map_comap, rank_map_eq_rank_of_ker_trivial ht]

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] (f : ∀ j, τ j → ι)

def indexed_comap_iInf (A : ∀ j, M.Sub (τ j)) : M.Sub ι := ⨅ j, (A j).reindex_T (pick_element K (f j))

theorem mem_indexed_comap_iInf_iff {A : ∀ j, M.Sub (τ j)} {x} : x ∈ (indexed_comap_iInf f A).1 ↔ ∀ j, x ∘ f j ∈ (A j).1 := by
  simp only [indexed_comap_iInf, mem_iInf_iff_forall_mem, sub_comap_of_linearMap_mem]

theorem indexed_comap_iInf_inf_distributes (A B : ∀ j, M.Sub (τ j)) :
    indexed_comap_iInf f A ⊓ indexed_comap_iInf f B = indexed_comap_iInf f fun j => A j ⊓ B j :=
  sub_ext_iff_mem fun x => by simp only [mem_submodule_inf_iff, mem_indexed_comap_iInf_iff, forall_and]

theorem map_sup_le_of_submatrix_le {t : Matrix ι κ K} {B : M.Sub κ} {A : ∀ j, M.Sub (τ j)}
    (h : ∀ j, B.map (t.submatrix (f j) id) ≤ A j) : B.map t ≤ indexed_comap_iInf f A := by
  rintro _ ⟨x, hx, rfl⟩
  exact (mem_indexed_comap_iInf_iff f).2 fun j => h j ⟨x, hx, rfl⟩

variable {f} (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2)
include hf

omit [Fintype κ] in
theorem linear_map_submatrix_decomposition (t : Matrix κ ι K) (x : ι → M.W) :
    base_tag_true M.W t x = ∑ j, base_tag_true M.W (t.submatrix id (f j)) (x ∘ f j) := by
  funext k
  rw [Finset.sum_apply, mulVec_apply_x, ← hf.sum_comp, Fintype.sum_sigma]
  rfl

theorem sup_map_le_of_submatrix_map_le {t : Matrix κ ι K} {A : ∀ j, M.Sub (τ j)} {B : M.Sub κ}
    (h : ∀ j, (A j).map (t.submatrix id (f j)) ≤ B) : (indexed_comap_iInf f A).map t ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [linear_map_submatrix_decomposition hf]
  exact B.1.sum_mem fun j _ => h j ⟨_, (mem_indexed_comap_iInf_iff f).1 hx j, rfl⟩

open Classical in
private theorem rank_insert_decomposition (A : ∀ j, M.Sub (τ j)) (s : Finset J) {j : J} (hj : j ∉ s) :
    log_cubed_bound (indexed_comap_iInf f fun i => if i ∈ insert j s then A i else ⊥) =
      log_cubed_bound (A j) + log_cubed_bound (indexed_comap_iInf f fun i => if i ∈ s then A i else ⊥) := by
  rw [entropy_map_add_comap (pick_element K (f j))]
  congr 2
  · refine le_antisymm (sub_map_le_iff_le_comap.2 fun x hx => sub_comap_of_linearMap_mem.2 ?_) fun y hy => ?_
    · simpa using (mem_indexed_comap_iInf_iff f).1 hx j
    · let e := Equiv.ofBijective _ hf
      let x : ι → M.W := fun i => Pi.single (M := fun i => τ i → M.W) j y (e.symm i).1 (e.symm i).2
      have hx : ∀ i, x ∘ f i = Pi.single (M := fun i => τ i → M.W) j y i := fun i => funext fun a => by
        have : e.symm (f i a) = ⟨i, a⟩ := e.symm_apply_apply ⟨i, a⟩
        simp only [x, Function.comp_apply]
        rw [this]
      refine sub_map_of_linearMap_mem.2 ⟨x, (mem_indexed_comap_iInf_iff f).2 fun i => ?_, by rw [hx, Pi.single_eq_same]⟩
      rw [hx]
      by_cases hi : i = j
      · subst hi
        simpa using hy
      · rw [Pi.single_eq_of_ne hi]
        exact Submodule.zero_mem _
  · refine sub_ext_iff_mem fun x => ?_
    simp only [mem_submodule_inf_iff, mem_indexed_comap_iInf_iff, sub_comap_of_linearMap_mem]
    constructor
    · rintro ⟨h, h'⟩ i
      by_cases hi : i = j
      · subst hi
        simpa [hj] using h'
      · simpa [hi] using h i
    · intro h
      refine ⟨fun i => ?_, by simpa [hj] using h j⟩
      by_cases hi : i = j
      · subst hi
        rw [show x ∘ f i = 0 by simpa [hj] using h i]
        exact Submodule.zero_mem _
      · simpa [hi] using h i

theorem rank_sup_eq_sum_rank (A : ∀ j, M.Sub (τ j)) : log_cubed_bound (indexed_comap_iInf f A) = ∑ j, log_cubed_bound (A j) := by
  classical
  have h : ∀ s : Finset J, log_cubed_bound (indexed_comap_iInf f fun i => if i ∈ s then A i else ⊥) = ∑ j ∈ s, log_cubed_bound (A j) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      have : (indexed_comap_iInf f fun i => (⊥ : M.Sub (τ i))) = ⊥ := le_bot_iff.1 fun x hx => mem_submodule_bot_iff.2 <| funext fun i => by
        obtain ⟨p, rfl⟩ := hf.2 i
        exact congrFun (mem_submodule_bot_iff.1 ((mem_indexed_comap_iInf_iff f).1 hx p.1)) p.2
      simp [this, val_bot_eq_zero_matroid_filtration_valuation]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih]
      convert rank_insert_decomposition hf A s hj
  simpa using h Finset.univ
end Blocks

section Hom
variable {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
  (hφ : ∀ A : M.Sub Unit, log_cubed_bound (M := N) (φ.app Unit A) = log_cubed_bound A)
include hφ

theorem measurable_card_app_eq (A : M.Sub ι) : log_cubed_bound (M := N) (φ.app ι A) = log_cubed_bound A := by
  classical
  have h : ∀ (s : Finset ι) (A : M.Sub ι), (∀ x ∈ A.1, ∀ i ∉ s, x i = 0) → log_cubed_bound (M := N) (φ.app ι A) = log_cubed_bound A := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro A hA
      have : A = ⊥ := le_bot_iff.1 fun x hx => mem_submodule_bot_iff.2 (funext fun i => hA x hx i (by simp))
      rw [this, φ.hom_map_bot_hom_submodule_lattice_action_2, val_bot_eq_zero_matroid_filtration_valuation, val_bot_eq_zero_matroid_filtration_valuation]
    | insert j s _ ih =>
      intro A hA
      rw [entropy_map_add_comap (pick_element K fun _ : Unit => j) A, entropy_map_add_comap (pick_element K fun _ : Unit => j) (φ.app ι A), ← φ.graded_component_homomorphism_compat, hφ,
        ← ih (A ⊓ _), φ.hom_map_inf_hom_submodule_lattice_action_2, φ.reindex_t_app, φ.hom_map_bot_hom_submodule_lattice_action_2]
      intro x hx i hi
      by_cases hij : i = j
      · exact hij ▸ congrFun (mem_submodule_bot_iff.1 (sub_comap_of_linearMap_mem.1 hx.2)) ()
      · exact hA x hx.1 i (by simp [hi, hij])
  exact h Finset.univ A fun _ _ i hi => absurd (Finset.mem_univ i) hi

theorem app_iSup {J : Type} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j : M.Sub ι) = (⨆ j, φ.app ι (A j) : N.Sub ι) := by
  classical
  have hdir : Directed (· ≤ ·) fun s : Finset J => (s.sup A : M.Sub ι) :=
    Monotone.directed_le fun _ _ h => Finset.sup_mono h
  have h := valued_complete_lattice.lipschitz_monotone_commutes_iSup_public (L := M.Sub ι) (L' := N.Sub ι) (f := φ.app ι) (fun _ _ h => φ.mono h)
    (C := 1) (fun x y _ => by simp only [val_unfold, measurable_card_app_eq φ hφ, one_mul, le_refl]) hdir
  have e : ∀ {L : Type} [CompleteLattice L] (B : J → L), ⨆ j, B j = ⨆ s : Finset J, s.sup B := fun B => by
    simp only [Finset.sup_eq_iSup]
    exact iSup_eq_iSup_finset B
  rw [e A, h, e fun j => φ.app ι (A j)]
  exact iSup_congr fun s => map_finset_sup (φ.app ι) s A
end Hom

end cocycle_rotation_degree_bounds
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
