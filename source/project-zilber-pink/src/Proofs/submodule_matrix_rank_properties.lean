module
public import Proofs.polynomial_closure_family
public import Proofs.indicator_matrix_lattice
public import Proofs.empty_module_7

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace cocycle_rotation_degree_bounds
open matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem mem_iinf_iff {J : Type} [Fintype J] {A : J → M.Sub ι} {x} : x ∈ (⨅ j, A j).1 ↔ ∀ j, x ∈ (A j).1 := by
  rw [← Finset.inf_univ_eq_iInf, submodule_inf_mem_iff_submodule_lattice_operations_4]; simp

theorem map_sup_commutes {J : Type} (t : Matrix κ ι K) (A : J → M.Sub ι) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.map t (⨆ j, A j : M.Sub ι) = (⨆ j, (A j).map t : M.Sub κ) := finite_strict_complete_distance.map_sup_commutes t A

theorem eq_of_le_and_rank_le_cocycle_rotation_degree_bounds {A B : M.Sub ι} (h : A ≤ B) (h' : theta_log_map B ≤ theta_log_map A) : A = B := rank_antisymm_matroid_filtration_valuation_3 h h'

theorem submodule_map_add_subadditive (s t : Matrix κ ι K) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact sub_sup_mem_iff.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (matrix_vec_mul_add s t x).symm⟩

theorem map_sum_matrix_le {J : Type} (s : Finset J) (t : J → Matrix κ ι K) {A : M.Sub ι} {B : M.Sub κ}
    (h : ∀ j ∈ s, A.map (t j) ≤ B) : A.map (∑ j ∈ s, t j) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (submodule_map_add_subadditive _ _ A).trans (sup_le (h j (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem rank_map_of_ker_trivial {t : Matrix κ ι K} (ht : preimage_2 t (⊥ : M.Sub κ) = ⊥) (A : M.Sub ι) :
    theta_log_map (M := M) (A.map t) = theta_log_map A := by
  rw [eq_comm, rank_map_decomposition t A, ht, inf_bot_eq, rank_bot_zero, add_zero]

theorem ker_invertible_matrix_trivial [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) : preimage_2 t (⊥ : M.Sub ι) = ⊥ :=
  submodule_bot_preimage_eq_bot (Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht))

theorem comap_map_id_of_invertible [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.map t).preimage_2 t = A := by
  rw [sub_comap_map_eq, ker_invertible_matrix_trivial ht, sup_bot_eq]

theorem inverse_map_of_invertible [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    A.preimage_2 t = A.map t⁻¹ :=
  (sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht))
    (Matrix.mul_nonsing_inv t (isUnit_iff_ne_zero.2 ht)) A).symm

theorem map_inverse_map_id [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.preimage_2 t).map t = A := by
  rw [comap_map_of_le_pow, submodule_top_map_eq_top (Matrix.mul_nonsing_inv t (isUnit_iff_ne_zero.2 ht)), top_inf_eq]

theorem rank_decomposition_via_kernel_image {μ : Type} [Fintype μ] {J : Matrix μ κ K} {t : Matrix κ ι K}
    (ht : preimage_2 t (⊥ : M.Sub κ) = ⊥) (left_kernel_of_one_minus_eps : preimage_2 J (⊥ : M.Sub μ) = (⊤ : M.Sub ι).map t) (B : M.Sub κ) :
    theta_log_map B = theta_log_map (M := M) (B.map J) + theta_log_map (M := M) (B.preimage_2 t) := by
  rw [rank_map_decomposition J B, left_kernel_of_one_minus_eps, inf_comm, ← comap_map_of_le_pow, rank_map_of_ker_trivial ht]

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] (f : ∀ j, τ j → ι)

def indexed_comap_iInf (A : ∀ j, M.Sub (τ j)) : M.Sub ι := ⨅ j, (A j).preimage_2 (ite_choice K (f j))

theorem mem_lift_iff_forall_comp {A : ∀ j, M.Sub (τ j)} {x} : x ∈ (indexed_comap_iInf f A).1 ↔ ∀ j, x ∘ f j ∈ (A j).1 :=
  mem_iinf_iff.trans (forall_congr' fun _ => sub_comap_of_linearMap_mem)

theorem indexed_comap_iInf_inf_distributes (A B : ∀ j, M.Sub (τ j)) :
    indexed_comap_iInf f A ⊓ indexed_comap_iInf f B = indexed_comap_iInf f fun j => A j ⊓ B j :=
  sub_ext_submodule_lattice_operations fun x => by simp only [submodule_inf_membership, mem_lift_iff_forall_comp, forall_and]

theorem map_lift_le_of_submatrix_bound {t : Matrix ι κ K} {B : M.Sub κ} {A : ∀ j, M.Sub (τ j)}
    (h : ∀ j, B.map (t.submatrix (f j) id) ≤ A j) : B.map t ≤ indexed_comap_iInf f A := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_lift_iff_forall_comp _).2 fun j => ?_
  convert h j ⟨x, hx, rfl⟩ using 1
  funext k; simp [mulVec_apply_x]

variable {f} (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2)
include hf

omit [Fintype κ] in
theorem linear_map_lift_decompose (t : Matrix κ ι K) (x : ι → M.W) :
    multiplicative_action_instance M.W t x = ∑ j, multiplicative_action_instance M.W (t.submatrix id (f j)) (x ∘ f j) := by
  funext k; simp only [mulVec_apply_x, Finset.sum_apply, Matrix.submatrix_apply, id, Function.comp_apply]
  rw [← (Equiv.ofBijective _ hf).sum_comp, Fintype.sum_sigma]
  rfl

theorem lift_map_le_of_submatrix_bound {t : Matrix κ ι K} {A : ∀ j, M.Sub (τ j)} {B : M.Sub κ}
    (h : ∀ j, (A j).map (t.submatrix id (f j)) ≤ B) : (indexed_comap_iInf f A).map t ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [linear_map_lift_decompose hf]
  exact B.1.sum_mem fun j _ => h j ⟨x ∘ f j, (mem_lift_iff_forall_comp _).1 hx j, rfl⟩

open Classical in
private theorem rank_lift_insert_add (A : ∀ j, M.Sub (τ j)) (s : Finset J) {j : J} (hj : j ∉ s) :
    theta_log_map (indexed_comap_iInf f fun i => if i ∈ insert j s then A i else ⊥) =
      theta_log_map (A j) + theta_log_map (indexed_comap_iInf f fun i => if i ∈ s then A i else ⊥) := by
  have inj : ∀ {a b : J} {k : τ a} {l : τ b}, f a k = f b l → a = b ∧ HEq k l := fun e =>
    Sigma.mk.inj_iff.1 (hf.1 e)
  have joint_condition_transfer : ∀ i, i ≠ j → (if i ∈ insert j s then A i else ⊥) = (if i ∈ s then A i else ⊥) :=
    fun i hij => by simp [Finset.mem_insert, hij]
  have hasFDeriv_im_of_hasDerivAt : (indexed_comap_iInf f fun i => if i ∈ insert j s then A i else ⊥).map (ite_choice K (f j)) = A j := by
    refine le_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [reindex_map_apply_eq_comp]; simpa using (mem_lift_iff_forall_comp _).1 hx j
    let x : ι → M.W := fun i => if h : ∃ k, f j k = i then y h.choose else 0
    have xj : x ∘ f j = y := funext fun k => by
      have h : ∃ k', f j k' = f j k := ⟨k, rfl⟩
      simpa [x, h] using congrArg y (eq_of_heq (inj h.choose_spec).2)
    have x0 : ∀ i, i ≠ j → x ∘ f i = 0 := fun i hij => funext fun k => by
      simp only [x, Function.comp_apply, Pi.zero_apply, dite_eq_right_iff]
      exact fun ⟨_, e⟩ => absurd (inj e).1.symm hij
    refine sub_map_pi_index_mem_iff.2 ⟨x, (mem_lift_iff_forall_comp _).2 fun i => ?_, xj⟩
    rcases eq_or_ne i j with rfl | hij
    · simpa [xj] using hy
    · simp [x0 i hij]
  have existence_of_differentiable_determinant_function : (indexed_comap_iInf f fun i => if i ∈ insert j s then A i else ⊥) ⊓ preimage_2 (ite_choice K (f j)) ⊥ =
      indexed_comap_iInf f fun i => if i ∈ s then A i else ⊥ := by
    refine sub_ext_submodule_lattice_operations fun x => ?_
    simp only [submodule_inf_membership, mem_lift_iff_forall_comp, sub_comap_of_linearMap_mem, mem_bot_iff_x]
    refine ⟨fun ⟨h, h0⟩ i => ?_, fun h => ⟨fun i => ?_, by simpa [hj] using h j⟩⟩ <;>
      rcases eq_or_ne i j with rfl | hij
    · simp [hj, h0]
    · exact joint_condition_transfer i hij ▸ h i
    · simp [show x ∘ f i = 0 by simpa [hj] using h i]
    · exact (joint_condition_transfer i hij).symm ▸ h i
  rw [rank_map_decomposition (ite_choice K (f j)), hasFDeriv_im_of_hasDerivAt, existence_of_differentiable_determinant_function]

theorem rank_lift_eq_sum (A : ∀ j, M.Sub (τ j)) : theta_log_map (indexed_comap_iInf f A) = ∑ j, theta_log_map (A j) := by
  classical
  have key : ∀ s : Finset J, theta_log_map (indexed_comap_iInf f fun i => if i ∈ s then A i else ⊥) = ∑ j ∈ s, theta_log_map (A j) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      have h0 : (indexed_comap_iInf f fun i => if i ∈ (∅ : Finset J) then A i else ⊥) = ⊥ :=
        bot_unique fun x hx => mem_bot_iff_x.2 <| funext fun i => by
          obtain ⟨⟨a, k⟩, rfl⟩ := hf.2 i
          simpa using congrFun ((mem_lift_iff_forall_comp _).1 hx a) k
      rw [h0, rank_bot_zero, Finset.sum_empty]
    | insert j s hj ih => rw [rank_lift_insert_add hf A s hj, ih, Finset.sum_insert hj]
  simpa using key Finset.univ
end Blocks

section Hom
variable {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
  (hφ : ∀ A : M.Sub Unit, theta_log_map (M := N) (φ.app Unit A) = theta_log_map A)
include hφ

theorem measurable_card_app_eq (A : M.Sub ι) : theta_log_map (M := N) (φ.app ι A) = theta_log_map A := by
  classical
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z : Finset ι → M.Sub ι,
      ∀ s, Z s = (Finset.univ \ s).inf fun k => preimage_2 (ite_choice K fun _ : Unit => k) ⊥ := ⟨_, fun _ => rfl⟩
  have key : ∀ s, theta_log_map (M := N) (φ.app ι (A ⊓ Z s)) = theta_log_map (A ⊓ Z s) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      have h0 : Z ∅ = ⊥ := by
        rw [one_point_weighted_sum_probabilistic_independence_bounds, Finset.sdiff_empty]
        exact bot_unique fun x hx => mem_bot_iff_x.2 <| funext fun k =>
          congrFun (mem_bot_iff_x.1 (sub_comap_of_linearMap_mem.1 (submodule_inf_mem_iff_submodule_lattice_operations_4.1 hx k (Finset.mem_univ k)))) ()
      rw [h0, inf_bot_eq, φ.hom_map_bot_hom_submodule_lattice_action_3, rank_bot_zero, rank_bot_zero]
    | insert i s hi ih =>
      have hs : Finset.univ \ s = insert i (Finset.univ \ insert i s) := by
        ext k; by_cases hk : k = i <;> simp [hk, hi]
      have hY : A ⊓ Z (insert i s) ⊓ preimage_2 (ite_choice K fun _ : Unit => i) ⊥ = A ⊓ Z s := by
        rw [one_point_weighted_sum_probabilistic_independence_bounds s, hs, Finset.inf_insert, ← one_point_weighted_sum_probabilistic_independence_bounds, inf_comm (preimage_2 _ _) (Z _), inf_assoc]
      calc theta_log_map (M := N) (φ.app ι (A ⊓ Z (insert i s)))
          = theta_log_map (M := N) (φ.app Unit ((A ⊓ Z (insert i s)).map (ite_choice K fun _ : Unit => i))) +
              theta_log_map (M := N) (φ.app ι (A ⊓ Z (insert i s) ⊓ preimage_2 (ite_choice K fun _ : Unit => i) ⊥)) := by
            rw [φ.eval_map_commutes_group_action_estimates, φ.hom_map_inf_hom_submodule_lattice_action_3 (A ⊓ Z (insert i s)), φ.reindex_t_app, φ.hom_map_bot_hom_submodule_lattice_action_3]; exact rank_map_decomposition _ _
        _ = theta_log_map (A ⊓ Z (insert i s)) := by rw [hφ, hY, ih, ← hY, ← rank_map_decomposition]
  simpa [one_point_weighted_sum_probabilistic_independence_bounds] using key Finset.univ

theorem phi_app_iSup {J : Type} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j : M.Sub ι) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  finite_strict_complete_distance.preserves_length.phi_app_iSup (fun _ _ B => measurable_card_app_eq φ hφ B) A
end Hom

end cocycle_rotation_degree_bounds
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
