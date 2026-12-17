module

public import Proofs.distance_structure_axioms
public import Proofs.submodule_decomposition_factorization
public import Proofs.indicator_matrix_lattice

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.ultrafilter_limit_completeness
universe u
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

variable {R : Type} [CommRing R] (M : distance_structure_entropy_decomposition_determinant.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_self_zero_ultrafilter_limit_completeness (A : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : M.rel A A = 0 := M.rel_zero_of_le le_rfl

theorem rel_sup_right_eq_submodule_relation_properties (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have h := M.rel_map (1 : Matrix ι ι R) A B
  rwa [Sub.map_one_eq_self, Sub.sub_comap_one_eq_self_matrix_split_and_selection] at h

theorem rel_meet_congr {A B B' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_inf_eq_rel A B, h, M.rel_inf_eq_rel]

theorem rel_mono_left_modular_lattice_metric_3 {A A' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : A ≤ A') (B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    M.rel A B ≤ M.rel A' B := by
  rw [← rel_sup_right_eq_submodule_relation_properties M A B, ← rel_sup_right_eq_submodule_relation_properties M A' B, M.rel_add le_sup_right (sup_le_sup_right h B)]
  exact le_add_self

theorem rel_antitone_right_submodule_relation_properties (A : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) {B B' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : B ≤ B') :
    M.rel A B' ≤ M.rel A B := by
  rw [← M.rel_inf_eq_rel A B, ← M.rel_inf_eq_rel A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem equivalence_preserves_inequality {A A' B B' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) :
    M.rel A B ≤ M.rel A' B' :=
  (rel_mono_left_modular_lattice_metric_3 M hA B).trans (rel_antitone_right_submodule_relation_properties M A' hB)

theorem rel_triangle_ineq (A B C : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := by
  calc M.rel A C ≤ M.rel A (A ⊓ B ⊓ C) := rel_antitone_right_submodule_relation_properties M A inf_le_right
    _ = M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ B ⊓ C) := M.rel_add inf_le_left inf_le_left
    _ = M.rel A B + M.rel (A ⊓ B) C := by rw [M.rel_inf_eq_rel, M.rel_inf_eq_rel]
    _ ≤ M.rel A B + M.rel B C := add_le_add le_rfl (rel_mono_left_modular_lattice_metric_3 M inf_le_right C)

theorem rel_meet_contract (A B C : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := by
  rw [rel_meet_congr M (by rw [← inf_inf_distrib_right, inf_right_comm] : A ⊓ C ⊓ (B ⊓ C) = A ⊓ C ⊓ B)]
  exact rel_mono_left_modular_lattice_metric_3 M inf_le_left B

theorem rel_join_contract (A B C : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := by
  calc _ ≤ M.rel (A ⊔ (B ⊔ C)) (B ⊔ C) := rel_mono_left_modular_lattice_metric_3 M (sup_le_sup_left le_sup_right A) _
    _ = M.rel A (B ⊔ C) := rel_sup_right_eq_submodule_relation_properties M _ _
    _ ≤ M.rel A B := rel_antitone_right_submodule_relation_properties M A le_sup_left

theorem rel_sup_add_le (A A' B B' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (rel_triangle_ineq M _ (A' ⊔ B) _).trans (add_le_add (rel_join_contract M A A' B) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact rel_join_contract M B B' A'

theorem rel_inf_add_le (A A' B B' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (rel_triangle_ineq M _ (A' ⊓ B) _).trans (add_le_add (rel_meet_contract M A A' B) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact rel_meet_contract M B B' A'

theorem rel_map_commutation (t : Matrix κ ι R) (A : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.preimage_2 t) :=
  (rel_sup_right_eq_submodule_relation_properties M _ _).symm.trans (M.rel_map t A B)

theorem rel_monotone_map_le (t : Matrix κ ι R) (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    M.rel (A.map t) (B.map t) ≤ M.rel A B := by
  rw [rel_map_commutation]
  exact rel_antitone_right_submodule_relation_properties M A (Sub.submodule_le_preimage_map t B)

theorem rel_monotone_under_map (t : Matrix κ ι R) (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) :
    M.rel (A.preimage_2 t) (B.preimage_2 t) ≤ M.rel A B := by
  rw [← rel_map_commutation]
  exact rel_mono_left_modular_lattice_metric_3 M (Sub.submodule_preimage_map_le t A) B

theorem rel_equiv_eq (e : κ ≃ ι) (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) :
    M.rel (A.preimage_2 (ite_choice R e)) (B.preimage_2 (ite_choice R e)) = M.rel A B := by
  have key : ∀ C : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ, (C.preimage_2 (ite_choice R e)).preimage_2 (ite_choice R e.symm) = C := fun C => by
    ext x
    rw [Sub.sub_comap_of_linearMap_mem, Sub.sub_comap_of_linearMap_mem, Function.comp_assoc, e.symm_comp_self,
      Function.comp_id]
  refine le_antisymm (rel_monotone_under_map M _ A B) ?_
  have h := rel_monotone_under_map M (ite_choice R e.symm) (A.preimage_2 (ite_choice R e)) (B.preimage_2 (ite_choice R e))
  rwa [key, key] at h

theorem pi_map_fst_col_eq {J : Type} [Fintype J] {N : matroid_structure_entropy_decomposition_determinant_4.{u} R} (C : J → N.Sub ι) (j : J) :
    (Sub.iInf_mem_x C).map (ite_choice R fun i => (i, j)) = C j := by
  classical
  ext y
  rw [Sub.sub_map_pi_index_mem_iff]
  refine ⟨fun ⟨x, hx, e⟩ => e ▸ Sub.mem_sub_iSup.1 hx j, fun hy => ⟨fun p => if p.2 = j then y p.1 else 0,
    Sub.mem_sub_iSup.2 fun j' => ?_, by ext; simp⟩⟩
  by_cases h : j' = j
  · subst h
    simpa using hy
  · simp only [h, ↓reduceIte]
    exact (C j').1.zero_mem

theorem pi_inf_on_finset_mem {J : Type} [Fintype J] [DecidableEq J] {N : matroid_structure_entropy_decomposition_determinant_4.{u} R}
    {A B : J → N.Sub ι} {s : Finset J} {x} :
    x ∈ (Sub.iInf_mem_x fun j => if j ∈ s then A j ⊓ B j else A j).1 ↔
      x ∈ (Sub.iInf_mem_x A).1 ∧ ∀ j ∈ s, (fun i => x (i, j)) ∈ (B j).1 := by
  simp only [Sub.mem_sub_iSup, ← forall_and]
  refine forall_congr' fun j => ?_
  split_ifs with hs <;> simp [hs]

theorem rel_pi_inf_on_finset {J : Type} [Fintype J] [DecidableEq J] (A B : J → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι)
    (s : Finset J) :
    M.rel (Sub.iInf_mem_x A) (Sub.iInf_mem_x fun j => if j ∈ s then A j ⊓ B j else A j) =
      ∑ j ∈ s, M.rel (A j) (B j) := by
  induction s using Finset.induction_on with
  | empty => simp [rel_self_zero_ultrafilter_limit_completeness]
  | @insert a s ha ih =>
    set P : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub (ι × J) := Sub.iInf_mem_x fun j => if j ∈ s then A j ⊓ B j else A j with hP
    have h_k_g_snd : (Sub.iInf_mem_x fun j => if j ∈ insert a s then A j ⊓ B j else A j) =
        P ⊓ (B a).preimage_2 (ite_choice R fun i => (i, a)) := by
      ext x
      rw [hP]
      simp only [Sub.submodule_inf_membership, pi_inf_on_finset_mem, Sub.sub_comap_of_linearMap_mem, Finset.forall_mem_insert,
        Function.comp_def]
      tauto
    have shift_span_pair_third : P ≤ Sub.iInf_mem_x A := Sub.sub_supr_monotone fun j => by split_ifs <;> simp
    have is_unit_preserved_under_ring_map : P.map (ite_choice R fun i => (i, a)) = A a := by
      rw [hP, pi_map_fst_col_eq]
      simp [ha]
    rw [Finset.sum_insert ha, h_k_g_snd, M.rel_add inf_le_left shift_span_pair_third, ih, M.rel_inf_eq_rel, ← rel_map_commutation, is_unit_preserved_under_ring_map,
      add_comm]

theorem rel_pi_eq_sum_submodule_relation_properties {J : Type} [Fintype J] (A B : J → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    M.rel (Sub.iInf_mem_x A) (Sub.iInf_mem_x B) = ∑ j, M.rel (A j) (B j) := by
  classical
  simpa [Sub.pi_inf_distrib, M.rel_inf_eq_rel] using rel_pi_inf_on_finset M A B Finset.univ

theorem rel_scaled_by_card (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) :
    M.rel (A.row_at_label ι) (B.row_at_label ι) = Fintype.card ι * M.rel A B := by
  refine (rel_equiv_eq M (Equiv.prodComm κ ι) _ _).trans ((rel_pi_eq_sum_submodule_relation_properties M _ _).trans ?_)
  simp

theorem rel_pow_eq_card_mul_ultrafilter_limit_completeness_3 (ι : Type) [Fintype ι] (U V : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) :
    M.rel (U.pow ι) (V.pow ι) = Fintype.card ι * M.rel U V := by
  have hp : ∀ X : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit,
      X.pow ι = (Sub.iInf_mem_x fun _ : ι => X).preimage_2 (ite_choice R (Equiv.punitProd ι)) := fun X => by
    ext x
    simp [Sub.mem_sub_iSup, Sub.mem_sub_pow]
  rw [hp, hp, rel_equiv_eq, rel_pi_eq_sum_submodule_relation_properties]
  simp

private theorem coprime_map_inl_eq {N : matroid_structure_entropy_decomposition_determinant_4.{u} R} (A : N.Sub ι) (B : N.Sub κ) :
    (A.sum_submodule B).map (ite_choice R (Sum.inl : ι → ι ⊕ κ)) = A := by
  ext y
  rw [Sub.sub_map_pi_index_mem_iff]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ (Sub.mem_sub_sup.1 hx).1,
    fun hy => ⟨Sum.elim y 0, Sub.mem_sub_sup.2 ⟨hy, B.1.zero_mem⟩, rfl⟩⟩

private theorem coprime_map_inr_eq {N : matroid_structure_entropy_decomposition_determinant_4.{u} R} (A : N.Sub ι) (B : N.Sub κ) :
    (A.sum_submodule B).map (ite_choice R (Sum.inr : κ → ι ⊕ κ)) = B := by
  ext y
  rw [Sub.sub_map_pi_index_mem_iff]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ (Sub.mem_sub_sup.1 hx).2,
    fun hy => ⟨Sum.elim 0 y, Sub.mem_sub_sup.2 ⟨A.1.zero_mem, hy⟩, rfl⟩⟩

private theorem coprime_bot_top_eq {N : matroid_structure_entropy_decomposition_determinant_4.{u} R} :
    (⊥ : N.Sub ι).preimage_2 (ite_choice R (Sum.inl : ι → ι ⊕ κ)) = (⊥ : N.Sub ι).sum_submodule (⊤ : N.Sub κ) := by
  rw [Sub.sub_sup_eq_inf_comap_inl_inr, Sub.sub_comap_top, inf_top_eq]

private theorem bot_inr_eq_top_comap_bot {N : matroid_structure_entropy_decomposition_determinant_4.{u} R} :
    (⊥ : N.Sub κ).preimage_2 (ite_choice R (Sum.inr : κ → ι ⊕ κ)) = (⊤ : N.Sub ι).sum_submodule (⊥ : N.Sub κ) := by
  rw [Sub.sub_sup_eq_inf_comap_inl_inr, Sub.sub_comap_top, top_inf_eq]

theorem rel_join_bot_add (A : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) :
    M.rel (A.sum_submodule B) ⊥ = M.rel A ⊥ + M.rel B ⊥ := by
  have h1 : M.rel (A.sum_submodule B) ((⊥ : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι).sum_submodule B) = M.rel A ⊥ := by
    rw [rel_meet_congr M (B' := (⊥ : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι).preimage_2 (ite_choice R Sum.inl))
      (by rw [coprime_bot_top_eq, Sub.tensor_inf_distrib, Sub.tensor_inf_distrib]; simp), ← rel_map_commutation, coprime_map_inl_eq]
  have h2 : M.rel ((⊥ : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι).sum_submodule B) ⊥ = M.rel B ⊥ := by
    rw [rel_meet_congr M (B' := (⊥ : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ).preimage_2 (ite_choice R Sum.inr))
      (by rw [bot_inr_eq_top_comap_bot, Sub.tensor_inf_distrib]; simp), ← rel_map_commutation, coprime_map_inr_eq]
  rw [M.rel_add bot_le (Sub.sub_sup_monotone bot_le le_rfl), h1, h2]

theorem rel_map_comap_eq {g : (ι → M.W) →ₗ[R] (κ → M.W)} {Γ : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub (ι ⊕ κ)}
    (hΓ : ∀ x, x ∈ Γ.1 ↔ (fun k => x (.inr k)) = g fun i => x (.inl i))
    {A B' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} {A' B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} (hA : A'.1 = A.1.map g)
    (hB : B'.1 = B.1.comap g) : M.rel A' B = M.rel A B' := by
  obtain ⟨G, hG⟩ : ∃ G : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub (ι ⊕ κ),
      G = Γ ⊓ A.preimage_2 (ite_choice R (Sum.inl : ι → ι ⊕ κ)) := ⟨_, rfl⟩
  have h1 : A' = G.map (ite_choice R (Sum.inr : κ → ι ⊕ κ)) := by
    ext y
    rw [hA, Submodule.mem_map, Sub.sub_map_pi_index_mem_iff, hG]
    exact ⟨fun ⟨x, hx, e⟩ =>
        ⟨Sum.elim x (g x), Sub.submodule_inf_membership.2 ⟨(hΓ _).2 rfl, Sub.sub_comap_of_linearMap_mem.2 hx⟩, e⟩,
      fun ⟨z, hz, e⟩ => ⟨_, Sub.sub_comap_of_linearMap_mem.1 (Sub.submodule_inf_membership.1 hz).2,
        ((hΓ z).1 (Sub.submodule_inf_membership.1 hz).1).symm.trans e⟩⟩
  have h2 : A = G.map (ite_choice R (Sum.inl : ι → ι ⊕ κ)) := by
    ext y
    rw [Sub.sub_map_pi_index_mem_iff, hG]
    exact ⟨fun hy => ⟨Sum.elim y (g y), Sub.submodule_inf_membership.2 ⟨(hΓ _).2 rfl, Sub.sub_comap_of_linearMap_mem.2 hy⟩, rfl⟩,
      fun ⟨z, hz, e⟩ => e ▸ Sub.sub_comap_of_linearMap_mem.1 (Sub.submodule_inf_membership.1 hz).2⟩
  have h3 : G ⊓ B'.preimage_2 (ite_choice R (Sum.inl : ι → ι ⊕ κ)) =
      G ⊓ B.preimage_2 (ite_choice R (Sum.inr : κ → ι ⊕ κ)) := by
    ext z
    rw [hG]
    simp only [Sub.submodule_inf_membership, Sub.sub_comap_of_linearMap_mem, hB, Submodule.mem_comap]
    exact and_congr_right fun h => by rw [show z ∘ Sum.inr = g (z ∘ Sum.inl) from (hΓ z).1 h.1]
  calc M.rel A' B = M.rel (G.map (ite_choice R (Sum.inr : κ → ι ⊕ κ))) B := by rw [h1]
    _ = M.rel G (B.preimage_2 (ite_choice R (Sum.inr : κ → ι ⊕ κ))) := rel_map_commutation M   _ _ _
    _ = M.rel G (B'.preimage_2 (ite_choice R (Sum.inl : ι → ι ⊕ κ))) := rel_meet_congr M h3.symm
    _ = M.rel (G.map (ite_choice R (Sum.inl : ι → ι ⊕ κ))) B' := (rel_map_commutation M     _ _ _).symm
    _ = M.rel A B' := by rw [← h2]

theorem rel_matrix_transpose_adj (t : Matrix κ ι M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (A : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) :
    M.rel (A.sub_map_matrix t) B = M.rel A (B.sub_comap_matrix t) := by
  obtain ⟨Γ, h_finset_def_2, hΓ⟩ := matrix_graph_is_submodule (M := M.tomatroid_structure_entropy_decomposition_determinant_4) t
  exact rel_map_comap_eq M (Γ := ⟨Γ, h_finset_def_2⟩) hΓ rfl rfl

private theorem diagonal_map_eq_comp_left [DecidableEq ι] (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) :
    matrix_linear_map_algebraic_endomorphism_submodule (Matrix.diagonal fun _ : ι => f) = LinearMap.compLeft f.1 ι := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [matrix_endomorphism_apply, Matrix.diagonal_apply, apply_ite, ite_apply]

theorem rel_square_matrix_adj (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    M.rel (A.sub_map_by_endomorphism f) B = M.rel A (B.sub_comap_by_endomorphism f) := by
  classical
  obtain ⟨Γ, h_finset_def_2, hΓ⟩ := matrix_graph_is_submodule (M := M.tomatroid_structure_entropy_decomposition_determinant_4) (Matrix.diagonal fun _ : ι => f)
  refine rel_map_comap_eq M (Γ := ⟨Γ, h_finset_def_2⟩) (g := LinearMap.compLeft f.1 ι) (fun x => ?_) rfl rfl
  rw [← diagonal_map_eq_comp_left M f]
  exact hΓ x

end entropy_decomposition_determinant.ultrafilter_limit_completeness
