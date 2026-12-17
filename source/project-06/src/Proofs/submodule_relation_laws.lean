module

public import Proofs.distance_structure_axioms
public import Proofs.submodule_decomposition
public import Proofs.indicator_matrix_submodule

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.ultrafilter_limit_completeness
universe u
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

variable {R : Type} [CommRing R] (M : distance_structure_entropy_decomposition_determinant.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_self_zero_submodule_relation_properties (A : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel A A = 0 := M.rel_eq_zero_of_le_modular_lattice_metric le_rfl

theorem rel_sup_right (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa only [Sub.sub_map_one, sub_comap_one] using M.rel_map 1 A B

theorem rel_eq_of_inf_eq {A B B' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_inf_eq_rel, h, M.rel_inf_eq_rel]

theorem rel_mono_left_modular_lattice_metric_2 {A A' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : A ≤ A') (B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel A B ≤ M.rel A' B :=
  calc M.rel A B = M.rel A (A' ⊓ B) := rel_eq_of_inf_eq M (by rw [← inf_assoc, inf_eq_left.2 h])
    _ = M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := (rel_sup_right M _ _).symm
    _ ≤ M.rel A' (A ⊔ A' ⊓ B) + M.rel (A ⊔ A' ⊓ B) (A' ⊓ B) := le_add_self
    _ = M.rel A' (A' ⊓ B) := (M.rel_add le_sup_right (sup_le h inf_le_left)).symm
    _ = M.rel A' B := M.rel_inf_eq_rel _ _

theorem rel_antimono_right (A : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) {B B' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  rw [← M.rel_inf_eq_rel A B, ← M.rel_inf_eq_rel A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem height_equality_via_matrix_invertibility {A A' B B' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (rel_mono_left_modular_lattice_metric_2 M hA B).trans (rel_antimono_right M A' hB)

theorem rel_triangle_inequality_modular_lattice_metric_3 (A B C : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C :=
  calc M.rel A C ≤ M.rel A (A ⊓ B ⊓ C) := rel_antimono_right M A inf_le_right
    _ = M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ B ⊓ C) := M.rel_add inf_le_left inf_le_left
    _ = M.rel A B + M.rel (A ⊓ B) C := by rw [M.rel_inf_eq_rel, M.rel_inf_eq_rel]
    _ ≤ M.rel A B + M.rel B C := add_le_add le_rfl (rel_mono_left_modular_lattice_metric_2 M inf_le_right C)

theorem rel_meet_le (A B C : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B :=
  (rel_eq_of_inf_eq M (B' := B) (by rw [← inf_inf_distrib_right, inf_right_comm])).trans_le (rel_mono_left_modular_lattice_metric_2 M inf_le_left B)

theorem rel_join_le (A B C : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B :=
  (rel_mono_left_modular_lattice_metric_2 M (sup_le_sup_left le_sup_right A) _).trans
    ((rel_sup_right M A (B ⊔ C)).trans_le (rel_antimono_right M A le_sup_left))

theorem rel_sup_sup_le (A A' B B' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (rel_triangle_inequality_modular_lattice_metric_3 M _ (A' ⊔ B) _).trans (add_le_add (rel_join_le M _ _ _) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact rel_join_le M _ _ _

theorem rel_inf_inf_le (A A' B B' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (rel_triangle_inequality_modular_lattice_metric_3 M _ (A' ⊓ B) _).trans (add_le_add (rel_meet_le M _ _ _) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact rel_meet_le M _ _ _

theorem rel_map_adjunction (t : Matrix κ ι R) (A : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.reindex_T t) := by rw [← M.rel_map, rel_sup_right]

theorem rel_le_of_monotone_val_preserving (t : Matrix κ ι R) (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel (A.map t) (B.map t) ≤ M.rel A B :=
  (rel_map_adjunction M t A _).trans_le (rel_antimono_right M A (sub_le_comap_map t B))

theorem rel_comap_le_ultrafilter_limit_completeness_2 (t : Matrix κ ι R) (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ) : M.rel (A.reindex_T t) (B.reindex_T t) ≤ M.rel A B :=
  (rel_map_adjunction M t _ B).ge.trans (rel_mono_left_modular_lattice_metric_2 M (sub_comap_map_le_submodule_lattice_operations t A) B)

theorem rel_equiv_comap_eq (e : κ ≃ ι) (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ) :
    M.rel (A.reindex_T (if_then_pick R e)) (B.reindex_T (if_then_pick R e)) = M.rel A B := by
  have top : (⊤ : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι).map (if_then_pick R e) = ⊤ :=
    top_unique fun y _ => sub_map_of_linearMap_mem.2 ⟨y ∘ e.symm, trivial, funext fun k => by simp⟩
  rw [← rel_map_adjunction, sub_map_comap, top, top_inf_eq]

theorem pi_map_fst_eq {J : Type} [Fintype J] {N : matroid_structure_entropy_decomposition_determinant_2.{u} R} (C : J → N.Sub ι) (j : J) :
    (Sub.Sub_prod C).map (if_then_pick R fun i => (i, j)) = C j := by
  classical
  refine Sub.ext fun y => sub_map_of_linearMap_mem.trans ⟨fun ⟨x, hx, e⟩ => e ▸ mem_sub_iSup.1 hx j, fun hy => ?_⟩
  refine ⟨fun p => if p.2 = j then y p.1 else 0, mem_sub_iSup.2 fun j' => ?_, funext fun i => by simp⟩
  by_cases h : j' = j
  · simpa [h] using hy
  · simp only [h, ite_false]
    exact (C j').1.zero_mem

theorem pi_mem_inf_iff {J : Type} [Fintype J] [DecidableEq J] {N : matroid_structure_entropy_decomposition_determinant_2.{u} R} {A B : J → N.Sub ι} {s : Finset J}
    {x} : x ∈ (Sub.Sub_prod fun j => if j ∈ s then A j ⊓ B j else A j).1 ↔
      x ∈ (Sub.Sub_prod A).1 ∧ ∀ j ∈ s, (fun i => x (i, j)) ∈ (B j).1 := by
  rw [mem_sub_iSup, mem_sub_iSup, ← forall_and]
  refine forall_congr' fun j => ?_
  by_cases h : j ∈ s <;> simp [h]

theorem rel_pi_partial_eq_sum {J : Type} [Fintype J] [DecidableEq J] (A B : J → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (s : Finset J) :
    M.rel (Sub.Sub_prod A) (Sub.Sub_prod fun j => if j ∈ s then A j ⊓ B j else A j) = ∑ j ∈ s, M.rel (A j) (B j) := by
  induction s using Finset.induction_on with
  | empty => simpa using rel_self_zero_submodule_relation_properties M _
  | insert j s hj ih =>
    have cut : (Sub.Sub_prod fun k => if k ∈ insert j s then A k ⊓ B k else A k) =
        (Sub.Sub_prod fun k => if k ∈ s then A k ⊓ B k else A k) ⊓ (B j).reindex_T (if_then_pick R fun i => (i, j)) :=
      Sub.ext fun x => by
        rw [mem_submodule_inf_iff, pi_mem_inf_iff, pi_mem_inf_iff, Finset.forall_mem_insert, sub_comap_of_linearMap_mem]
        exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    have le : (Sub.Sub_prod fun k => if k ∈ s then A k ⊓ B k else A k) ≤ Sub.Sub_prod A :=
      fun x hx => (pi_mem_inf_iff.1 hx).1
    rw [cut, M.rel_add inf_le_left le, ih, M.rel_inf_eq_rel, ← rel_map_adjunction, pi_map_fst_eq, Finset.sum_insert hj, add_comm]
    simp [hj]

theorem rel_pi_sum_decomposition {J : Type} [Fintype J] (A B : J → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :
    M.rel (Sub.Sub_prod A) (Sub.Sub_prod B) = ∑ j, M.rel (A j) (B j) := by
  classical
  rw [← rel_pi_partial_eq_sum, ← M.rel_inf_eq_rel, ← submodule_iinf_inf_distrib]
  simp

theorem rel_copy_card_scaling (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ) : M.rel (A.row_at_label ι) (B.row_at_label ι) = Fintype.card ι * M.rel A B := by
  refine (rel_equiv_comap_eq M (Equiv.prodComm κ ι) _ _).trans ?_
  rw [rel_pi_sum_decomposition, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem rel_pow_eq_card_mul_ultrafilter_limit_completeness_2 (ι : Type) [Fintype ι] (U V : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) :
    M.rel (U.pow ι) (V.pow ι) = Fintype.card ι * M.rel U V := by
  have pow : ∀ X : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit, X.pow ι = (Sub.Sub_prod fun _ : ι => X).reindex_T (if_then_pick R (Equiv.uniqueProd ι Unit)) :=
    fun X => Sub.ext fun x => by rw [mem_sub_pow, sub_comap_of_linearMap_mem, mem_sub_iSup]; rfl
  rw [pow, pow, rel_equiv_comap_eq, rel_pi_sum_decomposition, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem rel_prod_bot_eq (A : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ) : M.rel (A.Sub_sum B) ⊥ = M.rel A ⊥ + M.rel B ⊥ := by
  have left : (A.Sub_sum B).map (if_then_pick R Sum.inl) = A := Sub.ext fun y => sub_map_of_linearMap_mem.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, B.1.zero_mem⟩, rfl⟩⟩
  have right : ((⊥ : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι).Sub_sum B).map (if_then_pick R Sum.inr) = B := Sub.ext fun y => sub_map_of_linearMap_mem.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨(⊥ : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι).1.zero_mem, hy⟩, rfl⟩⟩
  have h₁ : M.rel (A.Sub_sum B) ((⊥ : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι).Sub_sum B) = M.rel A ⊥ := by
    conv_rhs => rw [← left, rel_map_adjunction]
    refine rel_eq_of_inf_eq M ?_
    simp only [submodule_prod_eq_inf_map]
    ac_rfl
  have h₂ : M.rel ((⊥ : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι).Sub_sum B) ⊥ = M.rel B ⊥ := by
    conv_rhs => rw [← right, rel_map_adjunction]
    refine rel_eq_of_inf_eq M ?_
    rw [← submodule_prod_bot, submodule_prod_inf_distrib]
    simp only [submodule_prod_eq_inf_map, inf_idem, sub_comap_inf, inf_assoc]
  rw [M.rel_add bot_le (submodule_prod_mono bot_le le_rfl), h₁, h₂]

theorem rel_map_comap_graph_eq {g : (ι → M.W) →ₗ[R] (κ → M.W)} {Γ : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub (ι ⊕ κ)}
    (hΓ : ∀ x, x ∈ Γ.1 ↔ (fun k => x (.inr k)) = g fun i => x (.inl i)) {A B' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι}
    {A' B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ} (hA : A'.1 = A.1.map g) (hB : B'.1 = B.1.comap g) : M.rel A' B = M.rel A B' := by
  let G := Γ ⊓ A.reindex_T (if_then_pick R Sum.inl)
  have hG : ∀ x, x ∈ G.1 ↔ (x ∘ .inr = g (x ∘ .inl)) ∧ x ∘ .inl ∈ A.1 := fun x => and_congr (hΓ x) sub_comap_of_linearMap_mem
  have left : G.map (if_then_pick R Sum.inl) = A := Sub.ext fun y => sub_map_of_linearMap_mem.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ ((hG x).1 hx).2, fun hy => ⟨Sum.elim y (g y), (hG _).2 ⟨rfl, hy⟩, rfl⟩⟩
  have right : G.map (if_then_pick R Sum.inr) = A' := Sub.ext fun y => by
    rw [sub_map_of_linearMap_mem, hA]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨_, ((hG x).1 hx).2, ((hG x).1 hx).1.symm.trans e⟩,
      fun ⟨z, hz, e⟩ => ⟨Sum.elim z y, (hG _).2 ⟨e.symm, hz⟩, rfl⟩⟩
  rw [← left, ← right, rel_map_adjunction, rel_map_adjunction]
  refine rel_eq_of_inf_eq M (Sub.ext fun x => and_congr_right fun hx => ?_)
  refine sub_comap_of_linearMap_mem.trans (Iff.trans ?_ sub_comap_of_linearMap_mem.symm)
  rw [hB, ((hG x).1 hx).1, Submodule.mem_comap]

theorem rel_matrix_map_adjunction (t : Matrix κ ι M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (A : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ) :
    M.rel (A.sub_matrix_map t) B = M.rel A (B.sub_matrix_comap t) := by
  obtain ⟨Γ, hΓ, mem⟩ := graph_of_matrix_linear_map t
  exact rel_map_comap_graph_eq M (Γ := ⟨Γ, hΓ⟩) mem rfl rfl

theorem rel_map_eq_rel_map_inv (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :
    M.rel (A.map_algEndo f) B = M.rel A (B.comap_algEndo f) := by
  classical
  obtain ⟨Γ, hΓ, mem⟩ := graph_of_matrix_linear_map (Matrix.diagonal fun _ : ι => f)
  have diag : matrix_linear_map_algebraic_endomorphism_submodule (Matrix.diagonal fun _ : ι => f) = LinearMap.compLeft f.1 ι :=
    LinearMap.ext fun x => funext fun k => by
      rw [matrix_linear_map_apply_algebraic_endomorphism_submodule, Finset.sum_eq_single k (fun i _ h => by simp [Matrix.diagonal_apply_ne' _ h]) (by simp)]
      simp
  rw [diag] at mem
  exact rel_map_comap_graph_eq M (Γ := ⟨Γ, hΓ⟩) mem rfl rfl

end entropy_decomposition_determinant.ultrafilter_limit_completeness
