module

public import Proofs.cone_isometry_preserves
import Proofs.scaled_metric_properties
import Proofs.lattice_eval_norm_properties

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R]
theorem scaled_rel_is_pseudometric (M : finite_strict_complete_distance.{u} R) (c : ℝ≥0) : distance_axioms_entropy_decomposition_determinant M.tomatroid_structure_entropy_decomposition_determinant_2 fun A B => c * M.rel A B :=
  interval_module_maps.scaled_rel_is_pseudometric M.todistance_structure_entropy_decomposition_determinant c
theorem scaled_matroid_is_matroid (M : finite_strict_complete_distance.{u} R) (c : ℝ≥0) (hc : c ≠ 0) :
    strict_complete_finite_distance (distance_structure_entropy_decomposition_determinant.of_fintype_sum M.tomatroid_structure_entropy_decomposition_determinant_2 (fun A B => c * M.rel A B) (scaled_rel_is_pseudometric M c)) :=
  interval_module_maps.scaled_matroid_is_matroid M c hc _
def scale_matroid (M : finite_strict_complete_distance.{u} R) (c : ℝ≥0) (hc : c ≠ 0) : finite_strict_complete_distance.{u} R :=
  finite_strict_complete_distance.of_fintype_sum (distance_structure_entropy_decomposition_determinant.of_fintype_sum M.tomatroid_structure_entropy_decomposition_determinant_2 (fun A B => c * M.rel A B) (scaled_rel_is_pseudometric M c)) (scaled_matroid_is_matroid M c hc)
theorem rank_of_scaled_matroid (M : finite_strict_complete_distance.{u} R) (c : ℝ≥0) (hc : c ≠ 0) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    log_cubed_bound (M := M.scale_matroid c hc) S = c * log_cubed_bound S := ENNReal.toReal_mul
end finite_strict_complete_distance

namespace strict_complete_distance
variable {R : Type} [CommRing R] (M : strict_complete_distance.{u} R) {κ : Type} [Fintype κ] (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ) (hBA : B ≤ A)
theorem sub_rel_is_pseudo_metric : distance_axioms_entropy_decomposition_determinant (matroid_structure_entropy_decomposition_determinant_2.product_matroid A B hBA) fun S T =>
    M.rel (⟨matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule A B S.1, S.2⟩ : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub (_ × κ)) ⟨matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule A B T.1, T.2⟩ :=
  interval_module_maps.sub_rel_is_pseudo_metric M.todistance_structure_entropy_decomposition_determinant A B hBA
theorem sub_rel_is_emetric (h : M.rel A B ≠ ∞) : strict_complete_finite_distance (distance_structure_entropy_decomposition_determinant.of_fintype_sum (matroid_structure_entropy_decomposition_determinant_2.product_matroid A B hBA) (fun S T =>
    M.rel (⟨matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule A B S.1, S.2⟩ : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub (_ × κ)) ⟨matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule A B T.1, T.2⟩) (sub_rel_is_pseudo_metric M A B hBA)) :=
  interval_module_maps.sub_rel_is_emetric M A B hBA h _
def product_matroid (h : M.rel A B ≠ ∞) : finite_strict_complete_distance.{u} R := finite_strict_complete_distance.of_fintype_sum (distance_structure_entropy_decomposition_determinant.of_fintype_sum (matroid_structure_entropy_decomposition_determinant_2.product_matroid A B hBA) (fun S T =>
    M.rel (⟨matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule A B S.1, S.2⟩ : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub (_ × κ)) ⟨matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule A B T.1, T.2⟩) (sub_rel_is_pseudo_metric M A B hBA))
  (sub_rel_is_emetric M A B hBA h)
variable {M A B hBA} {h : M.rel A B ≠ ∞} {ι ι' : Type} [Fintype ι] [Fintype ι']
def lift (S : (M.product_matroid A B hBA h).Sub ι) : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub (ι × κ) := matroid_structure_entropy_decomposition_determinant_2.submoduleEmbedding (hBA := hBA) S
def project_x (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (X : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub (ι × κ)) : (M.product_matroid A B hBA h).Sub ι := matroid_structure_entropy_decomposition_determinant_2.preimage_sub_x hBA X
theorem product_matroid_rel_eq_lift_rel (S T : (M.product_matroid A B hBA h).Sub ι) : (M.product_matroid A B hBA h).rel S T = M.rel (lift S) (lift T) := rfl
theorem lift_le_of_bound {S T : (M.product_matroid A B hBA h).Sub ι} : lift S ≤ lift T ↔ S ≤ T := matroid_structure_entropy_decomposition_determinant_2.submoduleEmbedding_le_iff
theorem lift_injective_product_matroid_lift : Function.Injective (lift : (M.product_matroid A B hBA h).Sub ι → _) :=
  fun _ _ e => le_antisymm (lift_le_of_bound.1 e.le) (lift_le_of_bound.1 e.ge)
theorem lift_inf_2 (S T : (M.product_matroid A B hBA h).Sub ι) : lift (S ⊓ T) = lift S ⊓ lift T := matroid_structure_entropy_decomposition_determinant_2.submoduleEmbedding_inf S T
theorem lift_sup_x (S T : (M.product_matroid A B hBA h).Sub ι) : lift (S ⊔ T) = lift S ⊔ lift T := matroid_structure_entropy_decomposition_determinant_2.submoduleEmbedding_sup S T
theorem lift_top_2 : lift (⊤ : (M.product_matroid A B hBA h).Sub ι) = A.row_at_label ι := matroid_structure_entropy_decomposition_determinant_2.submoduleEmbedding_top
theorem g_lift_bottom_is_bottom : lift (⊥ : (M.product_matroid A B hBA h).Sub ι) = B.row_at_label ι := matroid_structure_entropy_decomposition_determinant_2.submoduleEmbedding_bot
open Classical in
theorem lift_map_matrix_product_matroid_lift_2 (t : Matrix ι' ι R) (S : (M.product_matroid A B hBA h).Sub ι) : lift (S.map t : (M.product_matroid A B hBA h).Sub ι') =
    (lift S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.row_at_label ι' := matroid_structure_entropy_decomposition_determinant_2.matrix_map_sub_join t S
open Classical in
theorem lift_kronecker_map_eq_inf (t : Matrix ι' ι R) (S : (M.product_matroid A B hBA h).Sub ι') : lift (S.reindex_T t : (M.product_matroid A B hBA h).Sub ι) =
    (lift S).reindex_T (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.row_at_label ι := matroid_structure_entropy_decomposition_determinant_2.matrix_map_sub_meet t S
theorem lift_galois_connection_eq_inf_sup (X : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub (ι × κ)) : lift (project_x hBA h X) = X ⊓ A.row_at_label ι ⊔ B.row_at_label ι := matroid_structure_entropy_decomposition_determinant_2.preimage_sub_spec X
theorem galois_connection_monotone {X Y : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub (ι × κ)} (l : X ≤ Y) : project_x hBA h X ≤ project_x hBA h Y := matroid_structure_entropy_decomposition_determinant_2.preimage_sub_monotone l
theorem rank_eq_rel_toReal (S : (M.product_matroid A B hBA h).Sub ι) : finite_strict_complete_distance.log_cubed_bound S = (M.rel (lift S) (B.row_at_label ι)).toReal := by
  rw [finite_strict_complete_distance.log_cubed_bound, product_matroid_rel_eq_lift_rel, g_lift_bottom_is_bottom]
end strict_complete_distance

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] (M : finite_strict_complete_distance.{u} R)
structure filtration_x where
  n : ℕ
  c : Fin (n + 1) → M.Sub Unit
  anti : Antitone c
  first : c 0 = ⊤
  last : c (Fin.last n) = ⊥
variable {M}
theorem filtration_x.filtration_succ_le_castSucc (C : M.filtration_x) : (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j : Fin C.n => C.c j.succ) ≤
    matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j : Fin C.n => C.c j.castSucc := matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_iinf_mono fun j => C.anti j.castSucc_le_succ
def filtration_x.full_step_window_sub (C : M.filtration_x) : finite_strict_complete_distance.{u} R :=
  M.tostrict_complete_distance.product_matroid (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j : Fin C.n => C.c j.castSucc) (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j : Fin C.n => C.c j.succ) C.filtration_succ_le_castSucc
    (rank_relation_finite _ _)
private def filtration_x.finsupp_from_box (C : M.filtration_x) {ι : Type} [Fintype ι] (S : M.Sub ι) : M.Sub (ι × Unit × Fin C.n) :=
  interval_module_maps.component_eval_map fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι
private theorem filtration_x.lift_filtration_construction_id (C : M.filtration_x) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    strict_complete_distance.lift (strict_complete_distance.project_x C.filtration_succ_le_castSucc (rank_relation_finite _ _) (C.finsupp_from_box S)) = C.finsupp_from_box S := by
  refine interval_module_maps.proj_interval_inv ?_ ?_ <;> rw [← interval_module_maps.pi_submodule_lift_pow] <;> refine interval_module_maps.pi_sub_lift_mono fun j => ?_
  · exact le_sup_right
  · exact sup_le inf_le_right (matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_mono (C.anti j.castSucc_le_succ))
private theorem filtration_x.filtration_construction_rank (C : M.filtration_x) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    (M.rel (C.finsupp_from_box S) ((matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j : Fin C.n => C.c j.succ).row_at_label ι)).toReal = log_cubed_bound S := by
  have meet_step_sub := fun j : Fin C.n => interval_module_maps.rel_meet_join_sub S (matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_mono (ι := ι) (C.anti j.castSucc_le_succ))
  have h₁ := Fin.sum_univ_castSucc fun j => log_cubed_bound (S ⊓ (C.c j).pow ι)
  have h₂ := Fin.sum_univ_succ fun j => log_cubed_bound (S ⊓ (C.c j).pow ι)
  rw [C.last, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_bot, inf_bot_eq, val_bot_eq_zero_matroid_filtration_valuation] at h₁
  rw [C.first, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_top, inf_top_eq] at h₂
  rw [← interval_module_maps.pi_submodule_lift_pow, finsupp_from_box, interval_module_maps.rel_pi_submodule_lift, ENNReal.toReal_sum fun _ _ => rank_relation_finite _ _]
  simp only [meet_step_sub, Finset.sum_sub_distrib]
  linarith
theorem filtration_x.exists_order_embedding_filtration (C : M.filtration_x) (ι : Type) [Fintype ι] : ∃ f : M.Sub ι →o C.full_step_window_sub.Sub ι,
    (∀ S, val (f S) = val S) ∧ f ⊤ = ⊤ ∧ ∀ S (x : ι × Unit × Fin C.n → M.W),
      x ∈ matroid_structure_entropy_decomposition_determinant_2.lift_submodule_algebraic_endomorphism_submodule _ _ (f S).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
        (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.pow ι (C.c j.castSucc) ⊔ matroid_structure_entropy_decomposition_determinant_2.Sub.pow ι (C.c j.succ)).1 := by
  refine ⟨⟨fun S => strict_complete_distance.project_x C.filtration_succ_le_castSucc (rank_relation_finite _ _) (C.finsupp_from_box S), fun S T h => strict_complete_distance.galois_connection_monotone <|
    interval_module_maps.pi_sub_lift_mono fun j => sup_le_sup_right (inf_le_inf_right _ h) _⟩, fun S => ?_, ?_, fun S x => ?_⟩
  · exact (strict_complete_distance.rank_eq_rel_toReal _).trans ((congrArg (fun X => (M.rel X _).toReal) (C.lift_filtration_construction_id S)).trans (C.filtration_construction_rank S))
  · refine strict_complete_distance.lift_injective_product_matroid_lift ((C.lift_filtration_construction_id ⊤).trans (Eq.trans ?_ strict_complete_distance.lift_top_2.symm))
    rw [← interval_module_maps.pi_submodule_lift_pow]
    exact congrArg interval_module_maps.component_eval_map (funext fun j => by
      rw [top_inf_eq, sup_eq_left.2 (matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_mono (C.anti j.castSucc_le_succ))])
  · exact (congrArg (x ∈ ·.1) (C.lift_filtration_construction_id S)).to_iff.trans interval_module_maps.submodule_pi_lift_mem
def filtration_x.filtration_order_embedding (C : M.filtration_x) (ι : Type) [Fintype ι] : M.Sub ι →o C.full_step_window_sub.Sub ι := (C.exists_order_embedding_filtration ι).choose
def filtration_x.step_chart_map (C : M.filtration_x) (x : M.F) : C.full_step_window_sub.F :=
  step_function_structure_entropy_decomposition_determinant.ball_map (C.filtration_order_embedding Unit) (C.exists_order_embedding_filtration Unit).choose_spec.1 (C.exists_order_embedding_filtration Unit).choose_spec.2.1 x
theorem filtration_x.filtration_embedding_membership (C : M.filtration_x) {ι : Type} [Fintype ι] (S : M.Sub ι) (x : ι × Unit × Fin C.n → M.W) :
    x ∈ (strict_complete_distance.lift (C.filtration_order_embedding ι S)).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
      (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.pow ι (C.c j.castSucc) ⊔ matroid_structure_entropy_decomposition_determinant_2.Sub.pow ι (C.c j.succ)).1 := (C.exists_order_embedding_filtration ι).choose_spec.2.2 S x
private theorem filtration_x.lift_map_eq_decompose (C : M.filtration_x) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    strict_complete_distance.lift (C.filtration_order_embedding ι S) = C.finsupp_from_box S := matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => (C.filtration_embedding_membership S x).trans interval_module_maps.submodule_pi_lift_mem.symm
theorem filtration_x.filtration_embedding_map_commutes (C : M.filtration_x) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι) :
    (C.filtration_order_embedding ι A).map t ≤ C.filtration_order_embedding κ (A.map t) := by
  refine strict_complete_distance.lift_le_of_bound.1 ((strict_complete_distance.lift_map_matrix_product_matroid_lift_2 t _).trans_le (sup_le ?_ (interval_module_maps.image_above_B _)))
  rw [C.lift_map_eq_decompose, C.lift_map_eq_decompose]
  exact (interval_module_maps.map_pi_submodule_lift_le t _).trans (interval_module_maps.pi_sub_lift_mono fun j => interval_module_maps.map_meet_join_bound t A _ _)
theorem filtration_x.comap_le_map_inequality (C : M.filtration_x) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ) :
    C.filtration_order_embedding ι (B.reindex_T t) ≤ (C.filtration_order_embedding κ B).reindex_T t :=
  matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap.1 ((C.filtration_embedding_map_commutes t _).trans ((C.filtration_order_embedding κ).mono (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_map_le_submodule_lattice_operations t B)))
theorem filtration_x.map_sum_eq_sum (C : M.filtration_x) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    C.filtration_order_embedding (ι ⊕ κ) (A.Sub_sum B) = (C.filtration_order_embedding ι A).Sub_sum (C.filtration_order_embedding κ B) := by
  refine strict_complete_distance.lift_injective_product_matroid_lift (matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => (C.filtration_embedding_membership _ x).trans (Iff.trans ?_ interval_module_maps.mem_proj_interval_prod.symm))
  refine Iff.trans ?_ (and_congr (C.filtration_embedding_membership A _) (C.filtration_embedding_membership B _)).symm
  simp only [interval_module_maps.prod_meet_join_distrib, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup, forall_and]
end finite_strict_complete_distance

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R]
open normed_smul_metric_space
structure submodule_morphism (M N : finite_strict_complete_distance.{u} R) where
  full_step_window_sub : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  length_preserved_by_graded : ∀ ι [Fintype ι] (A : M.Sub ι), log_cubed_bound (full_step_window_sub ι A) = log_cubed_bound A
  map_top_is_top : ∀ ι [Fintype ι], full_step_window_sub ι ⊤ = ⊤
  map_le : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι), (full_step_window_sub ι A).map t ≤ full_step_window_sub κ (A.map t)
  le_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ),
    full_step_window_sub ι (B.reindex_T t) ≤ (full_step_window_sub κ B).reindex_T t
  mul_commutes_graded_component_idempotent_decomposition_3 : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ),
    full_step_window_sub (ι ⊕ κ) (A.Sub_sum B) = (full_step_window_sub ι A).Sub_sum (full_step_window_sub κ B)
def submodule_morphism.to_module_map {M N : finite_strict_complete_distance.{u} R} (d : submodule_morphism M N) (x : M.F) : N.F :=
  step_function_structure_entropy_decomposition_determinant.ball_map (d.full_step_window_sub Unit) (d.length_preserved_by_graded Unit) (d.map_top_is_top Unit) x
structure isometric_submodule_morphism {M N : finite_strict_complete_distance.{u} R} (d : submodule_morphism M N) (V : M.F) (V' : N.F) : Prop where
  H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map V) V'
  step_bound_transfer : ∀ x, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (d.to_module_map V) V' (d.to_module_map x)
  up_n_eq_low_iff : ∀ x, inner_product_form (d.to_module_map x) (d.to_module_map V) = inner_product_form x V
  dist_eq : ∀ x y, Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y)) atTop (𝓝 (dist (d.to_module_map x) (d.to_module_map y)))
def filtration_x.map_gen_x {M : finite_strict_complete_distance.{u} R} (C : M.filtration_x) : submodule_morphism M C.full_step_window_sub where
  full_step_window_sub ι _ := C.filtration_order_embedding ι
  length_preserved_by_graded ι _ := (C.exists_order_embedding_filtration ι).choose_spec.1
  map_top_is_top ι _ := (C.exists_order_embedding_filtration ι).choose_spec.2.1
  map_le := C.filtration_embedding_map_commutes
  le_comap := C.comap_le_map_inequality
  mul_commutes_graded_component_idempotent_decomposition_3 := C.map_sum_eq_sum
theorem filtration_x.to_submodule_morphism_coe {M : finite_strict_complete_distance.{u} R} (C : M.filtration_x) (x : M.F) : C.map_gen_x.to_module_map x = C.step_chart_map x := rfl
def submodule_morphism.comp {M N P : finite_strict_complete_distance.{u} R} (e : submodule_morphism N P) (d : submodule_morphism M N) : submodule_morphism M P where
  full_step_window_sub ι _ := (e.full_step_window_sub ι).comp (d.full_step_window_sub ι)
  length_preserved_by_graded ι _ A := (e.length_preserved_by_graded ι _).trans (d.length_preserved_by_graded ι A)
  map_top_is_top ι _ := by simp [d.map_top_is_top, e.map_top_is_top]
  map_le t A := (e.map_le t _).trans ((e.full_step_window_sub _).mono (d.map_le t A))
  le_comap t B := ((e.full_step_window_sub _).mono (d.le_comap t B)).trans (e.le_comap t _)
  mul_commutes_graded_component_idempotent_decomposition_3 A B := by simp [d.mul_commutes_graded_component_idempotent_decomposition_3, e.mul_commutes_graded_component_idempotent_decomposition_3]
theorem submodule_morphism.comp_coe_2 {M N P : finite_strict_complete_distance.{u} R} (e : submodule_morphism N P) (d : submodule_morphism M N) (x : M.F) :
    (e.comp d).to_module_map x = e.to_module_map (d.to_module_map x) := rfl
def submodule_morphism.equivariant_submodule_morphism {M N : finite_strict_complete_distance.{u} R} (d : submodule_morphism M N) {G : Type} [Group G] (a : group_action_on_matroid G M) (b : group_action_on_matroid G N) : Prop :=
  ∀ g ι [Fintype ι] (A : M.Sub ι), d.full_step_window_sub ι ((a.hom g).app ι A) = (b.hom g).app ι (d.full_step_window_sub ι A)

def quotient_module_matroid_filtration_valuation (M : finite_strict_complete_distance.{u} R) (b a : M.Sub Unit) (h : b ≤ a) : finite_strict_complete_distance.{u} R := M.tostrict_complete_distance.product_matroid a b h (rank_relation_finite _ _)
theorem product_relation_exists {J : Type} [Fintype J] (M : J → finite_strict_complete_distance.{u} R) : distance_axioms_entropy_decomposition_determinant (matroid_structure_entropy_decomposition_determinant_2.Sub_prod fun j => (M j).tomatroid_structure_entropy_decomposition_determinant_2)
    fun A B => ∑ j, (M j).rel (matroid_structure_entropy_decomposition_determinant_2.piLift_sections A j) (matroid_structure_entropy_decomposition_determinant_2.piLift_sections B j) := interval_module_maps.product_relation_exists M
theorem product_module_unique {J : Type} [Fintype J] (M : J → finite_strict_complete_distance.{u} R) : strict_complete_finite_distance (distance_structure_entropy_decomposition_determinant.of_fintype_sum (matroid_structure_entropy_decomposition_determinant_2.Sub_prod fun j => (M j).tomatroid_structure_entropy_decomposition_determinant_2)
    (fun A B => ∑ j, (M j).rel (matroid_structure_entropy_decomposition_determinant_2.piLift_sections A j) (matroid_structure_entropy_decomposition_determinant_2.piLift_sections B j)) (product_relation_exists M)) := interval_module_maps.product_module_unique M _
def Sub_prod {J : Type} [Fintype J] (M : J → finite_strict_complete_distance.{u} R) : finite_strict_complete_distance.{u} R := finite_strict_complete_distance.of_fintype_sum (distance_structure_entropy_decomposition_determinant.of_fintype_sum (matroid_structure_entropy_decomposition_determinant_2.Sub_prod fun j => (M j).tomatroid_structure_entropy_decomposition_determinant_2)
    (fun A B => ∑ j, (M j).rel (matroid_structure_entropy_decomposition_determinant_2.piLift_sections A j) (matroid_structure_entropy_decomposition_determinant_2.piLift_sections B j)) (product_relation_exists M)) (product_module_unique M)
def quotient_subspace_map {M : finite_strict_complete_distance.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    M.Sub ι →o (M.quotient_module_matroid_filtration_valuation b a h).Sub ι where
  toFun S := strict_complete_distance.project_x h (rank_relation_finite _ _) (S.reindex_T (if_then_pick R fun i => (i, ())))
  monotone' _ _ l := strict_complete_distance.galois_connection_monotone (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_mono _ l)
private theorem quotient_lift_eq_meet_join {M : finite_strict_complete_distance.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    strict_complete_distance.lift (quotient_subspace_map h ι S) = interval_module_maps.up ι (S ⊓ a.pow ι ⊔ b.pow ι) := interval_module_maps.proj_interval_up h S
theorem rank_subtraction_formula_matroid_filtration_valuation_2 {M : finite_strict_complete_distance.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    log_cubed_bound (quotient_subspace_map h ι S) = log_cubed_bound (S ⊓ a.pow ι) - log_cubed_bound (S ⊓ b.pow ι) := by
  refine (strict_complete_distance.rank_eq_rel_toReal _).trans ?_
  rw [quotient_lift_eq_meet_join, ← interval_module_maps.up_pow_eq_restrict, interval_module_maps.rel_up_eq_rel_interval_module_maps_2, interval_module_maps.rel_meet_join_sub S (matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_mono h)]
theorem rank_difference_bound_matroid_filtration_valuation {M : finite_strict_complete_distance.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (S T : M.Sub Unit) (l : T ≤ S) :
    val (quotient_subspace_map h Unit S) - val (quotient_subspace_map h Unit T) ≤ 1 * (val S - val T) := by
  have h₁ := valued_lattice.rel_meet_le S T (a.pow Unit)
  have h₂ : log_cubed_bound (T ⊓ b.pow Unit) ≤ log_cubed_bound (S ⊓ b.pow Unit) := rank_mono_x (inf_le_inf_right _ l)
  rw [valued_lattice.rel, valued_lattice.rel, inf_eq_right.2 l, inf_eq_right.2 (inf_le_inf_right _ l)] at h₁
  simp only [val_unfold, rank_subtraction_formula_matroid_filtration_valuation_2] at h₁ ⊢
  linarith
theorem map_preserves_top_matroid_filtration_valuation {M : finite_strict_complete_distance.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    quotient_subspace_map h ι ⊤ = ⊤ := by
  refine strict_complete_distance.lift_injective_product_matroid_lift ((quotient_lift_eq_meet_join h ⊤).trans (Eq.trans ?_ strict_complete_distance.lift_top_2.symm))
  rw [top_inf_eq, sup_eq_left.2 (matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_mono h), interval_module_maps.up_pow_eq_restrict]
theorem map_preserves_bot_matroid_filtration_valuation {M : finite_strict_complete_distance.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    quotient_subspace_map h ι ⊥ = ⊥ := by
  refine strict_complete_distance.lift_injective_product_matroid_lift ((quotient_lift_eq_meet_join h ⊥).trans (Eq.trans ?_ strict_complete_distance.g_lift_bottom_is_bottom.symm))
  rw [bot_inf_eq, bot_sup_eq, interval_module_maps.up_pow_eq_restrict]
def lattice_homomorphism_construction {M : finite_strict_complete_distance.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (x : M.F) : (M.quotient_module_matroid_filtration_valuation b a h).F :=
  step_function_structure_entropy_decomposition_determinant.map_step_lipschitz (quotient_subspace_map h Unit) 1 (rank_difference_bound_matroid_filtration_valuation h) (map_preserves_top_matroid_filtration_valuation h Unit) (map_preserves_bot_matroid_filtration_valuation h Unit) x
end finite_strict_complete_distance

end entropy_decomposition_determinant
