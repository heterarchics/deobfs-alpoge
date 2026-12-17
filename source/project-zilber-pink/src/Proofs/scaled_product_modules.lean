module

public import Proofs.cone_isometry_preservation
import Proofs.submodule_scaled_bounded
import Proofs.lattice_eval_orthogonal

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R]
theorem scaled_relation_is_bounded (M : finite_strict_complete_distance.{u} R) (c : ℝ≥0) : distance_axioms_entropy_decomposition_determinant M.tomatroid_structure_entropy_decomposition_determinant_4 fun A B => c * M.rel A B :=
  interval_module_maps.scaled_relation_is_bounded M.todistance_structure_entropy_decomposition_determinant c
theorem scaled_matroid_is_matroid (M : finite_strict_complete_distance.{u} R) (c : ℝ≥0) (hc : c ≠ 0) :
    strict_complete_finite_distance (distance_structure_entropy_decomposition_determinant.of_exists_and_bound M.tomatroid_structure_entropy_decomposition_determinant_4 (fun A B => c * M.rel A B) (scaled_relation_is_bounded M c)) :=
  interval_module_maps.scaled_matroid_is_matroid M c hc _
def scale_module (M : finite_strict_complete_distance.{u} R) (c : ℝ≥0) (hc : c ≠ 0) : finite_strict_complete_distance.{u} R :=
  finite_strict_complete_distance.of_exists_and_bound (distance_structure_entropy_decomposition_determinant.of_exists_and_bound M.tomatroid_structure_entropy_decomposition_determinant_4 (fun A B => c * M.rel A B) (scaled_relation_is_bounded M c))
    (scaled_matroid_is_matroid M c hc)
theorem scale_module_volume_scales (M : finite_strict_complete_distance.{u} R) (c : ℝ≥0) (hc : c ≠ 0) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    theta_log_map (M := M.scale_module c hc) S = c * theta_log_map S :=
  ENNReal.toReal_mul.trans (congrArg (· * _) (ENNReal.coe_toReal c))
end finite_strict_complete_distance

namespace strict_complete_distance
variable {R : Type} [CommRing R] (M : strict_complete_distance.{u} R) {κ : Type} [Fintype κ] (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ)
  (hBA : B ≤ A)
theorem product_matroid_rel_is_matroid : distance_axioms_entropy_decomposition_determinant (matroid_structure_entropy_decomposition_determinant_4.e_is_idempotent A B hBA) fun S T =>
    M.rel (⟨matroid_structure_entropy_decomposition_determinant_4.lift_submodule_algebraic_endomorphism_submodule A B S.1, S.2⟩ : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub (_ × κ)) ⟨matroid_structure_entropy_decomposition_determinant_4.lift_submodule_algebraic_endomorphism_submodule A B T.1, T.2⟩ :=
  interval_module_maps.product_matroid_rel_is_matroid M.todistance_structure_entropy_decomposition_determinant A B hBA
theorem product_module_rel_finite (h : M.rel A B ≠ ∞) : strict_complete_finite_distance (distance_structure_entropy_decomposition_determinant.of_exists_and_bound (matroid_structure_entropy_decomposition_determinant_4.e_is_idempotent A B hBA) (fun S T =>
    M.rel (⟨matroid_structure_entropy_decomposition_determinant_4.lift_submodule_algebraic_endomorphism_submodule A B S.1, S.2⟩ : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub (_ × κ)) ⟨matroid_structure_entropy_decomposition_determinant_4.lift_submodule_algebraic_endomorphism_submodule A B T.1, T.2⟩)
    (product_matroid_rel_is_matroid M A B hBA)) :=
  interval_module_maps.product_module_rel_finite M A B hBA h _
def e_is_idempotent (h : M.rel A B ≠ ∞) : finite_strict_complete_distance.{u} R := finite_strict_complete_distance.of_exists_and_bound (distance_structure_entropy_decomposition_determinant.of_exists_and_bound (matroid_structure_entropy_decomposition_determinant_4.e_is_idempotent A B hBA) (fun S T =>
    M.rel (⟨matroid_structure_entropy_decomposition_determinant_4.lift_submodule_algebraic_endomorphism_submodule A B S.1, S.2⟩ : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub (_ × κ)) ⟨matroid_structure_entropy_decomposition_determinant_4.lift_submodule_algebraic_endomorphism_submodule A B T.1, T.2⟩)
    (product_matroid_rel_is_matroid M A B hBA))
  (product_module_rel_finite M A B hBA h)
variable {M A B hBA} {h : M.rel A B ≠ ∞} {ι ι' : Type} [Fintype ι] [Fintype ι']
def lift (S : (M.e_is_idempotent A B hBA h).Sub ι) : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub (ι × κ) := matroid_structure_entropy_decomposition_determinant_4.submoduleEmbedding (hBA := hBA) S
def lift_zmod_equidistribution_approximation (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (X : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub (ι × κ)) : (M.e_is_idempotent A B hBA h).Sub ι :=
  matroid_structure_entropy_decomposition_determinant_4.preimage_sub_x hBA X
theorem product_module_rel_eq_lift_rel (S T : (M.e_is_idempotent A B hBA h).Sub ι) :
    (M.e_is_idempotent A B hBA h).rel S T = M.rel (lift S) (lift T) := rfl
theorem real_inequality_chain_2 {S T : (M.e_is_idempotent A B hBA h).Sub ι} : lift S ≤ lift T ↔ S ≤ T := matroid_structure_entropy_decomposition_determinant_4.subobject_map_order_iff
theorem lift_injective_product_matroid_lift : Function.Injective (lift : (M.e_is_idempotent A B hBA h).Sub ι → _) :=
  fun _ _ e => le_antisymm (real_inequality_chain_2.1 e.le) (real_inequality_chain_2.1 e.ge)
theorem lift_preserves_inf_product_matroid_lift (S T : (M.e_is_idempotent A B hBA h).Sub ι) : lift (S ⊓ T) = lift S ⊓ lift T :=
  matroid_structure_entropy_decomposition_determinant_4.submoduleEmbedding_inf S T
theorem lift_preserves_sup_product_matroid_lift (S T : (M.e_is_idempotent A B hBA h).Sub ι) : lift (S ⊔ T) = lift S ⊔ lift T :=
  matroid_structure_entropy_decomposition_determinant_4.submoduleEmbedding_sup S T
theorem lift_top_2 : lift (⊤ : (M.e_is_idempotent A B hBA h).Sub ι) = A.row_at_label ι := matroid_structure_entropy_decomposition_determinant_4.submoduleEmbedding_top
theorem lift_bot_x : lift (⊥ : (M.e_is_idempotent A B hBA h).Sub ι) = B.row_at_label ι := matroid_structure_entropy_decomposition_determinant_4.submoduleEmbedding_bot
open Classical in
theorem lift_map_matrix_product_matroid_lift_3 (t : Matrix ι' ι R) (S : (M.e_is_idempotent A B hBA h).Sub ι) :
    lift (S.map t : (M.e_is_idempotent A B hBA h).Sub ι') =
    (lift S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.row_at_label ι' := matroid_structure_entropy_decomposition_determinant_4.subobject_map_matrix_transform t S
open Classical in
theorem comap_matrix_lift (t : Matrix ι' ι R) (S : (M.e_is_idempotent A B hBA h).Sub ι') :
    lift (S.preimage_2 t : (M.e_is_idempotent A B hBA h).Sub ι) =
    (lift S).preimage_2 (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.row_at_label ι :=
  matroid_structure_entropy_decomposition_determinant_4.subobject_comap_matrix_transform t S
theorem lift_formula (X : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub (ι × κ)) : lift (lift_zmod_equidistribution_approximation hBA h X) = X ⊓ A.row_at_label ι ⊔ B.row_at_label ι :=
  matroid_structure_entropy_decomposition_determinant_4.preimage_sub_spec X
theorem monotone_product_matroid_lift {X Y : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub (ι × κ)} (l : X ≤ Y) : lift_zmod_equidistribution_approximation hBA h X ≤ lift_zmod_equidistribution_approximation hBA h Y :=
  matroid_structure_entropy_decomposition_determinant_4.subobject_map_monotone l
theorem volume_eq_rel_toReal (S : (M.e_is_idempotent A B hBA h).Sub ι) : finite_strict_complete_distance.theta_log_map S = (M.rel (lift S) (B.row_at_label ι)).toReal :=
  congrArg (fun X => (M.rel (lift S) X).toReal) lift_bot_x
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
private theorem filtration_x.coeff_sequence_nonincreasing (C : M.filtration_x) (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc :=
  C.anti Fin.castSucc_lt_succ.le
theorem filtration_x.succ_le_castSucc_chain (C : M.filtration_x) : (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j : Fin C.n => C.c j.succ) ≤
    matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j : Fin C.n => C.c j.castSucc := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_supr_monotone C.coeff_sequence_nonincreasing
def filtration_x.to_onnf_abbrev (C : M.filtration_x) : finite_strict_complete_distance.{u} R :=
  M.tostrict_complete_distance.e_is_idempotent (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j : Fin C.n => C.c j.castSucc) (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j : Fin C.n => C.c j.succ)
    C.succ_le_castSucc_chain (rel_C_L_finite _ _)
private def filtration_x.finsupp_from_box (C : M.filtration_x) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    M.Sub (ι × Unit × Fin C.n) :=
  interval_module_maps.fromBlocks_2 fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι
private theorem filtration_x.succ_sup_le_transfer (C : M.filtration_x) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j : Fin C.n => C.c j.succ).row_at_label ι ≤ C.finsupp_from_box S := by
  rw [← interval_module_maps.pi_sub_lift_pow_commute_interval_module_maps]
  exact interval_module_maps.pi_sub_lift_monotone fun j => le_sup_right
private theorem filtration_x.transfer_le_castSucc_sup (C : M.filtration_x) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    C.finsupp_from_box S ≤ (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j : Fin C.n => C.c j.castSucc).row_at_label ι := by
  rw [← interval_module_maps.pi_sub_lift_pow_commute_interval_module_maps]
  exact interval_module_maps.pi_sub_lift_monotone fun j => sup_le inf_le_right (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono (C.coeff_sequence_nonincreasing j))
private theorem filtration_x.lift_transfer_id (C : M.filtration_x) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    strict_complete_distance.lift (strict_complete_distance.lift_zmod_equidistribution_approximation C.succ_le_castSucc_chain (rel_C_L_finite _ _) (C.finsupp_from_box S)) = C.finsupp_from_box S :=
  interval_module_maps.projection_map_id (C.succ_sup_le_transfer S) (C.transfer_le_castSucc_sup S)
private theorem filtration_x.rel_toReal_eq_matroid_filtration_valuation (C : M.filtration_x) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    (M.rel (C.finsupp_from_box S) ((matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j : Fin C.n => C.c j.succ).row_at_label ι)).toReal = theta_log_map S := by
  rw [filtration_x.finsupp_from_box, ← interval_module_maps.pi_sub_lift_pow_commute_interval_module_maps, interval_module_maps.rel_pi_sub_lift_eq_sum,
    ENNReal.toReal_sum fun j _ => rel_C_L_finite _ _]
  rw [Finset.sum_congr rfl fun j _ =>
    interval_module_maps.rel_toReal_sub_eq S (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono (C.coeff_sequence_nonincreasing j)), Finset.sum_sub_distrib]
  have := Fin.sum_univ_succ fun k => theta_log_map (S ⊓ (C.c k).pow ι)
  have := Fin.sum_univ_castSucc fun k => theta_log_map (S ⊓ (C.c k).pow ι)
  simp [C.first, C.last, rank_bot_zero] at *
  linarith
theorem filtration_x.exists_order_hom_chain (C : M.filtration_x) (ι : Type) [Fintype ι] : ∃ f : M.Sub ι →o C.to_onnf_abbrev.Sub ι,
    (∀ S, val (f S) = val S) ∧ f ⊤ = ⊤ ∧ ∀ S (x : ι × Unit × Fin C.n → M.W),
      x ∈ matroid_structure_entropy_decomposition_determinant_4.lift_submodule_algebraic_endomorphism_submodule _ _ (f S).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
        (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.pow ι (C.c j.castSucc) ⊔ matroid_structure_entropy_decomposition_determinant_4.Sub.pow ι (C.c j.succ)).1 := by
  refine ⟨⟨fun S => strict_complete_distance.lift_zmod_equidistribution_approximation (M := M.tostrict_complete_distance) C.succ_le_castSucc_chain (rel_C_L_finite _ _) (C.finsupp_from_box S), fun S T l =>
    strict_complete_distance.monotone_product_matroid_lift (interval_module_maps.pi_sub_lift_monotone fun j => sup_le_sup_right (inf_le_inf_right _ l) _)⟩,
    fun S => ?_, ?_, fun S x => ?_⟩
  · erw [val_unfold, val_unfold, strict_complete_distance.volume_eq_rel_toReal, C.lift_transfer_id, C.rel_toReal_eq_matroid_filtration_valuation]
  · apply strict_complete_distance.lift_injective_product_matroid_lift
    erw [C.lift_transfer_id, strict_complete_distance.lift_top_2, filtration_x.finsupp_from_box, ← interval_module_maps.pi_sub_lift_pow_commute_interval_module_maps]
    simp [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono, C.coeff_sequence_nonincreasing]
  · exact (Iff.of_eq (congrArg (x ∈ ·.1) (C.lift_transfer_id S))).trans interval_module_maps.pi_submodule_lift_mem
def filtration_x.chain_order_hom (C : M.filtration_x) (ι : Type) [Fintype ι] : M.Sub ι →o C.to_onnf_abbrev.Sub ι :=
  (C.exists_order_hom_chain ι).choose
def filtration_x.chain_module_map (C : M.filtration_x) (x : M.F) : C.to_onnf_abbrev.F :=
  step_function_structure_entropy_decomposition_determinant.map_step_function (C.chain_order_hom Unit) (C.exists_order_hom_chain Unit).choose_spec.1
    (C.exists_order_hom_chain Unit).choose_spec.2.1 x
theorem filtration_x.lift_chain_hom_mem (C : M.filtration_x) {ι : Type} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit × Fin C.n → M.W) :
    x ∈ (strict_complete_distance.lift (C.chain_order_hom ι S)).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
      (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.pow ι (C.c j.castSucc) ⊔ matroid_structure_entropy_decomposition_determinant_4.Sub.pow ι (C.c j.succ)).1 :=
  (C.exists_order_hom_chain ι).choose_spec.2.2 S x
private theorem filtration_x.lift_chain_hom_eq_transfer (C : M.filtration_x) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    strict_complete_distance.lift (C.chain_order_hom ι S) = C.finsupp_from_box S :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => (C.lift_chain_hom_mem S x).trans interval_module_maps.pi_submodule_lift_mem.symm
theorem filtration_x.chain_hom_map_le (C : M.filtration_x) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R)
    (A : M.Sub ι) :
    (C.chain_order_hom ι A).map t ≤ C.chain_order_hom κ (A.map t) := by
  refine strict_complete_distance.real_inequality_chain_2.1 ?_
  erw [strict_complete_distance.lift_map_matrix_product_matroid_lift_3, C.lift_chain_hom_eq_transfer, C.lift_chain_hom_eq_transfer]
  exact sup_le ((interval_module_maps.pi_sub_lift_map_le t _).trans (interval_module_maps.pi_sub_lift_monotone fun j =>
    interval_module_maps.sup_inf_pow_map_le t A _ _)) (C.succ_sup_le_transfer _)
theorem filtration_x.chain_hom_comap_le (C : M.filtration_x) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (B : M.Sub κ) :
    C.chain_order_hom ι (B.preimage_2 t) ≤ (C.chain_order_hom κ B).preimage_2 t := by
  refine strict_complete_distance.real_inequality_chain_2.1 ?_
  erw [strict_complete_distance.comap_matrix_lift, C.lift_chain_hom_eq_transfer, C.lift_chain_hom_eq_transfer]
  refine le_inf ((matroid_structure_entropy_decomposition_determinant_4.Sub.map_comap_galois_connection _).le_u ((interval_module_maps.pi_sub_lift_map_le t _).trans
    (interval_module_maps.pi_sub_lift_monotone fun j => (interval_module_maps.sup_inf_pow_map_le t _ _ _).trans
      (sup_le_sup_right (inf_le_inf_right _ ((matroid_structure_entropy_decomposition_determinant_4.Sub.map_comap_galois_connection t).l_u_le B)) _))))
    (C.transfer_le_castSucc_sup _)
theorem filtration_x.chain_hom_sum_eq (C : M.filtration_x) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι)
    (B : M.Sub κ) :
    C.chain_order_hom (ι ⊕ κ) (A.sum_submodule B) = (C.chain_order_hom ι A).sum_submodule (C.chain_order_hom κ B) := by
  refine strict_complete_distance.lift_injective_product_matroid_lift (matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => (C.lift_chain_hom_mem _ x).trans ?_)
  erw [interval_module_maps.mem_inf_iff_pair_mem, C.lift_chain_hom_mem, C.lift_chain_hom_mem]
  simp only [interval_module_maps.sup_inf_pow_distrib, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup, forall_and]
end finite_strict_complete_distance

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R]
open normed_smul_metric_space
structure chain_transfer_class (M N : finite_strict_complete_distance.{u} R) where
  to_onnf_abbrev : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  length_preserved_by_graded : ∀ ι [Fintype ι] (A : M.Sub ι), theta_log_map (to_onnf_abbrev ι A) = theta_log_map A
  quotient_top_decomposition : ∀ ι [Fintype ι], to_onnf_abbrev ι ⊤ = ⊤
  map_le : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    (to_onnf_abbrev ι A).map t ≤ to_onnf_abbrev κ (A.map t)
  le_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ),
    to_onnf_abbrev ι (B.preimage_2 t) ≤ (to_onnf_abbrev κ B).preimage_2 t
  saturated_commutes_with_quotient : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ),
    to_onnf_abbrev (ι ⊕ κ) (A.sum_submodule B) = (to_onnf_abbrev ι A).sum_submodule (to_onnf_abbrev κ B)
def chain_transfer_class.to_module_map {M N : finite_strict_complete_distance.{u} R} (d : chain_transfer_class M N) (x : M.F) : N.F :=
  step_function_structure_entropy_decomposition_determinant.map_step_function (d.to_onnf_abbrev Unit) (d.length_preserved_by_graded Unit) (d.quotient_top_decomposition Unit) x
structure asymptotic_cone_structure {M N : finite_strict_complete_distance.{u} R} (d : chain_transfer_class M N) (V : M.F) (V' : N.F) : Prop where
  weight_inverse_exists : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map V) V'
  transitive_via : ∀ x, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (d.to_module_map V) V' (d.to_module_map x)
  invariant_2 : ∀ x, fin_sum_inclusion (d.to_module_map x) (d.to_module_map V) = fin_sum_inclusion x V
  dist_eq : ∀ x y, Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y)) atTop
    (𝓝 (dist (d.to_module_map x) (d.to_module_map y)))
def filtration_x.map_gen_x {M : finite_strict_complete_distance.{u} R} (C : M.filtration_x) : chain_transfer_class M C.to_onnf_abbrev where
  to_onnf_abbrev ι _ := C.chain_order_hom ι
  length_preserved_by_graded ι _ := fun A =>
    (val_unfold _).symm.trans (((C.exists_order_hom_chain ι).choose_spec.1 A).trans (val_unfold A))
  quotient_top_decomposition ι _ := (C.exists_order_hom_chain ι).choose_spec.2.1
  map_le := C.chain_hom_map_le
  le_comap := C.chain_hom_comap_le
  saturated_commutes_with_quotient := C.chain_hom_sum_eq
theorem filtration_x.cone_map_eq_cofinite_map {M : finite_strict_complete_distance.{u} R} (C : M.filtration_x) (x : M.F) : 
    C.map_gen_x.to_module_map x = C.chain_module_map x := rfl
def chain_transfer_class.comp {M N P : finite_strict_complete_distance.{u} R} (e : chain_transfer_class N P) (d : chain_transfer_class M N) : chain_transfer_class M P where
  to_onnf_abbrev ι _ := (e.to_onnf_abbrev ι).comp (d.to_onnf_abbrev ι)
  length_preserved_by_graded ι _ A := (e.length_preserved_by_graded ι _).trans (d.length_preserved_by_graded ι A)
  quotient_top_decomposition ι _ := (congrArg (e.to_onnf_abbrev ι) (d.quotient_top_decomposition ι)).trans (e.quotient_top_decomposition ι)
  map_le t A := (e.map_le t _).trans ((e.to_onnf_abbrev _).monotone (d.map_le t A))
  le_comap t B := ((e.to_onnf_abbrev _).monotone (d.le_comap t B)).trans (e.le_comap t _)
  saturated_commutes_with_quotient A B := (congrArg (e.to_onnf_abbrev _) (d.saturated_commutes_with_quotient A B)).trans (e.saturated_commutes_with_quotient _ _)
theorem chain_transfer_class.comp_coe_x {M N P : finite_strict_complete_distance.{u} R} (e : chain_transfer_class N P) (d : chain_transfer_class M N) (x : M.F) :
    (e.comp d).to_module_map x = e.to_module_map (d.to_module_map x) := rfl
def chain_transfer_class.cone_group_action_compat {M N : finite_strict_complete_distance.{u} R} (d : chain_transfer_class M N) {G : Type} [Group G] (a : group_action_on_matroid G M)
    (b : group_action_on_matroid G N) : Prop :=
  ∀ g ι [Fintype ι] (A : M.Sub ι), d.to_onnf_abbrev ι ((a.hom g).app ι A) = (b.hom g).app ι (d.to_onnf_abbrev ι A)

def interval_module (M : finite_strict_complete_distance.{u} R) (b a : M.Sub Unit) (h : b ≤ a) : finite_strict_complete_distance.{u} R :=
  M.tostrict_complete_distance.e_is_idempotent a b h (rel_C_L_finite _ _)
theorem product_metric_is_metric {J : Type} [Fintype J] (M : J → finite_strict_complete_distance.{u} R) :
    distance_axioms_entropy_decomposition_determinant (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x fun j => (M j).tomatroid_structure_entropy_decomposition_determinant_4)
    fun A B => ∑ j, (M j).rel (matroid_structure_entropy_decomposition_determinant_4.piLift_sections A j) (matroid_structure_entropy_decomposition_determinant_4.piLift_sections B j) := interval_module_maps.product_metric_is_metric M
theorem product_metric_strict {J : Type} [Fintype J] (M : J → finite_strict_complete_distance.{u} R) :
    strict_complete_finite_distance (distance_structure_entropy_decomposition_determinant.of_exists_and_bound (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x fun j => (M j).tomatroid_structure_entropy_decomposition_determinant_4)
    (fun A B => ∑ j, (M j).rel (matroid_structure_entropy_decomposition_determinant_4.piLift_sections A j) (matroid_structure_entropy_decomposition_determinant_4.piLift_sections B j)) (product_metric_is_metric M)) :=
  interval_module_maps.product_metric_strict M _
def iInf_mem_x {J : Type} [Fintype J] (M : J → finite_strict_complete_distance.{u} R) : finite_strict_complete_distance.{u} R :=
  finite_strict_complete_distance.of_exists_and_bound (distance_structure_entropy_decomposition_determinant.of_exists_and_bound (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x fun j => (M j).tomatroid_structure_entropy_decomposition_determinant_4)
    (fun A B => ∑ j, (M j).rel (matroid_structure_entropy_decomposition_determinant_4.piLift_sections A j) (matroid_structure_entropy_decomposition_determinant_4.piLift_sections B j)) (product_metric_is_metric M)) (product_metric_strict M)
def interval_submodule_map {M : finite_strict_complete_distance.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    M.Sub ι →o (M.interval_module b a h).Sub ι where
  toFun S := strict_complete_distance.lift_zmod_equidistribution_approximation h (rel_C_L_finite _ _) (S.preimage_2 (ite_choice R fun i => (i, ())))
  monotone' _ _ l := strict_complete_distance.monotone_product_matroid_lift ((matroid_structure_entropy_decomposition_determinant_4.Sub.map_comap_galois_connection _).monotone_u l)
private theorem interval_lift_eq_meet_join {M : finite_strict_complete_distance.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι]
    (S : M.Sub ι) : strict_complete_distance.lift (interval_submodule_map h ι S) = interval_module_maps.up ι (S ⊓ a.pow ι ⊔ b.pow ι) :=
  interval_module_maps.proj_interval_up h S
theorem interval_rank_subtraction {M : finite_strict_complete_distance.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι]
    (S : M.Sub ι) :
    theta_log_map (interval_submodule_map h ι S) = theta_log_map (S ⊓ a.pow ι) - theta_log_map (S ⊓ b.pow ι) := by
  erw [strict_complete_distance.volume_eq_rel_toReal, interval_lift_eq_meet_join, ← interval_module_maps.up_pow_commutes, interval_module_maps.rel_up_eq_rel_interval_module_maps_3,
    interval_module_maps.rel_toReal_sub_eq S (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono h)]
theorem interval_val_lipschitz {M : finite_strict_complete_distance.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (S T : M.Sub Unit) (l : T ≤ S) :
    val (interval_submodule_map h Unit S) - val (interval_submodule_map h Unit T) ≤ 1 * (val S - val T) := by
  simp only [val_unfold, interval_rank_subtraction, one_mul]
  have h1 := rank_modular_law_matroid_filtration_valuation T (S ⊓ a.pow Unit)
  rw [← inf_assoc, inf_eq_left.2 l] at h1
  linarith [val_strictMono_x.monotone (sup_le l inf_le_left : T ⊔ S ⊓ a.pow Unit ≤ S),
    val_strictMono_x.monotone (inf_le_inf_right (b.pow Unit) l)]
theorem interval_map_preserves_top {M : finite_strict_complete_distance.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    interval_submodule_map h ι ⊤ = ⊤ :=
  strict_complete_distance.lift_injective_product_matroid_lift (by
    erw [interval_lift_eq_meet_join, strict_complete_distance.lift_top_2, top_inf_eq, sup_eq_left.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono h),
      interval_module_maps.up_pow_commutes])
theorem interval_map_preserves_bot {M : finite_strict_complete_distance.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    interval_submodule_map h ι ⊥ = ⊥ :=
  strict_complete_distance.lift_injective_product_matroid_lift (by
    erw [interval_lift_eq_meet_join, strict_complete_distance.lift_bot_x, bot_inf_eq, bot_sup_eq, interval_module_maps.up_pow_commutes])
def lattice_homomorphism_construction {M : finite_strict_complete_distance.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (x : M.F) : (M.interval_module b a h).F :=
  step_function_structure_entropy_decomposition_determinant.lipschitz_map_step_function (interval_submodule_map h Unit) 1 (interval_val_lipschitz h) (interval_map_preserves_top h Unit) (interval_map_preserves_bot h Unit) x
end finite_strict_complete_distance

end entropy_decomposition_determinant
