module

public import Proofs.submodule_relation_cauchy
public import Proofs.complete_metric_smul_module
import Proofs.submodule_rank_modularity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] (M : finite_strict_complete_distance.{u} R)
abbrev Sub (ι : Type) := M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
def theta_log_map (A : M.Sub ι) : ℝ := (M.rel A ⊥).toReal
theorem exists_isLUB_2 (s : Set (M.Sub ι)) : ∃ b, IsLUB s b := ultrafilter_limit_completeness.submodule_set_has_lub s
theorem exists_isGLB_x (s : Set (M.Sub ι)) : ∃ b, IsGLB s b := ultrafilter_limit_completeness.submodule_set_has_glb s
theorem rank_modular_law_matroid_filtration_valuation (A B : M.Sub ι) : theta_log_map (A ⊔ B) + theta_log_map (A ⊓ B) = theta_log_map A + theta_log_map B :=
  ultrafilter_limit_completeness.rank_modular_law_ultrafilter_limit_completeness_3 A B
theorem val_strictMono_x : StrictMono (theta_log_map : M.Sub ι → ℝ) := ultrafilter_limit_completeness.rank_strict_mono_ultrafilter_limit_completeness_3
theorem rank_monotone_limit_exists (a : ℕ → M.Sub ι) (h : Monotone a) (_ : BddAbove (Set.range fun n => theta_log_map (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => theta_log_map (a n)) atTop (𝓝 (theta_log_map b)) :=
  ultrafilter_limit_completeness.monotone_seq_has_limit_ultrafilter_limit_completeness a h
theorem lift_comp_eq_id (a : ℕ → M.Sub ι) (h : Antitone a) (_ : BddBelow (Set.range fun n => theta_log_map (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => theta_log_map (a n)) atTop (𝓝 (theta_log_map b)) :=
  ultrafilter_limit_completeness.antitone_seq_has_limit_ultrafilter_limit_completeness a h
theorem rank_bot_zero : theta_log_map (⊥ : M.Sub ι) = 0 := by simp [theta_log_map, M.rel_zero_of_le le_rfl]
instance : valued_complete_lattice (M.Sub ι) where
  __ := (inferInstance : Lattice (M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι))
  __ := (inferInstance : BoundedOrder (M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι))
  sSup s := (exists_isLUB_2 s).choose
  sInf s := (exists_isGLB_x s).choose
  isLUB_sSup s := (exists_isLUB_2 s).choose_spec
  isGLB_sInf s := (exists_isGLB_x s).choose_spec
  val := theta_log_map
  val_add_modular := rank_modular_law_matroid_filtration_valuation
  strict := val_strictMono_x
  up := rank_monotone_limit_exists
  down := lift_comp_eq_id
  val_bot := rank_bot_zero
theorem val_unfold (A : M.Sub ι) : val A = theta_log_map A := rfl
def lift_sum_formula (M : finite_strict_complete_distance.{u} R) : ℝ := theta_log_map (⊤ : M.Sub Unit)
theorem rank_top_formula : theta_log_map (⊤ : M.Sub ι) = Fintype.card ι * M.lift_sum_formula := by
  rw [theta_log_map, ultrafilter_limit_completeness.rel_top_bot_cardinality, ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
theorem rank_map_decomposition (t : Matrix κ ι R) (A : M.Sub ι) :
    theta_log_map A = theta_log_map (A.map t) + theta_log_map (A ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥) :=
  ultrafilter_limit_completeness.rank_decomposition_via_relation (ultrafilter_limit_completeness.rel_map_commutation M.todistance_structure_entropy_decomposition_determinant t A ⊥)
theorem rank_direct_sum_additive (A : M.Sub ι) (B : M.Sub κ) : theta_log_map (A.sum_submodule B : M.Sub (ι ⊕ κ)) = theta_log_map A + theta_log_map B := by
  simp [theta_log_map, ultrafilter_limit_completeness.rel_join_bot_add, ENNReal.toReal_add, ultrafilter_limit_completeness.rel_C_L_finite]
abbrev F (M : finite_strict_complete_distance.{u} R) := step_function_structure_entropy_decomposition_determinant (M.Sub Unit)
theorem rel_C_L_finite (A B : M.Sub ι) : M.rel A B ≠ ∞ := ultrafilter_limit_completeness.rel_C_L_finite A B
theorem rel_toReal_eq_rel (A B : M.Sub ι) : (M.rel A B).toReal = valued_lattice.rel A B :=
  eq_sub_of_add_eq (ultrafilter_limit_completeness.rank_additivity A B).symm
theorem rel_eq_ofReal_rel (A B : M.Sub ι) : M.rel A B = ENNReal.ofReal (valued_lattice.rel A B) := by
  rw [← rel_toReal_eq_rel, ENNReal.ofReal_toReal (rel_C_L_finite A B)]
theorem val_eq_M_val : entropy_decomposition_determinant.lift_sum_formula (M.Sub Unit) = M.lift_sum_formula := rfl
theorem entropy_sub_fintype_card : entropy_decomposition_determinant.lift_sum_formula (M.Sub ι) = Fintype.card ι * M.lift_sum_formula := rank_top_formula
theorem rank_of_pi_sub_eq_sum_rank {J : Type} [Fintype J] (A : J → M.Sub ι) :
    theta_log_map (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A : M.Sub (ι × J)) = ∑ j, theta_log_map (A j) := by
  rw [theta_log_map, ← matroid_structure_entropy_decomposition_determinant_4.Sub.pi_bot_eq_bot, ultrafilter_limit_completeness.rel_pi_eq_sum_submodule_relation_properties, ENNReal.toReal_sum fun _ _ => rel_C_L_finite _ _]; rfl
theorem sub_measure_pow_scaling (U : M.Sub Unit) : theta_log_map (U.pow ι : M.Sub ι) = Fintype.card ι * theta_log_map U := by
  rw [theta_log_map, ← matroid_structure_entropy_decomposition_determinant_4.Sub.bot_pow_eq_bot, ultrafilter_limit_completeness.rel_pow_eq_card_mul_ultrafilter_limit_completeness_3, ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
theorem rank_map_leq (t : Matrix κ ι R) (A : M.Sub ι) : theta_log_map (A.map t : M.Sub κ) ≤ theta_log_map A :=
  (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans_eq (rank_map_decomposition t A).symm
theorem rank_decompose_via_hom (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (A : M.Sub ι) :
    theta_log_map A = theta_log_map (A.sub_map_by_endomorphism f : M.Sub ι) + theta_log_map (A ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_by_endomorphism f ⊥) :=
  ultrafilter_limit_completeness.rank_decomposition_via_relation (ultrafilter_limit_completeness.rel_square_matrix_adj M.todistance_structure_entropy_decomposition_determinant f A ⊥)
private theorem map_contracting {A B : M.Sub ι} {C D : M.Sub κ} (h : M.rel C D ≤ M.rel A B)
    (h' : M.rel D C ≤ M.rel B A) : valued_lattice.D1_lt_d C D ≤ valued_lattice.D1_lt_d A B := by
  simp only [valued_lattice.dist_eq_rel_add, ← rel_toReal_eq_rel]
  gcongr <;> simp [rel_C_L_finite, *]
theorem relation_measure_map_le (t : Matrix κ ι R) (A B : M.Sub ι) :
    valued_lattice.D1_lt_d (A.map t : M.Sub κ) (B.map t) ≤ valued_lattice.D1_lt_d A B :=
  map_contracting (ultrafilter_limit_completeness.rel_monotone_map_le M.todistance_structure_entropy_decomposition_determinant t A B) (ultrafilter_limit_completeness.rel_monotone_map_le M.todistance_structure_entropy_decomposition_determinant t B A)
theorem relation_measure_comap_le (t : Matrix κ ι R) (A B : M.Sub κ) :
    valued_lattice.D1_lt_d (A.preimage_2 t : M.Sub ι) (B.preimage_2 t) ≤ valued_lattice.D1_lt_d A B :=
  map_contracting (ultrafilter_limit_completeness.rel_monotone_under_map M.todistance_structure_entropy_decomposition_determinant t A B) (ultrafilter_limit_completeness.rel_monotone_under_map M.todistance_structure_entropy_decomposition_determinant t B A)
theorem map_sup_commutes {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub ι) :
    ((⨆ j, A j).map t : M.Sub κ) = ⨆ j, ((A j).map t : M.Sub κ) :=
  (matroid_structure_entropy_decomposition_determinant_4.Sub.map_comap_galois_connection t).l_iSup
theorem comap_inf_commutes {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub κ) :
    ((⨅ j, A j).preimage_2 t : M.Sub ι) = ⨅ j, ((A j).preimage_2 t : M.Sub ι) :=
  (matroid_structure_entropy_decomposition_determinant_4.Sub.map_comap_galois_connection t).u_iInf
theorem carrier_sup_eq_iSup_carrier {J : Type} [Finite J] (A : J → M.Sub ι) : (⨆ j, A j).1 = ⨆ j, (A j).1 := by
  cases nonempty_fintype J
  rw [← Finset.sup_univ_eq_iSup A, matroid_structure_entropy_decomposition_determinant_4.Sub.finset_sup_carrier, Finset.sup_univ_eq_iSup]
theorem sup_diagonal_map_eq_map_pi (t : Matrix κ ι R) (U : ι → M.Sub Unit) :
    (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun k => t k i) (U i) : M.Sub κ) =
    (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x U).map (Matrix.of fun k (p : Unit × ι) => t k p.2) :=
  Subtype.ext (by rw [carrier_sup_eq_iSup_carrier]; exact ultrafilter_limit_completeness.sup_diagonal_map_eq_map_pi t U)
theorem val_pow_sub_diff_le_card_mul_diff (S T : M.Sub Unit) (_ : T ≤ S) :
    val (S.pow ι : M.Sub ι) - val (T.pow ι : M.Sub ι) ≤ Fintype.card ι * (val S - val T) :=
  by simp only [val_unfold, sub_measure_pow_scaling, mul_sub, le_refl]
def rank_of_pow_sub_def (ι : Type) [Fintype ι] (x : M.F) : step_function_structure_entropy_decomposition_determinant (M.Sub ι) :=
  step_function_structure_entropy_decomposition_determinant.lipschitz_map_step_function ⟨matroid_structure_entropy_decomposition_determinant_4.Sub.pow ι, fun _ _ => matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono⟩ (Fintype.card ι) val_pow_sub_diff_le_card_mul_diff matroid_structure_entropy_decomposition_determinant_4.Sub.pow_top_eq_top_submodule_rank_relation_3
    matroid_structure_entropy_decomposition_determinant_4.Sub.bot_pow_eq_bot x
@[simp] theorem sub_module_step_eq_pow_step (x : M.F) (a : ℝ) : (rank_of_pow_sub_def ι x).step a = (x.step a).pow ι := rfl

def preserves_length {M N : finite_strict_complete_distance.{u} R} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4) : Prop :=
  ∀ ι [Fintype ι] (A : M.Sub ι), theta_log_map (M := N) (φ.app ι A) = theta_log_map A
namespace preserves_length
variable {M N P : finite_strict_complete_distance.{u} R} {φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4} (h : preserves_length φ)
theorem identity_is_polynomial_growth (M : finite_strict_complete_distance.{u} R) : preserves_length (matroid_structure_entropy_decomposition_determinant_4.Hom.identity_is_polynomial_growth M.tomatroid_structure_entropy_decomposition_determinant_4) := fun _ _ _ => by simp
include h
theorem comp {ψ : N.tomatroid_structure_entropy_decomposition_determinant_4.Hom P.tomatroid_structure_entropy_decomposition_determinant_4} (h' : preserves_length ψ) : preserves_length (ψ.comp φ) :=
  fun ι _ A => by simp [h ι A, h' ι]
theorem relation_measure_preserved_by_hom (A B : M.Sub ι) :
    valued_lattice.rel (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = valued_lattice.rel A B := by
  simp only [valued_lattice.rel, ← matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_inf_hom_submodule_lattice_action_3, val_unfold, h ι]
theorem rel (A B : M.Sub ι) : N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  rw [rel_eq_ofReal_rel, rel_eq_ofReal_rel, h.relation_measure_preserved_by_hom]
theorem D1_lt_d (A B : M.Sub ι) : valued_lattice.D1_lt_d (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = valued_lattice.D1_lt_d A B := by
  rw [valued_lattice.dist_eq_rel_add, valued_lattice.dist_eq_rel_add, h.relation_measure_preserved_by_hom, h.relation_measure_preserved_by_hom]
theorem iff_not_succ {A B : M.Sub ι} : φ.app ι A ≤ φ.app ι B ↔ A ≤ B :=
  ⟨fun e => valued_lattice.le_of_rel_nonpos_modular_lattice_metric_3 ((h.relation_measure_preserved_by_hom A B).symm.trans (valued_lattice.rel_zero_of_le e)).le, (φ.mono ·)⟩
theorem implies_injective_at_zero : Function.Injective (φ.app ι) :=
  fun _ _ e => le_antisymm (h.iff_not_succ.1 e.le) (h.iff_not_succ.1 e.ge)
theorem lift_sum_formula : N.lift_sum_formula = M.lift_sum_formula := by simpa [finite_strict_complete_distance.lift_sum_formula] using h Unit ⊤
theorem phi_app_iSup {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  ultrafilter_limit_completeness.map_preserves_supsup (φ.app ι) (fun A => h ι A) A
theorem phi_app_iInf {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨅ j, A j) = (⨅ j, φ.app ι (A j) : N.Sub ι) :=
  ultrafilter_limit_completeness.map_iInf_2 (φ.app ι) (fun A => h ι A) A
end preserves_length
theorem rel_preserving_implies_embedding {M N : finite_strict_complete_distance.{u} R} {φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4}
    (h : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : preserves_length φ :=
  fun ι _ A => by simpa [theta_log_map] using congrArg ENNReal.toReal (h ι A ⊥)
def lift_filter_from_submodule {M N : finite_strict_complete_distance.{u} R} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (h : ∀ A : M.Sub Unit, theta_log_map (M := N) (φ.app Unit A) = theta_log_map A) (x : M.F) : N.F :=
  step_function_structure_entropy_decomposition_determinant.map_step_function (⟨φ.app Unit, OrderHomClass.mono (φ.app Unit)⟩ : M.Sub Unit →o N.Sub Unit) h
    (φ.app Unit).map_top' x
end finite_strict_complete_distance

end entropy_decomposition_determinant
