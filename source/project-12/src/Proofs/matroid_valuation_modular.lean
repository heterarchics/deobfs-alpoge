module

public import Proofs.submodule_relation_properties
public import Proofs.step_function_normed_space
import Proofs.submodule_rank_relation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] (M : finite_strict_complete_distance.{u} R)
abbrev Sub (ι : Type) := M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
def log_cubed_bound (A : M.Sub ι) : ℝ := (M.rel A ⊥).toReal
theorem exists_isLUB_x (s : Set (M.Sub ι)) : ∃ b, IsLUB s b := ultrafilter_limit_completeness.exists_lub_of_set s
theorem exists_isGLB_x (s : Set (M.Sub ι)) : ∃ b, IsGLB s b := ultrafilter_limit_completeness.exists_isGLB_submodule s
theorem modular_law (A B : M.Sub ι) : log_cubed_bound (A ⊔ B) + log_cubed_bound (A ⊓ B) = log_cubed_bound A + log_cubed_bound B := ultrafilter_limit_completeness.rank_modular_law_ultrafilter_limit_completeness_2 A B
theorem val_strictMono_x : StrictMono (log_cubed_bound : M.Sub ι → ℝ) := ultrafilter_limit_completeness.rank_strict_mono_ultrafilter_limit_completeness_2
theorem monotone_seq_converges (a : ℕ → M.Sub ι) (h : Monotone a) (_ : BddAbove (Set.range fun n => log_cubed_bound (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => log_cubed_bound (a n)) atTop (𝓝 (log_cubed_bound b)) := ultrafilter_limit_completeness.rank_tendsto_monotone_seq a h
theorem antitone_seq_converges (a : ℕ → M.Sub ι) (h : Antitone a) (_ : BddBelow (Set.range fun n => log_cubed_bound (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => log_cubed_bound (a n)) atTop (𝓝 (log_cubed_bound b)) := ultrafilter_limit_completeness.rank_tendsto_antitone_seq a h
theorem val_bot_eq_zero_matroid_filtration_valuation : log_cubed_bound (⊥ : M.Sub ι) = 0 := by rw [log_cubed_bound, M.rel_eq_zero_of_le_modular_lattice_metric le_rfl]; rfl
instance : valued_complete_lattice (M.Sub ι) where
  __ := (inferInstance : Lattice (M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι))
  __ := (inferInstance : BoundedOrder (M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι))
  sSup s := (exists_isLUB_x s).choose
  sInf s := (exists_isGLB_x s).choose
  isLUB_sSup s := (exists_isLUB_x s).choose_spec
  isGLB_sInf s := (exists_isGLB_x s).choose_spec
  val := log_cubed_bound
  val_add_lattice := modular_law
  strict := val_strictMono_x
  up := monotone_seq_converges
  down := antitone_seq_converges
  val_bot := val_bot_eq_zero_matroid_filtration_valuation
theorem val_unfold (A : M.Sub ι) : val A = log_cubed_bound A := rfl
def top_val (M : finite_strict_complete_distance.{u} R) : ℝ := log_cubed_bound (⊤ : M.Sub Unit)
theorem val_top_formula : log_cubed_bound (⊤ : M.Sub ι) = Fintype.card ι * M.top_val := by
  rw [log_cubed_bound, ultrafilter_limit_completeness.relation_top_bottom_cardinality_scaling, ENNReal.toReal_mul, ENNReal.toReal_natCast, top_val, log_cubed_bound]
theorem entropy_map_add_comap (t : Matrix κ ι R) (A : M.Sub ι) : log_cubed_bound A = log_cubed_bound (A.map t) + log_cubed_bound (A ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥) :=
  ultrafilter_limit_completeness.rank_decomposition_rel_bot (ultrafilter_limit_completeness.rel_map_adjunction _ t A ⊥)
theorem entropy_of_sum_add (A : M.Sub ι) (B : M.Sub κ) : log_cubed_bound (A.Sub_sum B : M.Sub (ι ⊕ κ)) = log_cubed_bound A + log_cubed_bound B := by
  rw [log_cubed_bound, ultrafilter_limit_completeness.rel_prod_bot_eq, ENNReal.toReal_add (ultrafilter_limit_completeness.rank_relation_finite _ _) (ultrafilter_limit_completeness.rank_relation_finite _ _), log_cubed_bound, log_cubed_bound]
abbrev F (M : finite_strict_complete_distance.{u} R) := step_function_structure_entropy_decomposition_determinant (M.Sub Unit)
theorem rank_relation_finite (A B : M.Sub ι) : M.rel A B ≠ ∞ := ultrafilter_limit_completeness.rank_relation_finite A B
theorem rel_eq_ofReal (A B : M.Sub ι) : M.rel A B = ENNReal.ofReal (valued_lattice.rel A B) := by
  have h : valued_lattice.rel A B = (M.rel A B).toReal := sub_eq_of_eq_add (ultrafilter_limit_completeness.rank_add_rank_inf_eq_rank A B)
  rw [h, ENNReal.ofReal_toReal (rank_relation_finite A B)]
theorem rel_toReal (A B : M.Sub ι) : (M.rel A B).toReal = valued_lattice.rel A B := by
  rw [rel_eq_ofReal, ENNReal.toReal_ofReal (valued_lattice.rel_nonneg_modular_lattice_metric_2 A B)]
theorem val_eq_M_val : entropy_decomposition_determinant.top_val (M.Sub Unit) = M.top_val := rfl
theorem sub_rank_eq_card : entropy_decomposition_determinant.top_val (M.Sub ι) = Fintype.card ι * M.top_val := val_top_formula
theorem entropy_pi_eq_sum {J : Type} [Fintype J] (A : J → M.Sub ι) : log_cubed_bound (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod A : M.Sub (ι × J)) = ∑ j, log_cubed_bound (A j) := by
  rw [log_cubed_bound, ← matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_iinf_bot, M.rel_pi_sum_decomposition, ENNReal.toReal_sum fun _ _ => rank_relation_finite _ _]
  rfl
theorem valuation_pow_gamma_ordered_group_construction (U : M.Sub Unit) : log_cubed_bound (U.pow ι : M.Sub ι) = Fintype.card ι * log_cubed_bound U := by
  rw [log_cubed_bound, ← matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_bot, ultrafilter_limit_completeness.rel_pow_eq_card_mul_ultrafilter_limit_completeness_2, ENNReal.toReal_mul, ENNReal.toReal_natCast, log_cubed_bound]
theorem rank_le_of_map (t : Matrix κ ι R) (A : M.Sub ι) : log_cubed_bound (A.map t : M.Sub κ) ≤ log_cubed_bound A :=
  (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (entropy_map_add_comap t A).ge
theorem entropy_comap_add (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (A : M.Sub ι) :
    log_cubed_bound A = log_cubed_bound (A.map_algEndo f : M.Sub ι) + log_cubed_bound (A ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.comap_algEndo f ⊥) :=
  ultrafilter_limit_completeness.rank_decomposition_rel_bot (ultrafilter_limit_completeness.rel_map_eq_rel_map_inv _ f A ⊥)
theorem rel_map_le_matroid_filtration_valuation (t : Matrix κ ι R) (A B : M.Sub ι) : valued_lattice.join_meet_val_diff (A.map t : M.Sub κ) (B.map t) ≤ valued_lattice.join_meet_val_diff A B := by
  simp only [valued_lattice.r_decomposition_identity, ← rel_toReal]
  gcongr
  exacts [rank_relation_finite _ _, M.rel_le_of_monotone_val_preserving t A B, rank_relation_finite _ _, M.rel_le_of_monotone_val_preserving t B A]
theorem rel_comap_le_matroid_filtration_valuation (t : Matrix κ ι R) (A B : M.Sub κ) :
    valued_lattice.join_meet_val_diff (A.reindex_T t : M.Sub ι) (B.reindex_T t) ≤ valued_lattice.join_meet_val_diff A B := by
  simp only [valued_lattice.r_decomposition_identity, ← rel_toReal]
  gcongr
  exacts [rank_relation_finite _ _, M.rel_comap_le_ultrafilter_limit_completeness_2 t A B, rank_relation_finite _ _, M.rel_comap_le_ultrafilter_limit_completeness_2 t B A]
theorem map_iSup_commutes {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub ι) :
    ((⨆ j, A j).map t : M.Sub κ) = ⨆ j, ((A j).map t : M.Sub κ) := (matroid_structure_entropy_decomposition_determinant_2.Sub.map_comap_galois_connection t).l_iSup
theorem comap_iInf_x {J : Sort*} (t : Matrix κ ι R) (A : J → M.Sub κ) :
    ((⨅ j, A j).reindex_T t : M.Sub ι) = ⨅ j, ((A j).reindex_T t : M.Sub ι) := (matroid_structure_entropy_decomposition_determinant_2.Sub.map_comap_galois_connection t).u_iInf
theorem sub_sup_val_eq_iSup_val {J : Type} [Finite J] (A : J → M.Sub ι) : (⨆ j, A j).1 = ⨆ j, (A j).1 := by
  have := Fintype.ofFinite J
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, matroid_structure_entropy_decomposition_determinant_2.Sub.finset_sup_sub_coe]
theorem sup_span_matrix_eq_map (t : Matrix κ ι R) (U : ι → M.Sub Unit) : (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun k => t k i) (U i) : M.Sub κ) =
    (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod U).map (Matrix.of fun k (p : Unit × ι) => t k p.2) :=
  Subtype.ext ((sub_sup_val_eq_iSup_val _).trans (ultrafilter_limit_completeness.sup_span_matrix_eq_map t U))
theorem sub_pow_val_bound (S T : M.Sub Unit) (_ : T ≤ S) :
    val (S.pow ι : M.Sub ι) - val (T.pow ι : M.Sub ι) ≤ Fintype.card ι * (val S - val T) := by
  simp only [val_unfold, valuation_pow_gamma_ordered_group_construction, mul_sub, le_refl]
def sub_module_finite_indexed (ι : Type) [Fintype ι] (x : M.F) : step_function_structure_entropy_decomposition_determinant (M.Sub ι) :=
  step_function_structure_entropy_decomposition_determinant.map_step_lipschitz ⟨matroid_structure_entropy_decomposition_determinant_2.Sub.pow ι, fun _ _ => matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_mono⟩ (Fintype.card ι) sub_pow_val_bound matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_top matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_bot x
@[simp] theorem sub_module_step_eq_pow_step (x : M.F) (a : ℝ) : (sub_module_finite_indexed ι x).step a = (x.step a).pow ι := rfl

def preserves_length {M N : finite_strict_complete_distance.{u} R} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) : Prop :=
  ∀ ι [Fintype ι] (A : M.Sub ι), log_cubed_bound (M := N) (φ.app ι A) = log_cubed_bound A
namespace preserves_length
variable {M N P : finite_strict_complete_distance.{u} R} {φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2} (h : preserves_length φ)
theorem to_nnreal_instance (M : finite_strict_complete_distance.{u} R) : preserves_length (matroid_structure_entropy_decomposition_determinant_2.Hom.to_nnreal_instance M.tomatroid_structure_entropy_decomposition_determinant_2) := fun _ _ _ => rfl
include h
theorem comp {ψ : N.tomatroid_structure_entropy_decomposition_determinant_2.Hom P.tomatroid_structure_entropy_decomposition_determinant_2} (h' : preserves_length ψ) : preserves_length (ψ.comp φ) := fun ι _ A => (h' ι _).trans (h ι A)
theorem preserves_length_rel_eq (A B : M.Sub ι) : valued_lattice.rel (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = valued_lattice.rel A B := by
  simp only [valued_lattice.rel, val_unfold, ← φ.hom_map_inf_hom_submodule_lattice_action_2, h ι]
theorem rel (A B : M.Sub ι) : N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  rw [rel_eq_ofReal, rel_eq_ofReal, h.preserves_length_rel_eq]
theorem join_meet_val_diff (A B : M.Sub ι) : valued_lattice.join_meet_val_diff (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = valued_lattice.join_meet_val_diff A B := by
  rw [valued_lattice.r_decomposition_identity, valued_lattice.r_decomposition_identity, h.preserves_length_rel_eq, h.preserves_length_rel_eq]
theorem gamma_order_anti_lex {A B : M.Sub ι} : φ.app ι A ≤ φ.app ι B ↔ A ≤ B :=
  ⟨fun l => valued_lattice.le_of_rel_nonpos_modular_lattice_metric_2 ((h.preserves_length_rel_eq A B).symm.trans (valued_lattice.rel_eq_zero_of_le_modular_lattice_metric l)).le, φ.mono⟩
theorem embedding_zero_component_injective : Function.Injective (φ.app ι) := fun _ _ e => le_antisymm (h.gamma_order_anti_lex.1 e.le) (h.gamma_order_anti_lex.1 e.ge)
theorem top_val : N.top_val = M.top_val := by rw [finite_strict_complete_distance.top_val, ← φ.hom_map_top_hom_submodule_lattice_action_2, h, finite_strict_complete_distance.top_val]
theorem app_iSup {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  ultrafilter_limit_completeness.map_preserves_sup_ultrafilter_limit_completeness (L := M.Sub ι) (L' := N.Sub ι) (φ.app ι) (h ι) A
theorem app_iInf {J : Sort*} (A : J → M.Sub ι) :
    φ.app ι (⨅ j, A j) = (⨅ j, φ.app ι (A j) : N.Sub ι) :=
  ultrafilter_limit_completeness.map_preserves_inf_ultrafilter_limit_completeness (L := M.Sub ι) (L' := N.Sub ι) (φ.app ι) (h ι) A
end preserves_length
theorem rel_preserving_hom_is_isomorphism {M N : finite_strict_complete_distance.{u} R} {φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2}
    (h : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : preserves_length φ := fun ι _ A => by
  rw [log_cubed_bound, ← φ.hom_map_bot_hom_submodule_lattice_action_2, h, log_cubed_bound]
def cone_maps_to_cone {M N : finite_strict_complete_distance.{u} R} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) (h : ∀ A : M.Sub Unit, log_cubed_bound (M := N) (φ.app Unit A) = log_cubed_bound A)
    (x : M.F) : N.F :=
  step_function_structure_entropy_decomposition_determinant.ball_map (⟨φ.app Unit, OrderHomClass.mono (φ.app Unit)⟩ : M.Sub Unit →o N.Sub Unit) h (φ.app Unit).map_top' x
end finite_strict_complete_distance

end entropy_decomposition_determinant
