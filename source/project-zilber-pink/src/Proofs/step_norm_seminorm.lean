module

public import Proofs.cone_isometry_preservation
public import Proofs.measure_cell_lattice
import Proofs.measurable_idempotent_measure
import Proofs.coe_pairing_norm

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} {ι : Type} [Fintype ι]
open normed_smul_metric_space
theorem idempotent_step_decomposition {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (a : ℝ) (ha : x.measure_m_equals_opaque_constant {a} = 0) :
    ∃ e : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra, e * e = e ∧ matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism e ⊤ = x.step a ∧
      matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism (1 - e) ⊤ = x'.step (-a) :=
  matroid_structure_entropy_decomposition_determinant_4.compl_pair_gives_idempotent (h.is_compl ha)
theorem bilinear_form_tau_equivalence {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (_hm : x.step_mean = 0) (S : M.Sub Unit) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' S ↔
    ∀ a, x.measure_m_equals_opaque_constant {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) :=
  h.equality_characterization S
def rank_in_subset (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : ℝ := theta_log_map (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism f (⊤ : M.Sub Unit))
theorem step_norm_nonneg (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : 0 ≤ rank_in_subset f := ENNReal.toReal_nonneg
theorem seminorm_faithful {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} : rank_in_subset f = 0 ↔ f = 0 := by
  rw [rank_in_subset, ← submodule_rank_support.annihilator_top_eq_bot_iff]
  exact ⟨fun h => of_not_not fun kernel_nonzero =>
    (val_strictMono_x (bot_lt_iff_ne_bot.2 kernel_nonzero)).ne (rank_bot_zero.trans h.symm), fun h => by rw [h, rank_bot_zero]⟩
theorem measure_subadditivity_drop_distance_truncation (f g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : rank_in_subset (f + g) ≤ rank_in_subset f + rank_in_subset g :=
  (val_strictMono_x.monotone (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_add_le f g ⊤)).trans (submodule_rank_support.rank_sup_le_sum _ _)
theorem seminorm_negation_invariance (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : rank_in_subset (-f) = rank_in_subset f :=
  congrArg theta_log_map (submodule_rank_support.annihilator_neg_eq f ⊤)
theorem seminorm_submultiplicative (f g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : rank_in_subset (f * g) ≤ rank_in_subset f ∧ rank_in_subset (f * g) ≤ rank_in_subset g := by
  refine ⟨val_strictMono_x.monotone (submodule_rank_support.top_seminorm_mul_le_fst f g), ?_⟩
  rw [rank_in_subset, rank_in_subset, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_mul]
  exact submodule_rank_support.rank_annihilator_le_rank f _
theorem seminorm_orthogonal_idempotent_additivity {e e' : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (he : e * e = e) (coroot_commutes_with_other_e : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : rank_in_subset (e + e') = rank_in_subset e + rank_in_subset e' := by
  obtain ⟨hs, hi⟩ := submodule_rank_support.orthogonal_idempotent_annihilator_decomp (ι := Unit) he coroot_commutes_with_other_e h h'
  have hm := rank_modular_law_matroid_filtration_valuation (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism e (⊤ : M.Sub Unit)) (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism e' ⊤)
  rw [hi, rank_bot_zero, add_zero] at hm
  rw [rank_in_subset, hs, hm, rank_in_subset, rank_in_subset]
theorem fix_monotone_in_distance (f g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (S : M.Sub ι) :
    valued_lattice.D1_lt_d (S.sub_map_by_endomorphism f : M.Sub ι) (S.sub_map_by_endomorphism g) ≤ 2 * Fintype.card ι * rank_in_subset (f - g) := by
  have h₂ := submodule_rank_support.pairing_bound_by_card_norm g f S
  rw [← neg_sub, ← rank_in_subset, seminorm_negation_invariance, rank_in_subset] at h₂
  rw [valued_lattice.dist_eq_rel_add, rank_in_subset]
  linarith [submodule_rank_support.pairing_bound_by_card_norm f g S]
theorem cauchy_sequence_completeness (f : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, theta_log_map (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra,
      Tendsto (fun n => theta_log_map (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) :=
  submodule_rank_support.existence_of_phi_good_function_structure f h
theorem summable_family_convergence {J : Type*} (f : J → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (h : Summable fun j => rank_in_subset (f j)) :
    ∃ g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra, Tendsto (fun s : Finset J => rank_in_subset (∑ j ∈ s, f j - g)) atTop (𝓝 0) := by
  let _ : SeminormedAddCommGroup M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra := AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := rank_in_subset, map_zero' := seminorm_faithful.2 rfl, add_le' := measure_subadditivity_drop_distance_truncation, neg' := seminorm_negation_invariance }
  have : CompleteSpace M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra := Metric.complete_of_cauchySeq_tendsto fun u hu =>
    (cauchy_sequence_completeness u fun ε hε => (Metric.cauchySeq_iff.1 hu ε hε).imp fun _ hN m hm n hn =>
      (dist_eq_norm (u m) (u n)).symm.trans_lt (hN m hm n hn)).imp fun _ hg =>
      tendsto_iff_norm_sub_tendsto_zero.2 hg
  obtain ⟨g, hg⟩ := Summable.of_norm (f := f) h
  exact ⟨g, tendsto_iff_norm_sub_tendsto_zero.1 hg⟩
theorem exists_hom_extending_unit_action (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ) :
    ∃ φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4, preserves_length φ ∧ ∀ ι [Fintype ι] A, φ.app ι A = A.sub_map_by_endomorphism f.1 := by
  obtain ⟨φ, hφ⟩ := matroid_structure_entropy_decomposition_determinant_4.exists_hom_extending_unit_action f
  have hl : Function.LeftInverse f⁻¹.1.1 f.1.1 := fun w => congrArg (·.1 w) f.inv_mul
  exact ⟨φ, fun ι _ A => by rw [hφ]; exact submodule_rank_support.rank_annihilator_injective_eq hl.injective A, hφ⟩
theorem exists_multiplicative_additive_measure_from_cell {Ω : Type*} [MeasurableSpace Ω] (C : measure_cell_structure Ω (M.Sub Unit)) :
    ∃ e : Set Ω → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra, e Set.univ = 1 ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F) ∧
      (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → e (E ∪ F) = e E + e F) ∧
      (∀ E, MeasurableSet E → matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism (e E) ⊤ = C.cell E) ∧
      ∀ S, C.is_orthogonal_at_level S ↔ ∀ E, MeasurableSet E → matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism (e E) S ≤ S := by
  obtain ⟨e, he⟩ := submodule_rank_support.measurable_idempotent_existence C
  exact ⟨e, submodule_rank_support.measure_univ_eq_one he, fun _ _ hE hF => submodule_rank_support.measure_inter_mul he hE hF,
    fun _ _ hE hF hd => submodule_rank_support.measure_union_add he hE hF hd, fun E hE => (he E hE).2.1,
    submodule_rank_support.cond_cw_characterization he⟩
theorem le_from_cover {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') {𝒰 : Set (M.Sub Unit)}
    (h𝒰 : ∀ U ∈ 𝒰, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' U)
    {S : M.Sub ι} (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι S) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (rank_of_pow_sub_def ι x) (rank_of_pow_sub_def ι x') S :=
  submodule_rank_support.le_from_cover h h𝒰 hS
theorem coe_unit_id (x : M.F) : rank_of_pow_sub_def Unit x = x := submodule_rank_support.coe_unit_id x
end finite_strict_complete_distance

end entropy_decomposition_determinant
