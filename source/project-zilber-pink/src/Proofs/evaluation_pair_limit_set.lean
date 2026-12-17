module
public import Proofs.matrix_invertibility_evaluation
public import Proofs.subobject_emetric_space

@[expose] public section

open Filter Topology
open scoped ENNReal entropy_decomposition_determinant.submodule_emetric_space
noncomputable section
namespace entropy_decomposition_determinant
universe u
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

namespace FullRankSubmoduleExpression
variable {R : Type} [CommRing R] {A : Type} {M : strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def section_agrees_on_neighborhood (U V : A → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) (ι : Type) [Fintype ι] : Set (M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι × M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :=
  closure (Set.range fun e : FullRankSubmoduleExpression R A ι => (e.eval U, e.eval V))

def definable_x (U : A → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) (ι : Type) [Fintype ι] : Set (M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) := {S | (S, S) ∈ section_agrees_on_neighborhood U U ι}

def preserves_Q_and_set (U V : A → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) : Prop :=
  ∀ (ι : Type) [Fintype ι] (e e' : FullRankSubmoduleExpression R A ι), M.rel (e.eval V) (e'.eval V) = M.rel (e.eval U) (e'.eval U)

variable {U V : A → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} {S S' T T' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} {B B' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ}

theorem eval_pair_in_limit_set (e : FullRankSubmoduleExpression R A ι) : (e.eval U, e.eval V) ∈ section_agrees_on_neighborhood U V ι :=
  subset_closure ⟨e, rfl⟩

theorem pow_pair_in_limit_set (a : A) : ((U a).pow ι, (V a).pow ι) ∈ section_agrees_on_neighborhood U V ι := by
  obtain ⟨e, he⟩ := eval_pointwise_exists.{u} (R := R) a ι
  simpa only [he] using eval_pair_in_limit_set (U := U) (V := V) e

theorem limit_set_seq_characterization : (S, S') ∈ section_agrees_on_neighborhood U V ι ↔ ∃ e : ℕ → FullRankSubmoduleExpression R A ι,
    Tendsto (fun n => (e n).eval U) atTop (𝓝 S) ∧ Tendsto (fun n => (e n).eval V) atTop (𝓝 S') := by
  rw [section_agrees_on_neighborhood, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨x, hx, hlim⟩
    choose e he using hx
    have hx' : x = fun n => ((e n).eval U, (e n).eval V) := funext fun n => (he n).symm
    subst hx'
    exact ⟨e, (continuous_fst.tendsto _).comp hlim, (continuous_snd.tendsto _).comp hlim⟩
  · rintro ⟨e, h1, h2⟩
    exact ⟨fun n => ((e n).eval U, (e n).eval V), fun n => ⟨e n, rfl⟩, h1.prodMk_nhds h2⟩

theorem limit_set_sum (h : (S, S') ∈ section_agrees_on_neighborhood U V ι) (h' : (B, B') ∈ section_agrees_on_neighborhood U V κ) :
    (S.sum_submodule B, S'.sum_submodule B') ∈ section_agrees_on_neighborhood U V (ι ⊕ κ) := by
  obtain ⟨e, h1, h2⟩ := limit_set_seq_characterization.1 h
  obtain ⟨e', h_coeff_eq_15, h2'⟩ := limit_set_seq_characterization.1 h'
  exact limit_set_seq_characterization.2 ⟨fun n => .sum_submodule (e n) (e' n), submodule_emetric_space.tendsto_mul_pair h1 h_coeff_eq_15,
      submodule_emetric_space.tendsto_mul_pair h2 h2'⟩

theorem limit_set_map_matrix {t : Matrix κ ι R} (ht : surjective_pair_condition t) (h : (S, S') ∈ section_agrees_on_neighborhood U V ι) :
    (S.map t, S'.map t) ∈ section_agrees_on_neighborhood U V κ := by
  obtain ⟨e, h1, h2⟩ := limit_set_seq_characterization.1 h
  exact limit_set_seq_characterization.2 ⟨fun n => .map t ht (e n), submodule_emetric_space.map_matrix_continuous t h1,
      submodule_emetric_space.map_matrix_continuous t h2⟩

theorem limit_set_inf_transpose (t : Matrix κ ι R) (h : (S, S') ∈ section_agrees_on_neighborhood U V ι) (h' : (B, B') ∈ section_agrees_on_neighborhood U V κ) :
    (S ⊓ B.preimage_2 t, S' ⊓ B'.preimage_2 t) ∈ section_agrees_on_neighborhood U V ι := by
  obtain ⟨e, h1, h2⟩ := limit_set_seq_characterization.1 h
  obtain ⟨e', h_coeff_eq_15, h2'⟩ := limit_set_seq_characterization.1 h'
  exact limit_set_seq_characterization.2 ⟨fun n => .mixed_transform t (e n) (e' n),
      submodule_emetric_space.inf_tendsto h1 (submodule_emetric_space.tendsto_mul_matrix t h_coeff_eq_15),
    submodule_emetric_space.inf_tendsto h2 (submodule_emetric_space.tendsto_mul_matrix t h2')⟩

theorem limit_set_sup_map (t : Matrix κ ι R) (h : (S, S') ∈ section_agrees_on_neighborhood U V ι) (h' : (B, B') ∈ section_agrees_on_neighborhood U V κ) :
    (S.map t ⊔ B, S'.map t ⊔ B') ∈ section_agrees_on_neighborhood U V κ := by
  classical
  simpa only [Sub.sub_map_fromCols_eq_sup, Sub.map_one_eq_self] using
    limit_set_map_matrix (is_unit_from_cols_identity t) (limit_set_sum h h')

theorem limit_set_inverse_map [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (height_one_spectrum_of_maximal : t * s = 1)
    (h : (S, S') ∈ section_agrees_on_neighborhood U V ι) : (S.preimage_2 s, S'.preimage_2 s) ∈ section_agrees_on_neighborhood U V κ := by
  have ht : surjective_pair_condition t := matrix_right_invertible_iff.2 ⟨s, height_one_spectrum_of_maximal⟩
  have hle : ∀ X : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι, X.map t ⊓ X.preimage_2 s = X.preimage_2 s := fun X =>
    inf_eq_right.2 fun y hy => ⟨_, hy, by rw [witt_matrix_action_mul, height_one_spectrum_of_maximal, gl_rep_one]⟩
  simpa only [hle] using limit_set_inf_transpose s (limit_set_map_matrix ht h) h

theorem limit_set_sup (h : (S, S') ∈ section_agrees_on_neighborhood U V ι) (h' : (T, T') ∈ section_agrees_on_neighborhood U V ι) :
    (S ⊔ T, S' ⊔ T') ∈ section_agrees_on_neighborhood U V ι := by
  classical
  simpa only [Sub.map_one_eq_self] using limit_set_sup_map (1 : Matrix ι ι R) h h'

theorem limit_set_inf (h : (S, S') ∈ section_agrees_on_neighborhood U V ι) (h' : (T, T') ∈ section_agrees_on_neighborhood U V ι) :
    (S ⊓ T, S' ⊓ T') ∈ section_agrees_on_neighborhood U V ι := by
  classical
  simpa only [Sub.sub_comap_one_eq_self_matrix_split_and_selection] using limit_set_inf_transpose (1 : Matrix ι ι R) h h'

theorem limit_set_ordering (hUV : ∀ a, U a ≤ V a) (h : (S, S') ∈ section_agrees_on_neighborhood U V ι) : S ≤ S' :=
  closure_minimal (Set.range_subset_iff.2 fun e => eval_monotone_of_pointwise_le hUV e) submodule_emetric_space.le_relation_closed h

theorem single_limit_set_seq_characterization : S ∈ definable_x U ι ↔ ∃ e : ℕ → FullRankSubmoduleExpression R A ι, Tendsto (fun n => (e n).eval U) atTop (𝓝 S) := by
  show (S, S) ∈ section_agrees_on_neighborhood U U ι ↔ _
  exact limit_set_seq_characterization.trans (exists_congr fun _ => and_self_iff)

theorem single_limit_set_is_closed : IsClosed (definable_x U ι) :=
  isClosed_closure.preimage (continuous_id.prodMk continuous_id)

theorem compose_limit_membership {f : A → A} (h : (S, S') ∈ section_agrees_on_neighborhood V (U ∘ f) ι) : S' ∈ definable_x U ι := by
  obtain ⟨e, -, h2⟩ := limit_set_seq_characterization.1 h
  exact single_limit_set_seq_characterization.2 ⟨fun n => (e n).expr_map f, by simpa only [eval_composition] using h2⟩

theorem single_limit_set_approximation (h : S ∈ definable_x U ι) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ e : FullRankSubmoduleExpression R A ι, edist S (e.eval U) < ε := by
  obtain ⟨e, he⟩ := single_limit_set_seq_characterization.1 h
  obtain ⟨n, hn⟩ := (EMetric.tendsto_nhds.1 he ε hε).exists
  exact ⟨e n, by rw [edist_comm]; exact hn⟩

namespace preserves_Q_and_set

theorem rel_scaled_via_approx (hI : preserves_Q_and_set U V) (h : (S, S') ∈ section_agrees_on_neighborhood U V ι) (h' : (T, T') ∈ section_agrees_on_neighborhood U V ι) :
    M.rel S' T' = M.rel S T := by
  obtain ⟨e, h1, h2⟩ := limit_set_seq_characterization.1 h
  obtain ⟨e', h_coeff_eq_15, h2'⟩ := limit_set_seq_characterization.1 h'
  refine tendsto_nhds_unique (submodule_emetric_space.ultraproduct_rel_tendsto h2 h2') ?_
  simpa only [hI ι] using submodule_emetric_space.ultraproduct_rel_tendsto h1 h_coeff_eq_15

theorem distance_preserved_under_pair_mapping (hI : preserves_Q_and_set U V) (h : (S, S') ∈ section_agrees_on_neighborhood U V ι) (h' : (T, T') ∈ section_agrees_on_neighborhood U V ι) :
    edist S' T' = edist S T := by
  rw [submodule_emetric_space.edist_def_unfold, submodule_emetric_space.edist_def_unfold, hI.rel_scaled_via_approx h h', hI.rel_scaled_via_approx h' h]

theorem iff_not_succ (hI : preserves_Q_and_set U V) (h : (S, S') ∈ section_agrees_on_neighborhood U V ι) (h' : (T, T') ∈ section_agrees_on_neighborhood U V ι) : S' ≤ T' ↔ S ≤ T := by
  have key : ∀ X Y : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι, X ≤ Y ↔ M.rel X Y = 0 := fun _ _ => ⟨M.rel_zero_of_le, M.strict⟩
  rw [key, key, hI.rel_scaled_via_approx h h']

theorem lift_ae_eq_implies_eq (hI : preserves_Q_and_set U V) (h : (S, S') ∈ section_agrees_on_neighborhood U V ι) (h' : (S, T') ∈ section_agrees_on_neighborhood U V ι) : S' = T' :=
  edist_eq_zero.1 (by rw [hI.distance_preserved_under_pair_mapping h h', edist_self])

theorem exists_related_element (hI : preserves_Q_and_set U V) (h : S ∈ definable_x U ι) : ∃ S', (S, S') ∈ section_agrees_on_neighborhood U V ι := by
  obtain ⟨e, he⟩ := single_limit_set_seq_characterization.1 h
  have hc : CauchySeq fun n => (e n).eval V := by
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 he.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [hI.distance_preserved_under_pair_mapping (eval_pair_in_limit_set (e m)) (eval_pair_in_limit_set (e n))]
    exact hN m hm n hn
  obtain ⟨S', hS'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨S', limit_set_seq_characterization.2 ⟨e, he, hS'⟩⟩

theorem coupling_composition (hI : preserves_Q_and_set U V) {f : A → A} {S'' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : (S, S') ∈ section_agrees_on_neighborhood U (U ∘ f) ι)
    (h' : (S', S'') ∈ section_agrees_on_neighborhood U V ι) : (S, S'') ∈ section_agrees_on_neighborhood U (V ∘ f) ι := by
  obtain ⟨e, h1, h2⟩ := limit_set_seq_characterization.1 h
  refine limit_set_seq_characterization.2 ⟨e, h1, ?_⟩
  rw [tendsto_iff_edist_tendsto_0] at h2 ⊢
  have key : ∀ n, edist ((e n).eval (V ∘ f)) S'' = edist ((e n).eval (U ∘ f)) S' := fun n => by
    simpa only [eval_composition] using hI.distance_preserved_under_pair_mapping (eval_pair_in_limit_set ((e n).expr_map f)) h'
  simpa only [key] using h2
end preserves_Q_and_set
end FullRankSubmoduleExpression

end entropy_decomposition_determinant
