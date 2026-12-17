module

public import Proofs.matrix_unit_expression
public import Proofs.submodule_emetric_space

@[expose] public section

open Filter Topology
open scoped ENNReal entropy_decomposition_determinant.submodule_emetric_space
noncomputable section
namespace entropy_decomposition_determinant
universe u
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

namespace FullRankSubmoduleExpression
variable {R : Type} [CommRing R] {A : Type} {M : strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def unit_graph_submodule (U V : A → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) (ι : Type) [Fintype ι] : Set (M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι × M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :=
  closure (Set.range fun e : FullRankSubmoduleExpression R A ι => (e.eval U, e.eval V))

def norm_of_finset (U : A → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) (ι : Type) [Fintype ι] : Set (M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) := {S | (S, S) ∈ unit_graph_submodule U U ι}

def pair_mapping_coupling (U V : A → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) : Prop :=
  ∀ (ι : Type) [Fintype ι] (e e' : FullRankSubmoduleExpression R A ι), M.rel (e.eval V) (e'.eval V) = M.rel (e.eval U) (e'.eval U)

variable {U V : A → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} {S S' T T' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} {B B' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ}

theorem eval_pair_in_joint_limit (e : FullRankSubmoduleExpression R A ι) : (e.eval U, e.eval V) ∈ unit_graph_submodule U V ι := subset_closure ⟨e, rfl⟩

theorem pow_pair_in_joint_limit (a : A) : ((U a).pow ι, (V a).pow ι) ∈ unit_graph_submodule U V ι := by
  obtain ⟨e, he⟩ := is_special_scaling.{u} (R := R) a ι
  simpa only [he] using e.eval_pair_in_joint_limit (U := U) (V := V)

theorem joint_limit_via_sequences : (S, S') ∈ unit_graph_submodule U V ι ↔ ∃ e : ℕ → FullRankSubmoduleExpression R A ι,
    Tendsto (fun n => (e n).eval U) atTop (𝓝 S) ∧ Tendsto (fun n => (e n).eval V) atTop (𝓝 S') := by
  rw [unit_graph_submodule, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨x, hx, h⟩
    choose e he using hx
    obtain rfl : x = fun n => ((e n).eval U, (e n).eval V) := funext fun n => (he n).symm
    exact ⟨e, h.fst_nhds, h.snd_nhds⟩
  · rintro ⟨e, h, h'⟩
    exact ⟨_, fun n => ⟨e n, rfl⟩, h.prodMk_nhds h'⟩

theorem joint_limit_sum (h : (S, S') ∈ unit_graph_submodule U V ι) (h' : (B, B') ∈ unit_graph_submodule U V κ) :
    (S.Sub_sum B, S'.Sub_sum B') ∈ unit_graph_submodule U V (ι ⊕ κ) := by
  obtain ⟨e, h₁, h₂⟩ := joint_limit_via_sequences.1 h
  obtain ⟨e', h₁', h₂'⟩ := joint_limit_via_sequences.1 h'
  exact joint_limit_via_sequences.2 ⟨fun n => (e n).Sub_sum (e' n), submodule_emetric_space.tendsto_binary_op_submodule_emetric_space h₁ h₁', submodule_emetric_space.tendsto_binary_op_submodule_emetric_space h₂ h₂'⟩

theorem joint_limit_matrix_map {t : Matrix κ ι R} (ht : surjective_pair_condition t) (h : (S, S') ∈ unit_graph_submodule U V ι) :
    (S.map t, S'.map t) ∈ unit_graph_submodule U V κ := by
  obtain ⟨e, h₁, h₂⟩ := joint_limit_via_sequences.1 h
  exact joint_limit_via_sequences.2 ⟨fun n => (e n).map t ht, submodule_emetric_space.tendsto_map_of_tendsto t h₁, submodule_emetric_space.tendsto_map_of_tendsto t h₂⟩

theorem joint_limit_inf_matrix (t : Matrix κ ι R) (h : (S, S') ∈ unit_graph_submodule U V ι) (h' : (B, B') ∈ unit_graph_submodule U V κ) :
    (S ⊓ B.reindex_T t, S' ⊓ B'.reindex_T t) ∈ unit_graph_submodule U V ι := by
  obtain ⟨e, h₁, h₂⟩ := joint_limit_via_sequences.1 h
  obtain ⟨e', h₁', h₂'⟩ := joint_limit_via_sequences.1 h'
  exact joint_limit_via_sequences.2 ⟨fun n => .mixed_transform t (e n) (e' n),
    submodule_emetric_space.tendsto_inf_of_pair h₁ (submodule_emetric_space.tendsto_matrix_column t h₁'), submodule_emetric_space.tendsto_inf_of_pair h₂ (submodule_emetric_space.tendsto_matrix_column t h₂')⟩

theorem joint_limit_sup_matrix (t : Matrix κ ι R) (h : (S, S') ∈ unit_graph_submodule U V ι) (h' : (B, B') ∈ unit_graph_submodule U V κ) :
    (S.map t ⊔ B, S'.map t ⊔ B') ∈ unit_graph_submodule U V κ := by
  classical
  simpa only [sub_map_fromCols, Sub.sub_map_one] using joint_limit_matrix_map (is_unit_from_cols_identity t) (joint_limit_sum h h')

theorem joint_limit_inverse_matrix [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (height_one_spectrum_of_maximal : t * s = 1)
    (h : (S, S') ∈ unit_graph_submodule U V ι) : (S.reindex_T s, S'.reindex_T s) ∈ unit_graph_submodule U V κ := by
  have hle : ∀ X : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι, X.map t ⊓ X.reindex_T s = X.reindex_T s := fun X => inf_eq_right.2 <| by
    rw [← Sub.sub_map_one (X.reindex_T s), ← height_one_spectrum_of_maximal, ← Sub.map_map_composition_hahn_series_coefficients_and_embeddings]
    exact sub_map_mono t (sub_comap_map_le_submodule_lattice_operations s X)
  simpa only [hle] using joint_limit_inf_matrix s (joint_limit_matrix_map (is_unit_iff_right_inverse.2 ⟨s, height_one_spectrum_of_maximal⟩) h) h

theorem joint_limit_sup (h : (S, S') ∈ unit_graph_submodule U V ι) (h' : (T, T') ∈ unit_graph_submodule U V ι) :
    (S ⊔ T, S' ⊔ T') ∈ unit_graph_submodule U V ι := by
  classical
  simpa only [Sub.sub_map_one] using joint_limit_sup_matrix 1 h h'

theorem joint_limit_inf (h : (S, S') ∈ unit_graph_submodule U V ι) (h' : (T, T') ∈ unit_graph_submodule U V ι) :
    (S ⊓ T, S' ⊓ T') ∈ unit_graph_submodule U V ι := by
  classical
  simpa only [Sub.sub_comap_one] using joint_limit_inf_matrix 1 h h'

theorem joint_limit_ordering (hUV : ∀ a, U a ≤ V a) (h : (S, S') ∈ unit_graph_submodule U V ι) : S ≤ S' :=
  closure_minimal (by rintro _ ⟨e, rfl⟩; exact e.expr_eval_monotone hUV) submodule_emetric_space.closed_le_relation h

theorem limit_set_via_sequences : S ∈ norm_of_finset U ι ↔ ∃ e : ℕ → FullRankSubmoduleExpression R A ι, Tendsto (fun n => (e n).eval U) atTop (𝓝 S) := by
  simp only [norm_of_finset, Set.mem_ofPred_eq, joint_limit_via_sequences, and_self]

theorem limit_set_is_closed : IsClosed (norm_of_finset U ι) := isClosed_closure.preimage (continuous_id.prodMk continuous_id)

theorem limit_set_composition {f : A → A} (h : (S, S') ∈ unit_graph_submodule V (U ∘ f) ι) : S' ∈ norm_of_finset U ι :=
  let ⟨e, _, h₂⟩ := joint_limit_via_sequences.1 h
  limit_set_via_sequences.2 ⟨fun n => (e n).expr_map f, by simpa only [expr_map_eval_commute] using h₂⟩

theorem dense_approximation_in_eval_image (h : S ∈ norm_of_finset U ι) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ e : FullRankSubmoduleExpression R A ι, edist S (e.eval U) < ε := by
  obtain ⟨e, he⟩ := limit_set_via_sequences.1 h
  obtain ⟨n, hn⟩ := (EMetric.tendsto_nhds.1 he ε hε).exists
  exact ⟨e n, by rwa [edist_comm]⟩

namespace pair_mapping_coupling

theorem rel_scaled_via_approx (hI : pair_mapping_coupling U V) (h : (S, S') ∈ unit_graph_submodule U V ι) (h' : (T, T') ∈ unit_graph_submodule U V ι) :
    M.rel S' T' = M.rel S T := by
  obtain ⟨e, h₁, h₂⟩ := joint_limit_via_sequences.1 h
  obtain ⟨e', h₁', h₂'⟩ := joint_limit_via_sequences.1 h'
  exact tendsto_nhds_unique (submodule_emetric_space.tendsto_rel_of_tendsto_submodule_emetric_space_2 h₂ h₂')
    ((submodule_emetric_space.tendsto_rel_of_tendsto_submodule_emetric_space_2 h₁ h₁').congr fun n => (hI ι _ _).symm)

theorem distance_preserved_under_pair_mapping (hI : pair_mapping_coupling U V) (h : (S, S') ∈ unit_graph_submodule U V ι) (h' : (T, T') ∈ unit_graph_submodule U V ι) :
    edist S' T' = edist S T := by
  rw [submodule_emetric_space.edist_eq_rel_add_rel, submodule_emetric_space.edist_eq_rel_add_rel, hI.rel_scaled_via_approx h h', hI.rel_scaled_via_approx h' h]

theorem instance_size_le_iff (hI : pair_mapping_coupling U V) (h : (S, S') ∈ unit_graph_submodule U V ι) (h' : (T, T') ∈ unit_graph_submodule U V ι) : S' ≤ T' ↔ S ≤ T :=
  ⟨fun hle => M.strict (hI.rel_scaled_via_approx h h' ▸ M.rel_eq_zero_of_le_modular_lattice_metric hle), fun hle => M.strict (hI.rel_scaled_via_approx h h' ▸ M.rel_eq_zero_of_le_modular_lattice_metric hle)⟩

theorem unique_2 (hI : pair_mapping_coupling U V) (h : (S, S') ∈ unit_graph_submodule U V ι) (h' : (S, T') ∈ unit_graph_submodule U V ι) : S' = T' :=
  le_antisymm ((hI.instance_size_le_iff h h').2 le_rfl) ((hI.instance_size_le_iff h' h).2 le_rfl)

theorem exists_related_element (hI : pair_mapping_coupling U V) (h : S ∈ norm_of_finset U ι) : ∃ S', (S, S') ∈ unit_graph_submodule U V ι := by
  obtain ⟨e, he⟩ := limit_set_via_sequences.1 h
  have hc : CauchySeq fun n => (e n).eval V := by
    simpa only [EMetric.cauchySeq_iff, hI.distance_preserved_under_pair_mapping (eval_pair_in_joint_limit _) (eval_pair_in_joint_limit _)] using he.cauchySeq
  obtain ⟨S', hS'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨S', joint_limit_via_sequences.2 ⟨e, he, hS'⟩⟩

theorem composition_of_pair_mappings (hI : pair_mapping_coupling U V) {f : A → A} {S'' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : (S, S') ∈ unit_graph_submodule U (U ∘ f) ι)
    (h' : (S', S'') ∈ unit_graph_submodule U V ι) : (S, S'') ∈ unit_graph_submodule U (V ∘ f) ι := by
  obtain ⟨e, h₁, h₂⟩ := joint_limit_via_sequences.1 h
  refine joint_limit_via_sequences.2 ⟨e, h₁, ?_⟩
  simp only [← expr_map_eval_commute] at h₂ ⊢
  simpa only [EMetric.tendsto_nhds, hI.distance_preserved_under_pair_mapping (eval_pair_in_joint_limit _) h'] using h₂
end pair_mapping_coupling
end FullRankSubmoduleExpression

end entropy_decomposition_determinant
