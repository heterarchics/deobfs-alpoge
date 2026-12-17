module

public import Proofs.matrix_read_monotonicity

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
open matroid_structure_entropy_decomposition_determinant_4.Sub relation_data_indexed_norm_entropy_fiber

variable {C R : Type} {r r' : tagged_rmk C R} {ρ : relation_data_indexed_norm_entropy_fiber r} {ρ' : relation_data_indexed_norm_entropy_fiber r'} {k₀ : Tag R}
  {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def equivalent_characters (k₀ : Tag R) (W : bounded_lattice_hom_structure ρ.M A B) (W' : bounded_lattice_hom_structure ρ'.M A' B') (ι : Type) [Fintype ι]
    (S : W.N.Sub ι) (S' : W'.N.Sub ι) : Prop :=
  ∃ X X', submodule_correspondence ρ ρ' (fun _ : Unit => k₀) ι X X' ∧ (pow ι B ≤ X ∧ X ≤ pow ι A ∧ W.read ι X = S) ∧
    (pow ι B' ≤ X' ∧ X' ≤ pow ι A' ∧ W'.read ι X' = S')

theorem low_of_unit_eq_K (ρ : relation_data_indexed_norm_entropy_fiber r) (k₀ : Tag R) : ρ.low (fun _ : Unit => k₀) = ρ.K k₀ := by
  simp [relation_data_indexed_norm_entropy_fiber.low]

private theorem read_top_implies_eq_pow {M : strict_complete_distance.{0} ℚ} {A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} (W : bounded_lattice_hom_structure M A B) (hBA : B ≤ A)
    {Z : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hB : pow ι B ≤ Z) (hA : Z ≤ pow ι A) (h : W.read ι Z = ⊤) : Z = pow ι A :=
  le_antisymm hA <| M.strict <| by
    rw [← W.read_rel_eq_M_rel ι _ _ (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono hBA) le_rfl hB hA, W.read_pow_is_top, h]
    exact W.N.rel_zero_of_le le_rfl

variable {W : bounded_lattice_hom_structure ρ.M A B} {W' : bounded_lattice_hom_structure ρ'.M A' B'}

namespace equivalent_characters

theorem card_eq_of_equiv_x (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
      (m : Matrix κ ι ℚ), r'.N b a m = r.N b a m) {S S' T T'} (h : equivalent_characters k₀ W W' ι S S')
    (h₀ : equivalent_characters k₀ W W' ι T T') : W'.N.rel S' T' = W.N.rel S T := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  rw [W.read_rel_eq_M_rel _ _ _ hB hA hC hD, W'.read_rel_eq_M_rel _ _ _ hB' hA' hC' hD',
    hX.rel_scaled_via_approx (c := 1) (fun b a m => by rw [hN, one_mul]) hY, ENNReal.coe_one, one_mul]

theorem sup_2 {S S' T T'} (h : equivalent_characters k₀ W W' ι S S') (h₀ : equivalent_characters k₀ W W' ι T T') :
    equivalent_characters k₀ W W' ι (S ⊔ T) (S' ⊔ T') := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  exact ⟨_, _, hX.sup hY, ⟨le_sup_of_le_left hB, sup_le hA hD, W.h_pow_squeeze _ _ _ hB hA hC hD⟩,
    le_sup_of_le_left hB', sup_le hA' hD', W'.h_pow_squeeze _ _ _ hB' hA' hC' hD'⟩

theorem inf_2 {S S' T T'} (h : equivalent_characters k₀ W W' ι S S') (h₀ : equivalent_characters k₀ W W' ι T T') :
    equivalent_characters k₀ W W' ι (S ⊓ T) (S' ⊓ T') := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  exact ⟨_, _, hX.inf hY, ⟨le_inf hB hC, inf_le_of_left_le hA, W.read_inf_distributes _ _ _ hB hA hC hD⟩,
    le_inf hB' hC', inf_le_of_left_le hA', W'.read_inf_distributes _ _ _ hB' hA' hC' hD'⟩
end equivalent_characters

structure canonical_submodule_pair (c₀ : Tag C) (k₀ : Tag R) (A B : ρ.Sub Unit) (A' B' : ρ'.Sub Unit) : Prop where
  hA : A = ρ.U c₀ ⊔ ρ.K k₀
  hB : B = ρ.K k₀
  hA' : A' = ρ'.U c₀ ⊔ ρ'.K k₀
  hB' : B' = ρ'.K k₀
  hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    r'.N b a m = r.N b a m

namespace canonical_submodule_pair
variable {c₀ : Tag C} (L : canonical_submodule_pair c₀ k₀ A B A' B')
include L

theorem le : B ≤ A := by rw [L.hA, L.hB]; exact le_sup_right
theorem le' : B' ≤ A' := by rw [L.hA', L.hB']; exact le_sup_right

theorem map (t : Matrix κ ι ℚ) {S S'} (h : equivalent_characters k₀ W W' ι S S') :
    equivalent_characters k₀ W W' κ (S.map t) (S'.map t) := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  have e := hX.map t
  rw [low_of_unit_eq_K, low_of_unit_eq_K, ← L.hB, ← L.hB'] at e
  exact ⟨_, _, e, ⟨le_sup_right, sup_le ((sub_map_mono t hA).trans (pow_map_le_pow_interval_module_maps t A))
    (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono L.le), W.pow_le_bound_2 t X hB hA⟩, le_sup_right,
    sup_le ((sub_map_mono t hA').trans (pow_map_le_pow_interval_module_maps t A')) (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono L.le'),
    W'.pow_le_bound_2 t X' hB' hA'⟩

theorem equiv_top_unit : equivalent_characters k₀ W W' Unit ⊤ ⊤ := by
  have e := submodule_correspondence.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => c₀)
    (Empty.elim : Empty → Tag R) (1 : Matrix Unit Unit ℚ) 0
    (1 : Matrix Unit Unit ℚ)
  simp only [kernel_empty_index_eq_top, inf_top_eq, identity_span_eq, Function.comp_def, identity_matrix_pow_eq, sub_pow_unit_eq_id,
    matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, low_of_unit_eq_K] at e
  rw [← L.hA, ← L.hA'] at e
  have h := W.read_pow_is_top Unit
  have h' := W'.read_pow_is_top Unit
  refine ⟨_, _, e, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp_all only [sub_pow_unit_eq_id, L.le, L.le', le_rfl]

theorem bot_2 (ι : Type) [Fintype ι] : equivalent_characters k₀ W W' ι ⊥ ⊥ := by
  simpa only [sub_map_zero_eq_bot] using L.map (0 : Matrix ι Unit ℚ) L.equiv_top_unit

theorem rel_finset_sup_submodule_coupling_relation {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, equivalent_characters k₀ W W' ι (S j) (S' j)) : equivalent_characters k₀ W W' ι (s.sup S) (s.sup S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.bot_2 ι
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert]; exact (h j).sup_2 ih

theorem pi_indexed_submodule (q : Matrix μ ι ℚ) {U : ι → W.N.Sub Unit} {U' : ι → W'.N.Sub Unit}
    (h : ∀ i, equivalent_characters k₀ W W' Unit (U i) (U' i)) : equivalent_characters k₀ W W' μ (pi_indexed_submodule q U) (pi_indexed_submodule q U') :=
  L.rel_finset_sup_submodule_coupling_relation _ fun i => L.map _ (h i)

theorem top (ι : Type) [Fintype ι] : equivalent_characters k₀ W W' ι ⊤ ⊤ := by
  classical
  simpa only [identity_span_eq, identity_matrix_pow_eq, pow_top_eq_top_submodule_rank_relation_3] using L.pi_indexed_submodule (1 : Matrix ι ι ℚ) fun _ => L.equiv_top_unit

theorem preimage_2 (t : Matrix κ ι ℚ) {T T'} (h : equivalent_characters k₀ W W' κ T T') :
    equivalent_characters k₀ W W' ι (T.preimage_2 t) (T'.preimage_2 t) := by
  obtain ⟨Z, Z', one_point_weighted_sum_probabilistic_independence_bounds, ⟨h_support_subset_6, center_support_prop, finite_reindex_prop⟩, top_property, h_top_condition_2, h_top_morphism⟩ := L.top ι
  obtain rfl := read_top_implies_eq_pow W L.le h_support_subset_6 center_support_prop finite_reindex_prop
  obtain rfl := read_top_implies_eq_pow W' L.le' top_property h_top_condition_2 h_top_morphism
  obtain ⟨Y, Y', hY, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  exact ⟨_, _, one_point_weighted_sum_probabilistic_independence_bounds.comap t hY, ⟨le_inf h_support_subset_6 (map_le_comap_iff.1 ((pow_map_le_pow_interval_module_maps t B).trans hB)),
    inf_le_left, W.bound_condition t Y hB hA⟩, le_inf top_property (map_le_comap_iff.1
    ((pow_map_le_pow_interval_module_maps t B').trans hB')), inf_le_left, W'.bound_condition t Y' hB' hA'⟩

theorem rel_finset_inf {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, equivalent_characters k₀ W W' ι (S j) (S' j)) : equivalent_characters k₀ W W' ι (s.inf S) (s.inf S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.top ι
  | insert j s _ ih => rw [Finset.inf_insert, Finset.inf_insert]; exact (h j).inf_2 ih

theorem diagonal_product (p : Matrix κ μ ℚ) {K : κ → W.N.Sub Unit} {K' : κ → W'.N.Sub Unit}
    (h : ∀ k, equivalent_characters k₀ W W' Unit (K k) (K' k)) : equivalent_characters k₀ W W' μ (diagonal_product p K) (diagonal_product p K') :=
  L.rel_finset_inf _ fun k => L.preimage_2 _ (h k)

theorem equiv_prod {S S' T T'} (hS : equivalent_characters k₀ W W' ι S S') (hT : equivalent_characters k₀ W W' κ T T') :
    equivalent_characters k₀ W W' (ι × κ) (S.equiv_prod T) (S'.equiv_prod T') := by
  rw [sub_mul_eq_inf_left_right, sub_mul_eq_inf_left_right]
  exact (L.rel_finset_inf _ fun _ => L.preimage_2 _ hS).inf_2 (L.rel_finset_inf _ fun _ => L.preimage_2 _ hT)

theorem card_eq_of_equiv_x {S S'} (h : equivalent_characters k₀ W W' ι S S') : finite_strict_complete_distance.is_pow_of_succ S = finite_strict_complete_distance.is_pow_of_succ S' := by
  rw [finite_strict_complete_distance.is_pow_of_succ, finite_strict_complete_distance.is_pow_of_succ, equivalent_characters.card_eq_of_equiv_x L.hN h (L.bot_2 ι)]

theorem basic_open_set {𝒰 : Set (W.N.Sub Unit)} {Q : W'.N.Sub Unit → Prop} (ht : Q ⊤) (hb : Q ⊥)
    (h𝒰 : ∀ U ∈ 𝒰, ∃ U', equivalent_characters k₀ W W' Unit U U' ∧ Q U') {S : W.N.Sub ι} (hS : submodule_matrix_relation 𝒰 ι S) :
    ∃ S', equivalent_characters k₀ W W' ι S S' ∧ ∃ (κ : Type) (_ : Fintype κ) (U' : κ → W'.N.Sub Unit),
      (∀ k, Q (U' k)) ∧ ((∃ q, S' = indexed_norm_entropy_fiber.pi_indexed_submodule q U') ∨ ∃ p, S' = indexed_norm_entropy_fiber.diagonal_product p U') := by
  obtain ⟨κ, _, U, hU, hS⟩ := exists_decomposition_from_basis hS
  have specialization_extension_property_valuation_independence_propert : ∀ k, ∃ U', equivalent_characters k₀ W W' Unit (U k) U' ∧ Q U' := fun k => by
    rcases hU k with h | h | h
    exacts [h𝒰 _ h, ⟨⊤, by rw [h]; exact L.equiv_top_unit, ht⟩, ⟨⊥, by rw [h]; exact L.bot_2 Unit, hb⟩]
  choose U' hU' hQ using specialization_extension_property_valuation_independence_propert
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩
  exacts [⟨_, L.pi_indexed_submodule q hU', κ, _, U', hQ, .inl ⟨q, rfl⟩⟩,
    ⟨_, L.diagonal_product p hU', κ, _, U', hQ, .inr ⟨p, rfl⟩⟩]
end canonical_submodule_pair

theorem kernel_bounded_by (ρ : relation_data_indexed_norm_entropy_fiber r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ρ.K k₀ ≤ ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b ∧ ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  have h := glb_characterization_of ρ k₀ γ c b
  refine ⟨h.2 ?_, h.1 ⟨0, le_rfl, by simp⟩⟩
  rintro _ ⟨y, -, rfl⟩
  exact le_sup_right

theorem canonical_submodule_pair.step_indicator_diff_orthogonal_pair_lattice_steps {γ : ℝ → C} {c : ℝ} (L : canonical_submodule_pair ⟨γ 0, c⟩ k₀ A B A' B') (b : ℝ) :
    equivalent_characters k₀ W W' Unit (W.read Unit (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b)) (W'.read Unit (ρ'.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b)) := by
  have h := kernel_bounded_by ρ k₀ γ c b
  have h' := kernel_bounded_by ρ' k₀ γ c b
  refine ⟨_, _, compatibility_of_under_morphism ρ ρ' k₀ γ c b, ⟨?_, ?_, rfl⟩, ?_, ?_, rfl⟩ <;>
    simp only [sub_pow_unit_eq_id, L.hA, L.hB, L.hA', L.hB', h.1, h.2, h'.1, h'.2]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
