module

public import Proofs.galois_correspondence

@[expose] public section

open scoped BigOperators TensorProduct ENNReal
noncomputable section
namespace entropy_decomposition_determinant.galois_correspondence_rank
open matroid_structure_entropy_decomposition_determinant_2 finite_strict_complete_distance
universe u

variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}

theorem exists_finite_dim_extension_for_matrix [Algebra.IsAlgebraic K K'] [Finite ι] [Finite κ] (t : Matrix κ ι K')
    (F₀ : IntermediateField K K') [FiniteDimensional K F₀] :
    ∃ (F : IntermediateField K K') (_ : FiniteDimensional K F) (s : Matrix κ ι F), F₀ ≤ F ∧ s.map F.val = t := by
  let T : Set K' := Set.range fun p : κ × ι => t p.1 p.2
  have : FiniteDimensional K (IntermediateField.adjoin K T) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have mem : ∀ k i, t k i ∈ F₀ ⊔ IntermediateField.adjoin K T := fun k i =>
    (le_sup_right : _ ≤ F₀ ⊔ _) (IntermediateField.subset_adjoin K T ⟨(k, i), rfl⟩)
  exact ⟨F₀ ⊔ .adjoin K T, inferInstance, Matrix.of fun k i => ⟨t k i, mem k i⟩, le_sup_left, rfl⟩

def has_basis_decomposition (M : matroid_structure_entropy_decomposition_determinant_2.{u} K) (S : Submodule K' (ι → K' ⊗[K] M.W)) : Prop :=
  ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Module.Basis n K F)
    (X : M.Sub (ι × n)), galois_correspondence_structure b S X

theorem galois_correspondence_structure.basis_decomposition_implies_property {M : matroid_structure_entropy_decomposition_determinant_2.{u} K} {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : galois_correspondence_structure b S X) :
    has_basis_decomposition M S := ⟨F, n, _, inferInstance, b, X, h⟩

variable {M : finite_strict_complete_distance.{u} K} [Fintype ι] [Fintype κ]

theorem flat_index_cardinality {F n : Type} [Field F] [Algebra K F] [Fintype n] (b : Module.Basis n K F) :
    (0 : ℝ) < Fintype.card n := by
  have := b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem uniform_rank_formula (S : Submodule K' (ι → K' ⊗[K] M.W)) : ∃ r : ℝ,
    ∀ (F : IntermediateField K K') (n : Type) [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
      (X : M.Sub (ι × n)), galois_correspondence_structure b S X → log_cubed_bound X = Fintype.card n * r := by
  by_cases hS : has_basis_decomposition M.tomatroid_structure_entropy_decomposition_determinant_2 S
  swap
  · exact ⟨0, fun _ _ _ _ _ _ h => (hS h.basis_decomposition_implies_property).elim⟩
  obtain ⟨F₀, n₀, _, _, b₀, X₀, h₀⟩ := hS
  refine ⟨log_cubed_bound (M := M) X₀ / Fintype.card n₀, fun F n _ _ b X h => ?_⟩
  have : FiniteDimensional K F₀ := .of_basis b₀
  have : FiniteDimensional K F := .of_basis b
  let c := Module.finBasis K (F₀ ⊔ F : IntermediateField K K')
  obtain ⟨Y₀, k₀, e₀⟩ := h₀.up (IntermediateField.inclusion le_sup_left) (fun _ => rfl) c
  obtain ⟨Y, k, e⟩ := h.up (IntermediateField.inclusion le_sup_right) (fun _ => rfl) c
  cases k₀.supported_on_finset_xi_unique k
  have := flat_index_cardinality b₀
  rw [← mul_div_assoc, eq_div_iff this.ne']
  refine mul_left_cancel₀ (flat_index_cardinality c).ne' ?_
  linear_combination Fintype.card n * e₀ - Fintype.card n₀ * e

def edge_length (S : Submodule K' (ι → K' ⊗[K] M.W)) : ℝ := (uniform_rank_formula S).choose

theorem galois_correspondence_structure.sub_equiv_card {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : galois_correspondence_structure b S X) :
    log_cubed_bound X = Fintype.card n * edge_length S := (uniform_rank_formula S).choose_spec F n b X h

variable [Algebra.IsAlgebraic K K']

theorem loc_finite_support {S : Submodule K' (ι → K' ⊗[K] M.W)} {T : Submodule K' (κ → K' ⊗[K] M.W)}
    (hS : has_basis_decomposition M.tomatroid_structure_entropy_decomposition_determinant_2 S) (hT : has_basis_decomposition M.tomatroid_structure_entropy_decomposition_determinant_2 T) (t : Matrix κ ι K') :
    ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Module.Basis n K F)
      (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) (s : Matrix κ ι F),
      galois_correspondence_structure b S X ∧ galois_correspondence_structure b T Y ∧ s.map (algebraMap F K') = t := by
  obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
  obtain ⟨F₂, n₂, _, _, b₂, X₂, h₂⟩ := hT
  have : FiniteDimensional K F₁ := .of_basis b₁
  have : FiniteDimensional K F₂ := .of_basis b₂
  obtain ⟨F, _, s, le, e⟩ := exists_finite_dim_extension_for_matrix t (F₁ ⊔ F₂)
  let c := Module.finBasis K F
  obtain ⟨X, hX, -⟩ := h₁.up (IntermediateField.inclusion (le_sup_left.trans le)) (fun _ => rfl) c
  obtain ⟨Y, hY, -⟩ := h₂.up (IntermediateField.inclusion (le_sup_right.trans le)) (fun _ => rfl) c
  exact ⟨F, _, _, inferInstance, c, X, Y, s, hX, hY, e⟩

omit [Algebra.IsAlgebraic K K'] in
theorem base_change_preserves_condition_galois_correspondence_rank {M : matroid_structure_entropy_decomposition_determinant_2.{u} K} (A : M.Sub ι) : has_basis_decomposition M (span_2 K' A.1) :=
  (galois_correspondence_structure.span_2 (Module.finBasis K (⊥ : IntermediateField K K')) A).basis_decomposition_implies_property

theorem submodule_family_bot_closed (M : finite_strict_complete_distance.{u} K) : submodule_family_closed K' (K' ⊗[K] M.W) fun _ => {S | has_basis_decomposition M.tomatroid_structure_entropy_decomposition_determinant_2 S} where
  bot_mem _ _ := (galois_correspondence_structure.app_bot (Module.finBasis K (⊥ : IntermediateField K K'))).basis_decomposition_implies_property
  inf_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := loc_finite_support hA hB 0
    exact (hX.combine_x hY).basis_decomposition_implies_property
  sup_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := loc_finite_support hA hB 0
    exact (hX.sup_2 hY).basis_decomposition_implies_property
  map_mem t _ hA := by
    obtain ⟨F, n, _, _, b, X, -, s, hX, -, rfl⟩ := loc_finite_support hA (base_change_preserves_condition_galois_correspondence_rank ⊥) t
    exact (hX.map s).basis_decomposition_implies_property
  mem_comap_of_mem_valuation_subring t _ hB := by
    obtain ⟨F, n, _, _, b, -, Y, s, -, hY, rfl⟩ := loc_finite_support (base_change_preserves_condition_galois_correspondence_rank ⊥) hB t
    exact (hY.reindex_T s).basis_decomposition_implies_property

variable (K') in
def base_changed_matroid (M : finite_strict_complete_distance.{u} K) : matroid_structure_entropy_decomposition_determinant_2.{u} K' := matroid_structure_entropy_decomposition_determinant_2.of_fintype_sum (K' ⊗[K] M.W) (fun _ => {S | has_basis_decomposition M.tomatroid_structure_entropy_decomposition_determinant_2 S}) (submodule_family_bot_closed M)

theorem rank_monotone_base_changed {S T : (base_changed_matroid K' M).Sub ι} (h : S ≤ T) : edge_length (M := M) S.1 ≤ edge_length (M := M) T.1 := by
  obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := loc_finite_support S.2 T.2 0
  have := rank_mono_x ((hX.correlated_preserves_order hY).1 h)
  rw [hX.sub_equiv_card, hY.sub_equiv_card] at this
  exact le_of_mul_le_mul_left this (flat_index_cardinality b)

theorem rank_subtraction_formula_base_changed (t : Matrix κ ι K') (S : (base_changed_matroid K' M).Sub ι) (T : (base_changed_matroid K' M).Sub κ) :
    edge_length (M := M) (S.map t ⊔ T).1 - edge_length (M := M) T.1 = edge_length (M := M) S.1 - edge_length (M := M) (S ⊓ T.reindex_T t).1 := by
  obtain ⟨F, n, _, _, b, X, Y, s, hX, hY, rfl⟩ := loc_finite_support S.2 T.2 t
  have e := congrArg ENNReal.toReal (M.rel_map (blockExpand b s) X Y)
  rw [rel_toReal_eq_rank_sub le_sup_right, ← M.rel_inf_eq_rel, rel_toReal_eq_rank_sub inf_le_left, ((hX.map s).sup_2 hY).sub_equiv_card,
    (hX.combine_x (hY.reindex_T s)).sub_equiv_card, hX.sub_equiv_card, hY.sub_equiv_card, ← mul_sub, ← mul_sub] at e
  exact mul_left_cancel₀ (flat_index_cardinality b).ne' e

theorem base_changed_matroid_rank_axiom (M : finite_strict_complete_distance.{u} K) : distance_axioms_entropy_decomposition_determinant (base_changed_matroid K' M)
    fun S T => ENNReal.ofReal (edge_length (M := M) S.1 - edge_length (M := M) (S ⊓ T).1) where
  rel_eq_zero_of_le_modular_lattice_metric h := by rw [inf_eq_left.2 h, sub_self, ENNReal.ofReal_zero]
  rel_inf_eq_rel A B := by rw [← inf_assoc, inf_idem]
  rel_add h h' := by
    rw [inf_eq_right.2 h, inf_eq_right.2 h', inf_eq_right.2 (h.trans h'),
      ← ENNReal.ofReal_add (sub_nonneg.2 (rank_monotone_base_changed h')) (sub_nonneg.2 (rank_monotone_base_changed h)), sub_add_sub_cancel]
  rel_map t A B := by rw [inf_eq_right.2 le_sup_right, rank_subtraction_formula_base_changed]

variable (K') in
def base_changed_matroid_def (M : finite_strict_complete_distance.{u} K) : distance_structure_entropy_decomposition_determinant.{u} K' :=
  distance_structure_entropy_decomposition_determinant.of_fintype_sum (base_changed_matroid K' M) (fun S T => ENNReal.ofReal (edge_length (M := M) S.1 - edge_length (M := M) (S ⊓ T).1)) (base_changed_matroid_rank_axiom M)

variable (K') in
def base_change_lattice_hom (M : finite_strict_complete_distance.{u} K) (ι : Type) [Fintype ι] : BoundedLatticeHom (M.Sub ι) ((base_changed_matroid_def K' M).tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) where
  toFun A := ⟨span_2 K' A.1, base_change_preserves_condition_galois_correspondence_rank A⟩
  map_sup' A B := Subtype.ext (sup_galois_correspondence_rank A B)
  map_inf' A B := Subtype.ext (inf_galois_correspondence_rank A B)
  map_top' := Subtype.ext (top_galois_correspondence_rank (M := M.tomatroid_structure_entropy_decomposition_determinant_2))
  map_bot' := Subtype.ext (bot_galois_correspondence_rank (M := M.tomatroid_structure_entropy_decomposition_determinant_2))

theorem base_change_commutes_with_map (t : Matrix κ ι K) (A : M.Sub ι) :
    base_change_lattice_hom K' M κ (A.map t) = (base_change_lattice_hom K' M ι A).map (t.map (algebraMap K K')) := Subtype.ext (map_galois_correspondence_rank t A)

theorem base_change_commutes_with_preimage (t : Matrix κ ι K) (B : M.Sub κ) :
    base_change_lattice_hom K' M ι (B.reindex_T t) = (base_change_lattice_hom K' M κ B).reindex_T (t.map (algebraMap K K')) := Subtype.ext (comap_galois_correspondence_rank t B)

theorem rank_relation_from_basis {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] {b : Module.Basis n K F}
    {S : (base_changed_matroid_def K' M).tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} {X : M.Sub (ι × n)} (h : galois_correspondence_structure b S.1 X) :
    Fintype.card n * ((base_changed_matroid_def K' M).rel S ⊥).toReal = log_cubed_bound X := by
  have h₀ : edge_length (M := M) (⊥ : (base_changed_matroid K' M).Sub ι).1 = 0 :=
    (mul_eq_zero.1 ((galois_correspondence_structure.app_bot b).sub_equiv_card.symm.trans val_bot_eq_zero_matroid_filtration_valuation)).resolve_left (flat_index_cardinality b).ne'
  have h₁ : edge_length (M := M) (⊥ : (base_changed_matroid K' M).Sub ι).1 ≤ edge_length (M := M) S.1 := rank_monotone_base_changed (bot_le (a := S))
  rw [h.sub_equiv_card]
  change _ * (ENNReal.ofReal (edge_length (M := M) S.1 - edge_length (M := M) (S ⊓ ⊥).1)).toReal = _
  rw [inf_bot_eq]
  exact congrArg _ ((ENNReal.toReal_ofReal (sub_nonneg.2 h₁)).trans (by rw [h₀, sub_zero]))

theorem rank_relation_with_matrix {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * ((base_changed_matroid_def K' M).rel ((base_change_lattice_hom K' M ι A).map (t.map F.val)) ⊥).toReal =
      log_cubed_bound (M := M) ((Sub.Sub_prod fun _ : n => A).map (blockExpand b t)) := rank_relation_from_basis ((galois_correspondence_structure.span_2 b A).map t)

theorem rank_relation_equals_rank (A : M.Sub ι) : ((base_changed_matroid_def K' M).rel (base_change_lattice_hom K' M ι A) ⊥).toReal = log_cubed_bound A := by
  let b := Module.finBasis K (⊥ : IntermediateField K K')
  refine mul_left_cancel₀ (flat_index_cardinality b).ne' ?_
  rw [rank_relation_from_basis (S := base_change_lattice_hom K' M ι A) (galois_correspondence_structure.span_2 b A), entropy_pi_eq_sum]
  simp

theorem every_base_changed_submodule_is_image (S : (base_changed_matroid_def K' M).tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'), S = (base_change_lattice_hom K' M κ A).map t := by
  classical
  obtain ⟨F, n, _, _, b, X, h⟩ := S.2
  exact ⟨ι × n, inferInstance, X, _, Subtype.ext h.eq_map_of_span⟩

theorem rank_relation_finite (S T : (base_changed_matroid_def K' M).tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : (base_changed_matroid_def K' M).rel S T ≠ ∞ := ENNReal.ofReal_ne_top

end entropy_decomposition_determinant.galois_correspondence_rank
