import Proofs.lattice_galois_extension
import Proofs.curry_submodule_equiv

section

open scoped ENNReal
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant matroid_structure_entropy_decomposition_determinant_2

section section_name_19
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {ι κ μ : Type}

omit [Fintype n] in
theorem kron_map_equals_block_diagonal (t : Matrix κ ι R) : scalar_block_matrix_algebraic_number_theory_minkowski_3 n t = block_diagonal_matrix_entropy_decomposition_determinant n t := by
  ext k i
  by_cases h : k.2 = i.2
  · simp [scalar_block_matrix_algebraic_number_theory_minkowski_3, block_diagonal_matrix_entropy_decomposition_determinant, h]
  · simp [scalar_block_matrix_algebraic_number_theory_minkowski_3, block_diagonal_matrix_entropy_decomposition_determinant, h, Ne.symm h]

omit [Fintype n] in
theorem kron_map_kronecker_product (t : Matrix κ ι R) :
    block_diagonal_matrix_entropy_decomposition_determinant n t = Matrix.kroneckerMap (· * ·) t (1 : Matrix n n R) := by
  ext ⟨k, a⟩ ⟨i, b⟩
  by_cases h : a = b
  · subst h; simp [block_diagonal_matrix_entropy_decomposition_determinant, Matrix.kroneckerMap_apply]
  · simp [block_diagonal_matrix_entropy_decomposition_determinant, Matrix.kroneckerMap_apply, h, Ne.symm h]

theorem determinant_minor_mul [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    block_diagonal_matrix_entropy_decomposition_determinant n (s * t) = block_diagonal_matrix_entropy_decomposition_determinant n s * block_diagonal_matrix_entropy_decomposition_determinant n t := by
  rw [kron_map_kronecker_product, kron_map_kronecker_product, kron_map_kronecker_product, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]

omit [Fintype n] in
theorem map_one_matrix_algebraic_number_theory_minkowski [DecidableEq ι] : block_diagonal_matrix_entropy_decomposition_determinant n (1 : Matrix ι ι R) = 1 := by
  rw [kron_map_kronecker_product, Matrix.one_kronecker_one]

theorem determinant_minor_right_inverse [Fintype κ] [DecidableEq ι] {s : Matrix ι κ R} {t : Matrix κ ι R}
    (h : s * t = 1) :
    block_diagonal_matrix_entropy_decomposition_determinant n s * block_diagonal_matrix_entropy_decomposition_determinant n t = 1 := by
  rw [← determinant_minor_mul, h, map_one_matrix_algebraic_number_theory_minkowski]
end section_name_19

section Flat
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2 R} {n : Type} [Fintype n] {ι κ : Type} [Fintype ι]
  [Fintype κ]

def submodule_unit_lift (n : Type) [Fintype n] (U : M.Sub Unit) : (M.column_weight n).Sub Unit :=
  flat.symm (U.pow (Unit × n))

theorem submodule_unit_lift_pow_compat (U : M.Sub Unit) : flat ((submodule_unit_lift n U).pow ι) = U.pow (ι × n) := by
  refine Sub.ext fun x => sub_mem_sum_inr.trans <|
      (Sub.mem_sub_pow (M := M.column_weight n) (x := fun i k => x (i, k))).trans ?_
  refine (forall_congr' fun i => (flat_symm_mem_iff_uncurried (B := U.pow (Unit × n))).trans Sub.mem_sub_pow).trans ?_
  exact Iff.trans ⟨fun h (p : ι × n) => h p.1 ((), p.2), fun h i (p : Unit × n) => h (i, p.2)⟩
      Sub.mem_sub_pow.symm

theorem flat_preserves_join (A : (M.column_weight n).Sub ι) (B : (M.column_weight n).Sub κ) :
    flat (A.Sub_sum B) = ((flat A).Sub_sum (flat B)).reindex_T
        (if_then_pick R (Equiv.sumProdDistrib ι κ n).symm) := by
  refine Sub.ext fun x => sub_mem_sum_inr.trans <|
      (Sub.mem_sub_sup (M := M.column_weight n) (x := fun i k => x (i, k))).trans ?_
  exact Iff.symm (Sub.sub_comap_of_linearMap_mem.trans Sub.mem_sub_sup)

omit [Fintype ι] in
theorem reindex_matrix_mul_symm [DecidableEq ι] (e : κ ≃ ι) : if_then_pick R e.symm * if_then_pick R e = 1 := by
  rw [reindex_mul_reindex, e.self_comp_symm, reindex_id_eq_one]
end Flat

end bounded_height_framework.algebraic_number_theory_minkowski

end

section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant matroid_structure_entropy_decomposition_determinant_2

section ultrafilter_data
variable {n : Type} [Fintype n] [Nonempty n]

theorem ennreal_card_ne_zero : (Fintype.card n : ℝ≥0∞) ≠ 0 := by
  simp [Fintype.card_ne_zero]

omit [Nonempty n] in
theorem ennreal_card_ne_infinity : (Fintype.card n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _

omit [Nonempty n] in
theorem ennreal_div_card_eq_zero_iff {a : ℝ≥0∞} : a / Fintype.card n = 0 ↔ a = 0 := by
  simp [ENNReal.div_eq_zero_iff]

theorem ennreal_div_card_ne_infinity_iff {a : ℝ≥0∞} : a / Fintype.card n ≠ ∞ ↔ a ≠ ∞ := by
  simp [ENNReal.div_eq_top, ennreal_card_ne_zero (n := n)]

theorem ennreal_mul_div_card_cancel (a : ℝ≥0∞) : (Fintype.card n : ℝ≥0∞) * (a / Fintype.card n) = a :=
  ENNReal.mul_div_cancel ennreal_card_ne_zero ennreal_card_ne_infinity

theorem tendsto_div_card_iff_tendsto_zero {α : Type} {l : Filter α} {f : α → ℝ≥0∞} :
    Tendsto (fun x => f x / Fintype.card n) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  constructor
  · intro h
    simpa [ennreal_mul_div_card_cancel] using ENNReal.Tendsto.const_mul h
        (Or.inr (ennreal_card_ne_infinity (n := n)))
  · intro h
    simpa using ENNReal.Tendsto.div_const h (Or.inr (ennreal_card_ne_zero (n := n)))
end ultrafilter_data

section strict_complete_distance
variable (N : strict_complete_distance.{0} ℤ) (n : Type) [Fintype n] [Nonempty n]

def normalized_flat_relation {ι : Type} [Fintype ι] (A B : (N.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι) : ℝ≥0∞ :=
  N.rel (flat A) (flat B) / Fintype.card n

omit [Nonempty n] in
theorem flat_is_order_iso : distance_axioms_entropy_decomposition_determinant (N.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n) (normalized_flat_relation N n) where
  rel_eq_zero_of_le_modular_lattice_metric h := by rw [normalized_flat_relation, N.rel_eq_zero_of_le_modular_lattice_metric (flat.monotone h), ENNReal.zero_div]
  rel_inf_eq_rel A B := by rw [normalized_flat_relation, normalized_flat_relation, OrderIso.map_inf, N.rel_inf_eq_rel]
  rel_add h h' := by
    rw [normalized_flat_relation, normalized_flat_relation, normalized_flat_relation, N.rel_add (flat.monotone h) (flat.monotone h'),
        ENNReal.add_div]
  rel_map t A B := by rw [normalized_flat_relation, normalized_flat_relation, OrderIso.map_sup, flat_map_compat, flat_comap_compat, N.rel_map]

def strict_complete_distance.column_weight : strict_complete_distance.{0} ℤ where
  todistance_structure_entropy_decomposition_determinant := distance_structure_entropy_decomposition_determinant.of_fintype_sum (N.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n) (normalized_flat_relation N n) (flat_is_order_iso N n)
  strict h := flat.le_iff_le.1 (N.strict (ennreal_div_card_eq_zero_iff.1 h))
  complete :=
    { up := fun A mono fin => by
        have iterate_set_finite : (⨆ k, N.rel (flat (A k)) (flat (A 0))) ≠ ∞ :=
          (ennreal_div_card_ne_infinity_iff (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.up (fun k => flat (A k)) (flat.monotone.comp mono) iterate_set_finite
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (flat.symm B)) (flat (A k)) / (Fintype.card n : ℝ≥0∞))
              atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact tendsto_div_card_iff_tendsto_zero.2 hB
      down := fun A anti fin => by
        have iterate_set_finite : (⨆ k, N.rel (flat (A 0)) (flat (A k))) ≠ ∞ :=
          (ennreal_div_card_ne_infinity_iff (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.down (fun k => flat (A k))
            (flat.monotone.comp_antitone anti) iterate_set_finite
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (A k)) (flat (flat.symm B)) / (Fintype.card n : ℝ≥0∞))
              atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact tendsto_div_card_iff_tendsto_zero.2 hB }

end strict_complete_distance

section Equiv
variable (N : norm_structure_entropy_decomposition_determinant.{0} ℤ) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem norm_structure_entropy_decomposition_determinant.flat_equiv_preserves_C (e : κ ≃ ι) {X : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ} (hX : X ∈ N.L κ) :
    X.reindex_T (if_then_pick ℤ e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (reindex_matrix_mul_symm e)).2 X hX

theorem norm_structure_entropy_decomposition_determinant.shift_commutes_with_equiv (s : ℝ) (e : κ ≃ ι) (X : N.L κ) :
    (N.shift s ι ⟨_, norm_structure_entropy_decomposition_determinant.flat_equiv_preserves_C N e X.2⟩).1 =
        (N.shift s κ X).1.reindex_T (if_then_pick ℤ e) := by
  classical
  exact (N.det_mul_swap s _ _ (reindex_matrix_mul_symm e) X).2

theorem norm_structure_entropy_decomposition_determinant.shift_well_defined (s : ℝ) {X Y : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : X = Y) (hX : X ∈ N.L ι)
    (hY : Y ∈ N.L ι) :
    (N.shift s ι ⟨X, hX⟩).1 = (N.shift s ι ⟨Y, hY⟩).1 := by
  subst h; rfl
end Equiv

section norm_structure_entropy_decomposition_determinant
variable (N : norm_structure_entropy_decomposition_determinant.{0} ℤ) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

def flat_lattice_sublattice (ι : Type) [Fintype ι] : Sublattice ((N.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι) where
  carrier := {A | flat A ∈ N.L (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (N.L _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (N.L _).infClosed hA hB

omit [DecidableEq n] [Nonempty n] in
theorem mem_iff_flat_mem_algebraic_number_theory_minkowski_3 {ι : Type} [Fintype ι] {A : (N.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι} :
    A ∈ flat_lattice_sublattice N n ι ↔ flat A ∈ N.L (ι × n) := Iff.rfl

def flat_order_iso (ι : Type) [Fintype ι] : flat_lattice_sublattice N n ι ≃o N.L (ι × n) where
  toFun A := ⟨flat A.1, A.2⟩
  invFun B := ⟨flat.symm B.1, by
    show flat (flat.symm B.1) ∈ N.L (ι × n)
    rw [OrderIso.apply_symm_apply]
    exact B.2⟩
  left_inv A := Subtype.ext (flat.symm_apply_apply A.1)
  right_inv B := Subtype.ext (flat.apply_symm_apply B.1)
  map_rel_iff' := flat.le_iff_le

def shift_action_algebraic_number_theory_minkowski (s : ℝ) (ι : Type) [Fintype ι] : flat_lattice_sublattice N n ι ≃o flat_lattice_sublattice N n ι :=
  (flat_order_iso N n ι).trans ((N.shift s (ι × n)).trans (flat_order_iso N n ι).symm)

variable {N n}

omit [DecidableEq n] [Nonempty n] in
theorem shift_action_flat_eq (s : ℝ) {ι : Type} [Fintype ι] (A : flat_lattice_sublattice N n ι) :
    flat (shift_action_algebraic_number_theory_minkowski N n s ι A).1 = (N.shift s (ι × n) ⟨flat A.1, A.2⟩).1 :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem shift_action_via_iso (s : ℝ) {ι : Type} [Fintype ι] (A : flat_lattice_sublattice N n ι) :
    flat_order_iso N n ι (shift_action_algebraic_number_theory_minkowski N n s ι A) = N.shift s (ι × n) (flat_order_iso N n ι A) :=
  (flat_order_iso N n ι).apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem flat_pow_eq_pow (ι : Type) [Fintype ι] : flat ((submodule_unit_lift n N.o).pow ι) = N.o.pow (ι × n) :=
  submodule_unit_lift_pow_compat N.o

variable (N n) {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem pow_mem_collection (ι : Type) [Fintype ι] : (submodule_unit_lift n N.o).pow ι ∈ flat_lattice_sublattice N n ι := by
  rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_3, flat_pow_eq_pow]
  exact N.T_o_in_C_unit _

omit [DecidableEq n] in
theorem rel_pow_finite_algebraic_number_theory_minkowski (A : (N.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι) (hA : A ∈ flat_lattice_sublattice N n ι) :
    normalized_flat_relation N.tostrict_complete_distance n A ((submodule_unit_lift n N.o).pow ι) ≠ ∞ ∧
        normalized_flat_relation N.tostrict_complete_distance n ((submodule_unit_lift n N.o).pow ι) A ≠ ∞ := by
  rw [normalized_flat_relation, normalized_flat_relation, flat_pow_eq_pow, ennreal_div_card_ne_infinity_iff, ennreal_div_card_ne_infinity_iff]
  exact N.fin _ hA

omit [DecidableEq n] [Nonempty n] in
theorem inf_transform_mem (t : Matrix κ ι ℤ) (A : (N.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι) (hA : A ∈ flat_lattice_sublattice N n ι)
    (B : (N.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub κ) (hB : B ∈ flat_lattice_sublattice N n κ) : A ⊓ B.reindex_T t ∈ flat_lattice_sublattice N n ι := by
  rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_3, OrderIso.map_inf, flat_comap_compat]
  exact N.inf_image_preserves_Q _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem map_sup_mem (t : Matrix κ ι ℤ) (A : (N.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι) (hA : A ∈ flat_lattice_sublattice N n ι)
    (B : (N.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub κ) (hB : B ∈ flat_lattice_sublattice N n κ) : A.map t ⊔ B ∈ flat_lattice_sublattice N n κ := by
  rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_3, OrderIso.map_sup, flat_map_compat]
  exact N.map_sup_mem_2 _ _ hA _ hB

omit [Nonempty n] in
theorem matrix_map_preserves_null_set [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1) :
    (∀ A ∈ flat_lattice_sublattice N n ι, A.map t ∈ flat_lattice_sublattice N n κ) ∧ ∀ A ∈ flat_lattice_sublattice N n ι,
        A.reindex_T s ∈ flat_lattice_sublattice N n κ := by
  refine ⟨fun A hA => ?_, fun A hA => ?_⟩
  · rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_3, flat_map_compat]
    exact (N.map_mem' _ _ (determinant_minor_right_inverse h)).1 _ hA
  · rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_3, flat_comap_compat]
    exact (N.map_mem' _ _ (determinant_minor_right_inverse h)).2 _ hA

omit [DecidableEq n] [Nonempty n] in
theorem join_preserves_null_set (A : (N.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι) (hA : A ∈ flat_lattice_sublattice N n ι)
    (B : (N.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub κ)
    (hB : B ∈ flat_lattice_sublattice N n κ) : A.Sub_sum B ∈ flat_lattice_sublattice N n (ι ⊕ κ) := by
  rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_3, flat_preserves_join]
  exact norm_structure_entropy_decomposition_determinant.flat_equiv_preserves_C N _ (N.sum_submodule_mem _ hA _ hB)

omit [DecidableEq n] in
theorem null_set_closed_under_limit (A : ℕ → (N.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι) (B : (N.tomatroid_structure_entropy_decomposition_determinant_2.column_weight n).Sub ι)
    (hA : ∀ k, A k ∈ flat_lattice_sublattice N n ι)
    (hB : Tendsto (fun k => normalized_flat_relation N.tostrict_complete_distance n (A k) B + normalized_flat_relation N.tostrict_complete_distance n B (A k)) atTop (𝓝 0)) :
    B ∈ flat_lattice_sublattice N n ι := by
  refine N.closed (fun k => flat (A k)) (flat B) hA ((tendsto_div_card_iff_tendsto_zero (n := n)).1 ?_)
  simpa only [normalized_flat_relation, ENNReal.add_div] using hB

omit [DecidableEq n] [Nonempty n] in
theorem shift_add_composition (s t : ℝ) (ι : Type) [Fintype ι] (A : flat_lattice_sublattice N n ι) :
    shift_action_algebraic_number_theory_minkowski N n (s + t) ι A = shift_action_algebraic_number_theory_minkowski N n s ι (shift_action_algebraic_number_theory_minkowski N n t ι A) :=
  (flat_order_iso N n ι).injective <| by rw [shift_action_via_iso, shift_action_via_iso, shift_action_via_iso,
                                           N.shift_add]

omit [DecidableEq n] [Nonempty n] in
theorem shift_preserves_relation_algebraic_number_theory_minkowski (s : ℝ) (ι : Type) [Fintype ι] (A B : flat_lattice_sublattice N n ι) :
    normalized_flat_relation N.tostrict_complete_distance n (shift_action_algebraic_number_theory_minkowski N n s ι A).1 (shift_action_algebraic_number_theory_minkowski N n s ι B).1 =
        normalized_flat_relation N.tostrict_complete_distance n A.1 B.1 := by
  rw [normalized_flat_relation, normalized_flat_relation, shift_action_flat_eq, shift_action_flat_eq, N.rel_shift_invariant]

omit [DecidableEq n] in
theorem shift_of_base_element_relation (s : ℝ) (ι : Type) [Fintype ι] (hs : 0 ≤ s) :
    (submodule_unit_lift n N.o).pow ι ≤ (shift_action_algebraic_number_theory_minkowski N n s ι ⟨_, pow_mem_collection N n ι⟩).1 ∧
      normalized_flat_relation N.tostrict_complete_distance n (shift_action_algebraic_number_theory_minkowski N n s ι ⟨_, pow_mem_collection N n ι⟩).1 ((submodule_unit_lift n N.o).pow ι) =
        ENNReal.ofReal (s * Fintype.card ι) := by
  have e : (N.shift s (ι × n) ⟨flat ((submodule_unit_lift n N.o).pow ι), pow_mem_collection N n ι⟩).1 =
      (N.shift s (ι × n) ⟨N.o.pow (ι × n), N.T_o_in_C_unit (ι × n)⟩).1 :=
          norm_structure_entropy_decomposition_determinant.shift_well_defined N s (flat_pow_eq_pow ι) _ _
  refine ⟨flat.le_iff_le.1 ?_, ?_⟩
  · rw [shift_action_flat_eq, e, flat_pow_eq_pow]
    exact (N.shift_bound s (ι × n) hs).1
  · rw [normalized_flat_relation, shift_action_flat_eq, e, flat_pow_eq_pow, (N.shift_bound s (ι × n) hs).2, Fintype.card_prod,
        Nat.cast_mul,
      ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel_right ennreal_card_ne_zero ennreal_card_ne_infinity]

omit [DecidableEq n] [Nonempty n] in
theorem shift_map_sup (s : ℝ) (t : Matrix κ ι ℤ) (A : flat_lattice_sublattice N n ι) (B : flat_lattice_sublattice N n κ) :
    (shift_action_algebraic_number_theory_minkowski N n s κ ⟨_, map_sup_mem N n t A.1 A.2 B.1 B.2⟩).1 =
      (shift_action_algebraic_number_theory_minkowski N n s ι A).1.map t ⊔ (shift_action_algebraic_number_theory_minkowski N n s κ B).1 := flat.injective <| by
  rw [shift_action_flat_eq]
  refine (norm_structure_entropy_decomposition_determinant.shift_well_defined N s (by rw [OrderIso.map_sup, flat_map_compat]) _
    (N.map_sup_mem_2 (block_diagonal_matrix_entropy_decomposition_determinant n t) _ A.2 _ B.2)).trans
    ((N.shift_commutes_with_ring_map s (block_diagonal_matrix_entropy_decomposition_determinant n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_sup, flat_map_compat, shift_action_flat_eq, shift_action_flat_eq]

omit [DecidableEq n] [Nonempty n] in
theorem shift_inf_comap_algebraic_number_theory_minkowski (s : ℝ) (t : Matrix κ ι ℤ) (A : flat_lattice_sublattice N n ι) (B : flat_lattice_sublattice N n κ) :
    (shift_action_algebraic_number_theory_minkowski N n s ι ⟨_, inf_transform_mem N n t A.1 A.2 B.1 B.2⟩).1 =
      (shift_action_algebraic_number_theory_minkowski N n s ι A).1 ⊓ (shift_action_algebraic_number_theory_minkowski N n s κ B).1.reindex_T t := flat.injective <| by
  rw [shift_action_flat_eq]
  refine (norm_structure_entropy_decomposition_determinant.shift_well_defined N s (by rw [OrderIso.map_inf, flat_comap_compat]) _
    (N.inf_image_preserves_Q (block_diagonal_matrix_entropy_decomposition_determinant n t) _ A.2 _ B.2)).trans
    ((N.norm_bound s (block_diagonal_matrix_entropy_decomposition_determinant n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_inf, flat_comap_compat, shift_action_flat_eq, shift_action_flat_eq]

omit [Nonempty n] in
theorem shift_commutes_with_matrix_map (r : ℝ) [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ)
    (h : t * s = 1)
    (A : flat_lattice_sublattice N n ι) :
    (shift_action_algebraic_number_theory_minkowski N n r κ ⟨_, (matrix_map_preserves_null_set N n t s h).1 A.1 A.2⟩).1 =
        (shift_action_algebraic_number_theory_minkowski N n r ι A).1.map t ∧
      (shift_action_algebraic_number_theory_minkowski N n r κ ⟨_, (matrix_map_preserves_null_set N n t s h).2 A.1 A.2⟩).1 =
          (shift_action_algebraic_number_theory_minkowski N n r ι A).1.reindex_T s := by
  have h' := determinant_minor_right_inverse (n := n) h
  refine ⟨flat.injective ?_, flat.injective ?_⟩
  · rw [shift_action_flat_eq]
    refine (norm_structure_entropy_decomposition_determinant.shift_well_defined N r (flat_map_compat t A.1) _ ((N.map_mem' _ _ h').1 _ A.2)).trans
      ((N.det_mul_swap r _ _ h' ⟨flat A.1, A.2⟩).1.trans ?_)
    rw [flat_map_compat, shift_action_flat_eq]
  · rw [shift_action_flat_eq]
    refine (norm_structure_entropy_decomposition_determinant.shift_well_defined N r (flat_comap_compat s A.1) _ ((N.map_mem' _ _ h').2 _ A.2)).trans
      ((N.det_mul_swap r _ _ h' ⟨flat A.1, A.2⟩).2.trans ?_)
    rw [flat_comap_compat, shift_action_flat_eq]

omit [DecidableEq n] [Nonempty n] in
theorem shift_sum_pair (r : ℝ) (A : flat_lattice_sublattice N n ι) (B : flat_lattice_sublattice N n κ) :
    (shift_action_algebraic_number_theory_minkowski N n r (ι ⊕ κ) ⟨_, join_preserves_null_set N n A.1 A.2 B.1 B.2⟩).1 =
      (shift_action_algebraic_number_theory_minkowski N n r ι A).1.Sub_sum (shift_action_algebraic_number_theory_minkowski N n r κ B).1 := flat.injective <| by
  rw [shift_action_flat_eq]
  refine (norm_structure_entropy_decomposition_determinant.shift_well_defined N r (flat_preserves_join A.1 B.1) _
    (norm_structure_entropy_decomposition_determinant.flat_equiv_preserves_C N _ (N.sum_submodule_mem (flat A.1) A.2 (flat B.1) B.2))).trans
    ((norm_structure_entropy_decomposition_determinant.shift_commutes_with_equiv N r (Equiv.sumProdDistrib ι κ n).symm
      ⟨_, N.sum_submodule_mem (flat A.1) A.2 (flat B.1) B.2⟩).trans ?_)
  rw [N.norm_mul_2 r ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩, flat_preserves_join, shift_action_flat_eq, shift_action_flat_eq]

def norm_structure_entropy_decomposition_determinant.column_weight : norm_structure_entropy_decomposition_determinant.{0} ℤ where
  tostrict_complete_distance := strict_complete_distance.column_weight N.tostrict_complete_distance n
  o := submodule_unit_lift n N.o
  L := flat_lattice_sublattice N n
  T_o_in_C_unit := pow_mem_collection N n
  fin := rel_pow_finite_algebraic_number_theory_minkowski N n
  inf_image_preserves_Q := inf_transform_mem N n
  map_sup_mem_2 := map_sup_mem N n
  map_mem' := matrix_map_preserves_null_set N n
  sum_submodule_mem := join_preserves_null_set N n
  closed := null_set_closed_under_limit N n
  shift := shift_action_algebraic_number_theory_minkowski N n
  shift_add := shift_add_composition N n
  rel_shift_invariant := shift_preserves_relation_algebraic_number_theory_minkowski N n
  shift_bound := shift_of_base_element_relation N n
  shift_commutes_with_ring_map := fun s {_ _} [_] [_] t A B => shift_map_sup N n s t A B
  norm_bound := fun s {_ _} [_] [_] t A B => shift_inf_comap_algebraic_number_theory_minkowski N n s t A B
  det_mul_swap := fun r {_ _} [_] [_] [_] t s h A => shift_commutes_with_matrix_map N n r t s h A
  norm_mul_2 := fun r {_ _} [_] [_] A B => shift_sum_pair N n r A B

end norm_structure_entropy_decomposition_determinant

end bounded_height_framework.algebraic_number_theory_minkowski

end

end
