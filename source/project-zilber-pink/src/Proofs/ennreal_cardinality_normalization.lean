import Proofs.block_diagonal_kronecker_map

open Filter Topology
open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant matroid_structure_entropy_decomposition_determinant_4

section sieve_parameter_context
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

theorem div_card_D_tendsto_zero {α : Type} {l : Filter α} {f : α → ℝ≥0∞} :
    Tendsto (fun x => f x / Fintype.card n) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  constructor
  · intro h
    simpa [ennreal_mul_div_card_cancel] using ENNReal.Tendsto.const_mul h (Or.inr (ennreal_card_ne_infinity (n := n)))
  · intro h
    simpa using ENNReal.Tendsto.div_const h (Or.inr (ennreal_card_ne_zero (n := n)))
end sieve_parameter_context

section strict_complete_distance
variable (N : strict_complete_distance.{0} ℤ) (n : Type) [Fintype n] [Nonempty n]

def normalized_flat_relation {ι : Type} [Fintype ι] (A B : (N.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι) : ℝ≥0∞ :=
  N.rel (flat A) (flat B) / Fintype.card n

omit [Nonempty n] in
theorem normalized_flat_relation_is_pseudo_metric : distance_axioms_entropy_decomposition_determinant (N.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n) (normalized_flat_relation N n) where
  rel_zero_of_le h := by rw [normalized_flat_relation, N.rel_zero_of_le (flat.monotone h), ENNReal.zero_div]
  rel_inf_eq_rel A B := by rw [normalized_flat_relation, normalized_flat_relation, OrderIso.map_inf, N.rel_inf_eq_rel]
  rel_add h h' := by
    rw [normalized_flat_relation, normalized_flat_relation, normalized_flat_relation, N.rel_add (flat.monotone h) (flat.monotone h'), ENNReal.add_div]
  rel_map t A B := by rw [normalized_flat_relation, normalized_flat_relation, OrderIso.map_sup, flat_map_eq, flat_comap_eq, N.rel_map]

def strict_complete_distance.exists_homomorphism_with_evaluation_property : strict_complete_distance.{0} ℤ where
  todistance_structure_entropy_decomposition_determinant := distance_structure_entropy_decomposition_determinant.of_exists_and_bound (N.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n) (normalized_flat_relation N n) (normalized_flat_relation_is_pseudo_metric N n)
  strict h := flat.le_iff_le.1 (N.strict (ennreal_div_card_eq_zero_iff.1 h))
  complete :=
    { up := fun A mono fin => by
        have iterate_set_finite : (⨆ k, N.rel (flat (A k)) (flat (A 0))) ≠ ∞ :=
          (ennreal_div_card_ne_infinity_iff (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.up (fun k => flat (A k)) (flat.monotone.comp mono) iterate_set_finite
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (flat.symm B)) (flat (A k)) / (Fintype.card n : ℝ≥0∞)) atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact div_card_D_tendsto_zero.2 hB
      down := fun A anti fin => by
        have iterate_set_finite : (⨆ k, N.rel (flat (A 0)) (flat (A k))) ≠ ∞ :=
          (ennreal_div_card_ne_infinity_iff (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.down (fun k => flat (A k)) (flat.monotone.comp_antitone anti) iterate_set_finite
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (A k)) (flat (flat.symm B)) / (Fintype.card n : ℝ≥0∞)) atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact div_card_D_tendsto_zero.2 hB }

theorem strict_complete_distance.flat_lattice_rel_unfold {ι : Type} [Fintype ι] (A B : (N.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι) :
    (strict_complete_distance.exists_homomorphism_with_evaluation_property N n).rel A B = N.rel (flat A) (flat B) / Fintype.card n := rfl
end strict_complete_distance

section Equiv
variable (N : admissible_lattice_structure_entropy_decomposition_determinant_3.{0} ℤ) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem admissible_lattice_structure_entropy_decomposition_determinant_3.flat_equiv_preserves_C (e : κ ≃ ι) {X : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} (hX : X ∈ N.L κ) :
    X.preimage_2 (ite_choice ℤ e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (reindex_matrix_mul_symm e)).2 X hX

theorem admissible_lattice_structure_entropy_decomposition_determinant_3.shift_commutes_with_reindexing (s : ℝ) (e : κ ≃ ι) (X : N.L κ) :
    (N.shift s ι ⟨_, admissible_lattice_structure_entropy_decomposition_determinant_3.flat_equiv_preserves_C N e X.2⟩).1 = (N.shift s κ X).1.preimage_2 (ite_choice ℤ e) := by
  classical
  exact (N.det_mul_swap s _ _ (reindex_matrix_mul_symm e) X).2

theorem admissible_lattice_structure_entropy_decomposition_determinant_3.shift_well_defined_on_l (s : ℝ) {X Y : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : X = Y) (hX : X ∈ N.L ι) (hY : Y ∈ N.L ι) :
    (N.shift s ι ⟨X, hX⟩).1 = (N.shift s ι ⟨Y, hY⟩).1 := by
  subst h; rfl
end Equiv

section admissible_lattice_structure_entropy_decomposition_determinant_3
variable (N : admissible_lattice_structure_entropy_decomposition_determinant_3.{0} ℤ) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

def flat_lattice_sublattice (ι : Type) [Fintype ι] : Sublattice ((N.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι) where
  carrier := {A | flat A ∈ N.L (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (N.L _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (N.L _).infClosed hA hB

omit [DecidableEq n] [Nonempty n] in
theorem mem_iff_flat_mem_algebraic_number_theory_minkowski_3 {ι : Type} [Fintype ι] {A : (N.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι} :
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
theorem flat_pow_eq_pow (ι : Type) [Fintype ι] : flat ((flat_sub_lift n N.o).pow ι) = N.o.pow (ι × n) :=
  flat_sub_pow_commutes N.o

variable (N n) {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem pow_mem_collection (ι : Type) [Fintype ι] : (flat_sub_lift n N.o).pow ι ∈ flat_lattice_sublattice N n ι := by
  rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_3, flat_pow_eq_pow]
  exact N.o_in_C_unit _

omit [DecidableEq n] in
theorem pow_finite_distance (A : (N.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι) (hA : A ∈ flat_lattice_sublattice N n ι) :
    normalized_flat_relation N.tostrict_complete_distance n A ((flat_sub_lift n N.o).pow ι) ≠ ∞ ∧ normalized_flat_relation N.tostrict_complete_distance n ((flat_sub_lift n N.o).pow ι) A ≠ ∞ := by
  rw [normalized_flat_relation, normalized_flat_relation, flat_pow_eq_pow, ennreal_div_card_ne_infinity_iff, ennreal_div_card_ne_infinity_iff]
  exact N.fin _ hA

omit [DecidableEq n] [Nonempty n] in
theorem inf_transform_mem (t : Matrix κ ι ℤ) (A : (N.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι) (hA : A ∈ flat_lattice_sublattice N n ι)
    (B : (N.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub κ) (hB : B ∈ flat_lattice_sublattice N n κ) : A ⊓ B.preimage_2 t ∈ flat_lattice_sublattice N n ι := by
  rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_3, OrderIso.map_inf, flat_comap_eq]
  exact N.Q_preserved_under_inf_preimage _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem map_sup_mem (t : Matrix κ ι ℤ) (A : (N.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι) (hA : A ∈ flat_lattice_sublattice N n ι)
    (B : (N.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub κ) (hB : B ∈ flat_lattice_sublattice N n κ) : A.map t ⊔ B ∈ flat_lattice_sublattice N n κ := by
  rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_3, OrderIso.map_sup, flat_map_eq]
  exact N.map_sup_mem_2 _ _ hA _ hB

omit [Nonempty n] in
theorem matrix_inverse_preserves [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1) :
    (∀ A ∈ flat_lattice_sublattice N n ι, A.map t ∈ flat_lattice_sublattice N n κ) ∧ ∀ A ∈ flat_lattice_sublattice N n ι, A.preimage_2 s ∈ flat_lattice_sublattice N n κ := by
  refine ⟨fun A hA => ?_, fun A hA => ?_⟩
  · rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_3, flat_map_eq]
    exact (N.map_mem' _ _ (map_mul_eq_one_of_inverse h)).1 _ hA
  · rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_3, flat_comap_eq]
    exact (N.map_mem' _ _ (map_mul_eq_one_of_inverse h)).2 _ hA

omit [DecidableEq n] [Nonempty n] in
theorem sum_mem_algebraic_number_theory_minkowski (A : (N.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι) (hA : A ∈ flat_lattice_sublattice N n ι) (B : (N.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub κ)
    (hB : B ∈ flat_lattice_sublattice N n κ) : A.sum_submodule B ∈ flat_lattice_sublattice N n (ι ⊕ κ) := by
  rw [mem_iff_flat_mem_algebraic_number_theory_minkowski_3, flat_tensor_commutes]
  exact admissible_lattice_structure_entropy_decomposition_determinant_3.flat_equiv_preserves_C N _ (N.sum_submodule_mem _ hA _ hB)

omit [DecidableEq n] in
theorem limit_closure (A : ℕ → (N.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι) (B : (N.tomatroid_structure_entropy_decomposition_determinant_4.exists_homomorphism_with_evaluation_property n).Sub ι) (hA : ∀ k, A k ∈ flat_lattice_sublattice N n ι)
    (hB : Tendsto (fun k => normalized_flat_relation N.tostrict_complete_distance n (A k) B + normalized_flat_relation N.tostrict_complete_distance n B (A k)) atTop (𝓝 0)) :
    B ∈ flat_lattice_sublattice N n ι := by
  refine N.closed (fun k => flat (A k)) (flat B) hA ((div_card_D_tendsto_zero (n := n)).1 ?_)
  simpa only [normalized_flat_relation, ENNReal.add_div] using hB

omit [DecidableEq n] [Nonempty n] in
theorem shift_add_compose_algebraic_number_theory_minkowski (s t : ℝ) (ι : Type) [Fintype ι] (A : flat_lattice_sublattice N n ι) :
    shift_action_algebraic_number_theory_minkowski N n (s + t) ι A = shift_action_algebraic_number_theory_minkowski N n s ι (shift_action_algebraic_number_theory_minkowski N n t ι A) :=
  (flat_order_iso N n ι).injective <| by rw [shift_action_via_iso, shift_action_via_iso, shift_action_via_iso, N.shift_add]

omit [DecidableEq n] [Nonempty n] in
theorem shift_distance_invariant (s : ℝ) (ι : Type) [Fintype ι] (A B : flat_lattice_sublattice N n ι) :
    normalized_flat_relation N.tostrict_complete_distance n (shift_action_algebraic_number_theory_minkowski N n s ι A).1 (shift_action_algebraic_number_theory_minkowski N n s ι B).1 = normalized_flat_relation N.tostrict_complete_distance n A.1 B.1 := by
  rw [normalized_flat_relation, normalized_flat_relation, shift_action_flat_eq, shift_action_flat_eq, N.rel_shift_invariant]

omit [DecidableEq n] in
theorem shift_pow_bound_and_distance (s : ℝ) (ι : Type) [Fintype ι] (hs : 0 ≤ s) :
    (flat_sub_lift n N.o).pow ι ≤ (shift_action_algebraic_number_theory_minkowski N n s ι ⟨_, pow_mem_collection N n ι⟩).1 ∧
      normalized_flat_relation N.tostrict_complete_distance n (shift_action_algebraic_number_theory_minkowski N n s ι ⟨_, pow_mem_collection N n ι⟩).1 ((flat_sub_lift n N.o).pow ι) =
        ENNReal.ofReal (s * Fintype.card ι) := by
  have e : (N.shift s (ι × n) ⟨flat ((flat_sub_lift n N.o).pow ι), pow_mem_collection N n ι⟩).1 =
      (N.shift s (ι × n) ⟨N.o.pow (ι × n), N.o_in_C_unit (ι × n)⟩).1 := admissible_lattice_structure_entropy_decomposition_determinant_3.shift_well_defined_on_l N s (flat_pow_eq_pow ι) _ _
  refine ⟨flat.le_iff_le.1 ?_, ?_⟩
  · rw [shift_action_flat_eq, e, flat_pow_eq_pow]
    exact (N.shift_bound s (ι × n) hs).1
  · rw [normalized_flat_relation, shift_action_flat_eq, e, flat_pow_eq_pow, (N.shift_bound s (ι × n) hs).2, Fintype.card_prod, Nat.cast_mul,
      ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel_right ennreal_card_ne_zero ennreal_card_ne_infinity]

omit [DecidableEq n] [Nonempty n] in
theorem shift_map_sup (s : ℝ) (t : Matrix κ ι ℤ) (A : flat_lattice_sublattice N n ι) (B : flat_lattice_sublattice N n κ) :
    (shift_action_algebraic_number_theory_minkowski N n s κ ⟨_, map_sup_mem N n t A.1 A.2 B.1 B.2⟩).1 =
      (shift_action_algebraic_number_theory_minkowski N n s ι A).1.map t ⊔ (shift_action_algebraic_number_theory_minkowski N n s κ B).1 := flat.injective <| by
  rw [shift_action_flat_eq]
  refine (admissible_lattice_structure_entropy_decomposition_determinant_3.shift_well_defined_on_l N s (by rw [OrderIso.map_sup, flat_map_eq]) _
    (N.map_sup_mem_2 (block_diagonal_matrix_entropy_decomposition_determinant n t) _ A.2 _ B.2)).trans
    ((N.shift_commutes_with_ring_map s (block_diagonal_matrix_entropy_decomposition_determinant n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_sup, flat_map_eq, shift_action_flat_eq, shift_action_flat_eq]

omit [DecidableEq n] [Nonempty n] in
theorem shift_inf_comap_algebraic_number_theory_minkowski (s : ℝ) (t : Matrix κ ι ℤ) (A : flat_lattice_sublattice N n ι) (B : flat_lattice_sublattice N n κ) :
    (shift_action_algebraic_number_theory_minkowski N n s ι ⟨_, inf_transform_mem N n t A.1 A.2 B.1 B.2⟩).1 =
      (shift_action_algebraic_number_theory_minkowski N n s ι A).1 ⊓ (shift_action_algebraic_number_theory_minkowski N n s κ B).1.preimage_2 t := flat.injective <| by
  rw [shift_action_flat_eq]
  refine (admissible_lattice_structure_entropy_decomposition_determinant_3.shift_well_defined_on_l N s (by rw [OrderIso.map_inf, flat_comap_eq]) _
    (N.Q_preserved_under_inf_preimage (block_diagonal_matrix_entropy_decomposition_determinant n t) _ A.2 _ B.2)).trans
    ((N.norm_bound s (block_diagonal_matrix_entropy_decomposition_determinant n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_inf, flat_comap_eq, shift_action_flat_eq, shift_action_flat_eq]

omit [Nonempty n] in
theorem shift_inverse_matrix_pair (r : ℝ) [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1)
    (A : flat_lattice_sublattice N n ι) :
    (shift_action_algebraic_number_theory_minkowski N n r κ ⟨_, (matrix_inverse_preserves N n t s h).1 A.1 A.2⟩).1 = (shift_action_algebraic_number_theory_minkowski N n r ι A).1.map t ∧
      (shift_action_algebraic_number_theory_minkowski N n r κ ⟨_, (matrix_inverse_preserves N n t s h).2 A.1 A.2⟩).1 = (shift_action_algebraic_number_theory_minkowski N n r ι A).1.preimage_2 s := by
  have h' := map_mul_eq_one_of_inverse (n := n) h
  refine ⟨flat.injective ?_, flat.injective ?_⟩
  · rw [shift_action_flat_eq]
    refine (admissible_lattice_structure_entropy_decomposition_determinant_3.shift_well_defined_on_l N r (flat_map_eq t A.1) _ ((N.map_mem' _ _ h').1 _ A.2)).trans
      ((N.det_mul_swap r _ _ h' ⟨flat A.1, A.2⟩).1.trans ?_)
    rw [flat_map_eq, shift_action_flat_eq]
  · rw [shift_action_flat_eq]
    refine (admissible_lattice_structure_entropy_decomposition_determinant_3.shift_well_defined_on_l N r (flat_comap_eq s A.1) _ ((N.map_mem' _ _ h').2 _ A.2)).trans
      ((N.det_mul_swap r _ _ h' ⟨flat A.1, A.2⟩).2.trans ?_)
    rw [flat_comap_eq, shift_action_flat_eq]

omit [DecidableEq n] [Nonempty n] in
theorem shift_sum_pair (r : ℝ) (A : flat_lattice_sublattice N n ι) (B : flat_lattice_sublattice N n κ) :
    (shift_action_algebraic_number_theory_minkowski N n r (ι ⊕ κ) ⟨_, sum_mem_algebraic_number_theory_minkowski N n A.1 A.2 B.1 B.2⟩).1 =
      (shift_action_algebraic_number_theory_minkowski N n r ι A).1.sum_submodule (shift_action_algebraic_number_theory_minkowski N n r κ B).1 := flat.injective <| by
  rw [shift_action_flat_eq]
  refine (admissible_lattice_structure_entropy_decomposition_determinant_3.shift_well_defined_on_l N r (flat_tensor_commutes A.1 B.1) _
    (admissible_lattice_structure_entropy_decomposition_determinant_3.flat_equiv_preserves_C N _ (N.sum_submodule_mem (flat A.1) A.2 (flat B.1) B.2))).trans
    ((admissible_lattice_structure_entropy_decomposition_determinant_3.shift_commutes_with_reindexing N r (Equiv.sumProdDistrib ι κ n).symm
      ⟨_, N.sum_submodule_mem (flat A.1) A.2 (flat B.1) B.2⟩).trans ?_)
  rw [N.norm_mul_2 r ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩, flat_tensor_commutes, shift_action_flat_eq, shift_action_flat_eq]

def admissible_lattice_structure_entropy_decomposition_determinant_3.exists_homomorphism_with_evaluation_property : admissible_lattice_structure_entropy_decomposition_determinant_3.{0} ℤ where
  tostrict_complete_distance := strict_complete_distance.exists_homomorphism_with_evaluation_property N.tostrict_complete_distance n
  o := flat_sub_lift n N.o
  L := flat_lattice_sublattice N n
  o_in_C_unit := pow_mem_collection N n
  fin := pow_finite_distance N n
  Q_preserved_under_inf_preimage := inf_transform_mem N n
  map_sup_mem_2 := map_sup_mem N n
  map_mem' := matrix_inverse_preserves N n
  sum_submodule_mem := sum_mem_algebraic_number_theory_minkowski N n
  closed := limit_closure N n
  shift := shift_action_algebraic_number_theory_minkowski N n
  shift_add := shift_add_compose_algebraic_number_theory_minkowski N n
  rel_shift_invariant := shift_distance_invariant N n
  shift_bound := shift_pow_bound_and_distance N n
  shift_commutes_with_ring_map := fun s {_ _} [_] [_] t A B => shift_map_sup N n s t A B
  norm_bound := fun s {_ _} [_] [_] t A B => shift_inf_comap_algebraic_number_theory_minkowski N n s t A B
  det_mul_swap := fun r {_ _} [_] [_] [_] t s h A => shift_inverse_matrix_pair N n r t s h A
  norm_mul_2 := fun r {_ _} [_] [_] A B => shift_sum_pair N n r A B

end admissible_lattice_structure_entropy_decomposition_determinant_3

end bounded_height_framework.algebraic_number_theory_minkowski
