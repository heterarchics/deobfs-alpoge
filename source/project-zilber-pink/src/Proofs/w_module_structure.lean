import Proofs.scalar_extension_lattices
import Proofs.submodule_relation_props

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant Module

namespace w_module_restriction_diagonal
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (M : finite_strict_complete_distance.{0} ℚ)

def w_module_type (_b : Basis n ℚ 𝔽) (M : finite_strict_complete_distance.{0} ℚ) : Type := n → M.W

instance : AddCommGroup (w_module_type b M) := inferInstanceAs (AddCommGroup (n → M.W))
instance : Module ℚ (w_module_type b M) := inferInstanceAs (Module ℚ (n → M.W))

def w_module_ring_hom : 𝔽 →+* Module.End ℚ (w_module_type b M) where
  toFun a := multiplicative_action_instance M.W (Algebra.leftMulMatrix b a)
  map_one' := by rw [map_one, group_action_identity_group_action_lie_algebra_3]; rfl
  map_mul' a c := by rw [map_mul, group_action_mul_compat_group_action_lie_algebra]; rfl
  map_zero' := by rw [map_zero, matrix_to_linear_map_zero]; rfl
  map_add' a c := by rw [map_add, matrix_to_linear_map_add]; rfl

instance : Module 𝔽 (w_module_type b M) := Module.compHom _ (w_module_ring_hom b M)

theorem smul_eq_smul_def (a : 𝔽) (w : w_module_type b M) :
    a • w = (multiplicative_action_instance M.W (Algebra.leftMulMatrix b a) w : n → M.W) := rfl

instance : IsScalarTower ℚ 𝔽 (w_module_type b M) :=
  ⟨fun q a w => by
    change (multiplicative_action_instance M.W (Algebra.leftMulMatrix b (q • a))) w = q • (multiplicative_action_instance M.W (Algebra.leftMulMatrix b a)) w
    rw [map_smul, matrix_to_linear_map_smul]
    rfl⟩

variable {ι κ : Type}

def curry_pair_fn (y : ι → w_module_type b M) : ι × n → M.W := fun p => y p.1 p.2

def uncurry_pair_fn (x : ι × n → M.W) : ι → w_module_type b M := fun i k => x (i, k)

def uncurry_linear_map (ι : Type) : (ι × n → M.W) →ₗ[ℚ] (ι → w_module_type b M) where
  toFun := uncurry_pair_fn b M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def submodule_comap_uncurry (A : Submodule 𝔽 (ι → w_module_type b M)) : Submodule ℚ (ι × n → M.W) :=
  (A.restrictScalars ℚ).comap (uncurry_linear_map b M ι)

theorem mem_restrict_to_q_iff {A : Submodule 𝔽 (ι → w_module_type b M)} {x : ι × n → M.W} :
    x ∈ submodule_comap_uncurry b M A ↔ uncurry_pair_fn b M x ∈ A := Iff.rfl

theorem matrix_mul_commutes_eval [Fintype ι] (t : Matrix κ ι 𝔽) (y : ι → w_module_type b M) :
    curry_pair_fn b M (multiplicative_action_instance (w_module_type b M) t y) = multiplicative_action_instance M.W (left_mul_matrix_block_algebraic_number_theory_minkowski_2 b t) (curry_pair_fn b M y) := by
  funext p
  calc curry_pair_fn b M (multiplicative_action_instance (w_module_type b M) t y) p
      = Pi.evalAddMonoidHom (fun _ : n => M.W) p.2 (∑ i, t p.1 i • y i : w_module_type b M) := rfl
    _ = ∑ i, ∑ l, left_mul_matrix_block_algebraic_number_theory_minkowski_2 b t p (i, l) • curry_pair_fn b M y (i, l) :=
      (map_sum (Pi.evalAddMonoidHom (fun _ : n => M.W) p.2) (fun i => (t p.1 i • y i : w_module_type b M))
        Finset.univ).trans rfl
    _ = multiplicative_action_instance M.W (left_mul_matrix_block_algebraic_number_theory_minkowski_2 b t) (curry_pair_fn b M y) p :=
      (Fintype.sum_prod_type fun q : ι × n => left_mul_matrix_block_algebraic_number_theory_minkowski_2 b t p q • curry_pair_fn b M y q).symm.trans rfl

theorem restriction_le_iff {A B : Submodule 𝔽 (ι → w_module_type b M)} : submodule_comap_uncurry b M A ≤ submodule_comap_uncurry b M B ↔ A ≤ B :=
  ⟨fun h y hy => @h (curry_pair_fn b M y) hy, fun h _ hx => h hx⟩

theorem restrict_to_q_bot : submodule_comap_uncurry b M (⊥ : Submodule 𝔽 (ι → w_module_type b M)) = ⊥ := by
  ext x
  rw [mem_restrict_to_q_iff, Submodule.mem_bot, Submodule.mem_bot]
  refine ⟨fun h => funext fun p => congrFun (congrFun h p.1) p.2, ?_⟩
  rintro rfl
  rfl

theorem restrict_to_q_top : submodule_comap_uncurry b M (⊤ : Submodule 𝔽 (ι → w_module_type b M)) = ⊤ :=
  eq_top_iff.2 fun _ _ => Submodule.mem_top

theorem restrict_to_q_inf (A B : Submodule 𝔽 (ι → w_module_type b M)) :
    submodule_comap_uncurry b M (A ⊓ B) = submodule_comap_uncurry b M A ⊓ submodule_comap_uncurry b M B := by
  ext x
  exact Iff.rfl

theorem restrict_to_q_sup (A B : Submodule 𝔽 (ι → w_module_type b M)) :
    submodule_comap_uncurry b M (A ⊔ B) = submodule_comap_uncurry b M A ⊔ submodule_comap_uncurry b M B := by
  ext x
  rw [mem_restrict_to_q_iff, Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, e⟩
    exact ⟨curry_pair_fn b M y, hy, curry_pair_fn b M z, hz, congrArg (curry_pair_fn b M) e⟩
  · rintro ⟨u, hu, v, boolean_component_weight, rfl⟩
    exact ⟨uncurry_pair_fn b M u, hu, uncurry_pair_fn b M v, boolean_component_weight, rfl⟩

theorem restrict_to_q_map [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) (A : Submodule 𝔽 (ι → w_module_type b M)) :
    submodule_comap_uncurry b M (A.map (multiplicative_action_instance (w_module_type b M) t)) = (submodule_comap_uncurry b M A).map (multiplicative_action_instance M.W (left_mul_matrix_block_algebraic_number_theory_minkowski_2 b t)) := by
  ext x
  constructor
  · rintro ⟨y, hy, e⟩
    refine ⟨curry_pair_fn b M y, hy, ?_⟩
    rw [← matrix_mul_commutes_eval, e]
    rfl
  · rintro ⟨z, hz, rfl⟩
    exact ⟨uncurry_pair_fn b M z, hz, congrArg (uncurry_pair_fn b M) (matrix_mul_commutes_eval b M t (uncurry_pair_fn b M z))⟩

theorem restrict_to_q_comap [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) (B : Submodule 𝔽 (κ → w_module_type b M)) :
    submodule_comap_uncurry b M (B.comap (multiplicative_action_instance (w_module_type b M) t)) = (submodule_comap_uncurry b M B).comap (multiplicative_action_instance M.W (left_mul_matrix_block_algebraic_number_theory_minkowski_2 b t)) := by
  ext x
  have e := congrArg (uncurry_pair_fn b M) (matrix_mul_commutes_eval b M t (uncurry_pair_fn b M x))
  exact iff_of_eq (congrArg (· ∈ B) e)

def descend_submodule [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (multiplicative_action_instance M.W (left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) :
    Submodule 𝔽 (ι → w_module_type b M) where
  carrier := {y | curry_pair_fn b M y ∈ S}
  add_mem' hy hz := S.add_mem hy hz
  zero_mem' := S.zero_mem
  smul_mem' a y hy := by
    have h := hS a ⟨_, hy, rfl⟩
    rw [← matrix_mul_commutes_eval, matrix_vec_mul_smul, gl_rep_one] at h
    exact h

theorem restriction_of_descend_eq_self [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (multiplicative_action_instance M.W (left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) : submodule_comap_uncurry b M (descend_submodule b M S hS) = S := by
  ext x
  exact Iff.rfl

theorem closure_bot_mem : DistinguishedSubmoduleSet 𝔽 (w_module_type b M) fun ι => {A | submodule_comap_uncurry b M A ∈ M.D (ι × n)} where
  bot_mem ι _ := by
    change submodule_comap_uncurry b M ⊥ ∈ M.D (ι × n)
    rw [restrict_to_q_bot]
    exact M.bot_mem _
  inf_mem hA hB := by
    change submodule_comap_uncurry b M _ ∈ M.D _
    rw [restrict_to_q_inf]
    exact M.inf_mem hA hB
  sup_mem hA hB := by
    change submodule_comap_uncurry b M _ ∈ M.D _
    rw [restrict_to_q_sup]
    exact M.sup_mem hA hB
  map_mem t _ hA := by
    change submodule_comap_uncurry b M _ ∈ M.D _
    rw [restrict_to_q_map]
    exact M.map_mem _ hA
  mem_comap_of_mem_valuation_subring t _ hB := by
    change submodule_comap_uncurry b M _ ∈ M.D _
    rw [restrict_to_q_comap]
    exact M.mem_comap_of_mem_valuation_subring _ hB

def galois_submodule_lattice : matroid_structure_entropy_decomposition_determinant_4.{0} 𝔽 := matroid_structure_entropy_decomposition_determinant_4.of_exists_and_bound (w_module_type b M) (fun ι => {A | submodule_comap_uncurry b M A ∈ M.D (ι × n)}) (closure_bot_mem b M)

def to_diagonal_submodule (A : (galois_submodule_lattice b M).Sub ι) : M.Sub (ι × n) := ⟨submodule_comap_uncurry b M A.1, A.2⟩

variable [Fintype ι] [Fintype κ]

theorem to_diagonal_submodule_le_iff {A B : (galois_submodule_lattice b M).Sub ι} : to_diagonal_submodule b M A ≤ to_diagonal_submodule b M B ↔ A ≤ B :=
  restriction_le_iff b M

theorem to_diagonal_submodule_monotone : Monotone (to_diagonal_submodule b M (ι := ι)) := fun _ _ h => (to_diagonal_submodule_le_iff b M).2 h

theorem to_diagonal_submodule_sup (A B : (galois_submodule_lattice b M).Sub ι) :
    to_diagonal_submodule b M (A ⊔ B) = to_diagonal_submodule b M A ⊔ to_diagonal_submodule b M B := Subtype.ext (restrict_to_q_sup b M A.1 B.1)

theorem proj_inf_commutes (A B : (galois_submodule_lattice b M).Sub ι) :
    to_diagonal_submodule b M (A ⊓ B) = to_diagonal_submodule b M A ⊓ to_diagonal_submodule b M B := Subtype.ext (restrict_to_q_inf b M A.1 B.1)

theorem proj_bot_eq_bot : to_diagonal_submodule b M (⊥ : (galois_submodule_lattice b M).Sub ι) = ⊥ := Subtype.ext (restrict_to_q_bot b M)

theorem proj_top_eq_top : to_diagonal_submodule b M (⊤ : (galois_submodule_lattice b M).Sub ι) = ⊤ := Subtype.ext (restrict_to_q_top b M)

theorem proj_map_commutes (t : Matrix κ ι 𝔽) (A : (galois_submodule_lattice b M).Sub ι) :
    to_diagonal_submodule b M (A.map t) = (to_diagonal_submodule b M A).map (left_mul_matrix_block_algebraic_number_theory_minkowski_2 b t) := Subtype.ext (restrict_to_q_map b M t A.1)

theorem proj_comap_commutes (t : Matrix κ ι 𝔽) (B : (galois_submodule_lattice b M).Sub κ) :
    to_diagonal_submodule b M (B.preimage_2 t) = (to_diagonal_submodule b M B).preimage_2 (left_mul_matrix_block_algebraic_number_theory_minkowski_2 b t) := Subtype.ext (restrict_to_q_comap b M t B.1)

theorem scaled_identity_map_le [DecidableEq ι] (A : Submodule 𝔽 (ι → w_module_type b M)) (a : 𝔽) :
    (submodule_comap_uncurry b M A).map (multiplicative_action_instance M.W (left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (a • (1 : Matrix ι ι 𝔽)))) ≤ submodule_comap_uncurry b M A := by
  rw [← restrict_to_q_map]
  refine (restriction_le_iff b M).2 ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [matrix_vec_mul_smul, gl_rep_one]
  exact A.smul_mem a hy

theorem proj_scaled_identity_map_le [DecidableEq ι] (A : (galois_submodule_lattice b M).Sub ι) (a : 𝔽) :
    (to_diagonal_submodule b M A).map (left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (a • (1 : Matrix ι ι 𝔽))) ≤ to_diagonal_submodule b M A :=
  scaled_identity_map_le b M A.1 a

theorem stable_submodule_is_projected [DecidableEq ι] (S : M.Sub (ι × n))
    (hS : ∀ a : 𝔽, S.map (left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (a • (1 : Matrix ι ι 𝔽))) ≤ S) : ∃ S', to_diagonal_submodule b M S' = S :=
  ⟨⟨descend_submodule b M S.1 hS, Eq.mpr (congrArg (· ∈ M.D (ι × n)) (restriction_of_descend_eq_self b M S.1 hS)) S.2⟩,
    Subtype.ext (restriction_of_descend_eq_self b M S.1 hS)⟩

theorem limit_preserves_invariance {r : Matrix ι ι ℚ} {A : ℕ → M.Sub ι} {B : M.Sub ι} (hA : ∀ k, (A k).map r ≤ A k)
    (hB : Tendsto (fun k => M.rel (A k) B + M.rel B (A k)) atTop (𝓝 0)) : B.map r ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun k => (M.rel_triangle_ineq _ (A k) B).trans ?_))
  rw [add_comm, ← M.todistance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties (B.map r), M.rel_map]
  exact add_le_add le_rfl (M.todistance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties B fun x hx => hA k ⟨x, hx, rfl⟩)

theorem limit_of_projected_is_projected {A : ℕ → (galois_submodule_lattice b M).Sub ι} {B : M.Sub (ι × n)}
    (hB : Tendsto (fun k => M.rel (to_diagonal_submodule b M (A k)) B + M.rel B (to_diagonal_submodule b M (A k))) atTop (𝓝 0)) :
    ∃ B', to_diagonal_submodule b M B' = B := by
  classical
  exact stable_submodule_is_projected b M B fun a => limit_preserves_invariance M (fun k => proj_scaled_identity_map_le b M (A k) a) hB
variable (n) in
omit [DecidableEq n] in
theorem card_n_inv_ne_zero_w_module_restriction_diagonal_2 : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)

include b in
omit [DecidableEq n] in
theorem card_n_inv_ne_infinity : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ ∞ := by
  have := b.index_nonempty
  exact ENNReal.inv_ne_top.2 (by exact_mod_cast Fintype.card_ne_zero)

variable (n) in
omit [DecidableEq n] in
theorem sup_bounded_by_scaled_sup {f : ℕ → ℝ≥0∞} (h : (⨆ k, (Fintype.card n : ℝ≥0∞)⁻¹ * f k) ≠ ∞) : (⨆ k, f k) ≠ ∞ := by
  rw [← ENNReal.mul_iSup] at h
  exact fun e => h (by rw [e, ENNReal.mul_top (card_n_inv_ne_zero_w_module_restriction_diagonal_2 n)])

def normalized_rel_distance (A B : (galois_submodule_lattice b M).Sub ι) : ℝ≥0∞ :=
  (Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (to_diagonal_submodule b M A) (to_diagonal_submodule b M B)

omit [Fintype ι] [Fintype κ] in
theorem l_as_valuation : distance_axioms_entropy_decomposition_determinant (galois_submodule_lattice b M) fun A B => normalized_rel_distance b M A B where
  rel_zero_of_le h := by rw [normalized_rel_distance, M.rel_zero_of_le ((to_diagonal_submodule_le_iff b M).2 h), mul_zero]
  rel_inf_eq_rel A B := by rw [normalized_rel_distance, normalized_rel_distance, proj_inf_commutes, M.rel_inf_eq_rel]
  rel_add h h' := by
    rw [normalized_rel_distance, normalized_rel_distance, normalized_rel_distance, M.rel_add ((to_diagonal_submodule_le_iff b M).2 h) ((to_diagonal_submodule_le_iff b M).2 h'),
      mul_add]
  rel_map t A B := by rw [normalized_rel_distance, normalized_rel_distance, to_diagonal_submodule_sup, proj_map_commutes, proj_comap_commutes, M.rel_map]

def projected_submodule_metric_space : distance_structure_entropy_decomposition_determinant.{0} 𝔽 := distance_structure_entropy_decomposition_determinant.of_exists_and_bound (galois_submodule_lattice b M) (fun A B => normalized_rel_distance b M A B) (l_as_valuation b M)

omit [Fintype ι] [Fintype κ] in
theorem strict_mono_of_construction : strict_complete_finite_distance (projected_submodule_metric_space b M) where
  strict h := (to_diagonal_submodule_le_iff b M).1 (M.strict ((mul_eq_zero.1 h).resolve_left (card_n_inv_ne_zero_w_module_restriction_diagonal_2 n)))
  complete :=
    { up := fun A mono fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.up (fun k => to_diagonal_submodule b M (A k)) ((to_diagonal_submodule_monotone b M).comp mono)
          (sup_bounded_by_scaled_sup n (f := fun k => M.rel (to_diagonal_submodule b M (A k)) (to_diagonal_submodule b M (A 0))) fin)
        obtain ⟨B', rfl⟩ := limit_of_projected_is_projected b M (A := A) (B := B) (by simpa only [hB0, zero_add] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (card_n_inv_ne_infinity b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩
      down := fun A anti fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.down (fun k => to_diagonal_submodule b M (A k))
          ((to_diagonal_submodule_monotone b M).comp_antitone anti)
          (sup_bounded_by_scaled_sup n (f := fun k => M.rel (to_diagonal_submodule b M (A 0)) (to_diagonal_submodule b M (A k))) fin)
        obtain ⟨B', rfl⟩ := limit_of_projected_is_projected b M (A := A) (B := B) (by simpa only [hB0, add_zero] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (card_n_inv_ne_infinity b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩ }
  fin := ENNReal.mul_ne_top (card_n_inv_ne_infinity b) (finite_strict_complete_distance.rel_C_L_finite _ _)

def finite_strict_complete_distance_construction : finite_strict_complete_distance.{0} 𝔽 := finite_strict_complete_distance.of_exists_and_bound (projected_submodule_metric_space b M) (strict_mono_of_construction b M)

omit [Fintype κ] in
theorem card_mul_eq_scaled_card (S : (finite_strict_complete_distance_construction b M).Sub ι) :
    finite_strict_complete_distance.theta_log_map (to_diagonal_submodule b M S) = Fintype.card n * finite_strict_complete_distance.theta_log_map S := by
  have := b.index_nonempty
  change _ = _ * ((Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (to_diagonal_submodule b M S) (to_diagonal_submodule b M ⊥)).toReal
  rw [proj_bot_eq_bot, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  rfl

def galois_connection_instance : scalar_extension_data b M (finite_strict_complete_distance_construction b M) where
  e _ _ :=
    { toFun := to_diagonal_submodule b M
      map_sup' := to_diagonal_submodule_sup b M
      map_inf' := proj_inf_commutes b M
      map_top' := proj_top_eq_top b M
      map_bot' := proj_bot_eq_bot b M }
  theta_log_map S := card_mul_eq_scaled_card b M S
  map t S := proj_map_commutes b M t S
  comap t S := proj_comap_commutes b M t S
  surj_onto_image S hS := stable_submodule_is_projected b M S hS

end w_module_restriction_diagonal

open w_module_restriction_diagonal in
theorem scalar_extension_lattice_existence : scalar_extension_exists := fun _ _ _ _ _ _ b M => ⟨finite_strict_complete_distance_construction b M, ⟨galois_connection_instance b M⟩⟩

end bounded_height_framework.algebraic_number_theory_minkowski
