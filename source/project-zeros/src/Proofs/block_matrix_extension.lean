module

public import Proofs.cone_eval_mod_p
public import Proofs.witt_vector_frobenius
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.disjoint_dependence_invariants
public import Proofs.good_matrix_transvection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.block_matrix_extension_invariance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework

section Blocks
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : entropy_decomposition_determinant.measure_minkowski_constructions.greedy_basis_inductive W n} {ξ : encoding_function_type W n}
  {κ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

def sum_inr_zero_extension (a : ι × Fin n → ℝ≥0) : (ι ⊕ ι) × Fin n → ℝ≥0 := fun q => Sum.elim (fun α => a (α, q.2)) (fun _ => 0) q.1

def right_injection_weight (a : ι × Fin n → ℝ≥0) : (ι ⊕ ι) × Fin n → ℝ≥0 := fun q => Sum.elim (fun _ => 0) (fun α => a (α, q.2)) q.1

def wt (a : ι × Fin n → ℝ≥0) : (ι ⊕ ι) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun α => a (α, q.2)) (fun α => a (α, q.2)) q.1

theorem right_plus_doubled_eq_full (a : ι × Fin n → ℝ≥0) : sum_inr_zero_extension a + right_injection_weight a = wt a := by
  funext ⟨i, j⟩
  cases i <;> simp [sum_inr_zero_extension, right_injection_weight, wt]

def block_matrix_extension_block_matrix_extension_invariance (w : Matrix ι ι (witt_vector_over_Zp p)) (s : Finset ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) (witt_vector_over_Zp p) :=
  Matrix.fromBlocks w (Matrix.of fun α β => if α ∈ s then w α β else 0) 0 w

theorem block_extension_is_unit_det {w : Matrix ι ι (witt_vector_over_Zp p)} (hw : IsUnit w.det) (s : Finset ι) : matrix_linear_independent (block_matrix_extension_block_matrix_extension_invariance w s) :=
  spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties.diagonal_matrix_scalar_property.unit_det_implies
    (by rw [block_matrix_extension_block_matrix_extension_invariance, Matrix.det_fromBlocks_zero₂₁]; exact hw.mul hw)

theorem block_extension_insert_row_update (w : Matrix ι ι (witt_vector_over_Zp p)) {s : Finset ι} {α : ι} (hα : α ∉ s) :
    block_matrix_extension_block_matrix_extension_invariance w (insert α s) = (block_matrix_extension_block_matrix_extension_invariance w s).updateRow (Sum.inl α)
      (block_matrix_extension_block_matrix_extension_invariance w s (Sum.inl α) + ((p : witt_vector_over_Zp p) ^ 0 * 1) • block_matrix_extension_block_matrix_extension_invariance w s (Sum.inr α)) := by
  ext (i | i) (j | j) <;>
    simp only [block_matrix_extension_block_matrix_extension_invariance, Matrix.updateRow_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.of_apply, Finset.mem_insert, Matrix.zero_apply, Sum.inl.injEq, reduceCtorEq, if_false, pow_zero,
      one_mul, mul_zero, add_zero, zero_add] <;>
    split_ifs <;> simp_all

theorem invariant_under_finset (hξ : encoding_properties ζ ξ κ) {w : Matrix ι ι (witt_vector_over_Zp p)} (hw : IsUnit w.det)
    (Z : ι ⊕ ι → product_finite_type → ZMod (p ^ n)) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) (a : ι × Fin n → ℝ≥0) (s : Finset ι) :
    ξ Z (block_matrix_extension_block_matrix_extension_invariance w s) (wt a) = ξ Z (block_matrix_extension_block_matrix_extension_invariance w ∅) (wt a) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert α₀ s₀ hα ih =>
    rw [block_extension_insert_row_update w hα, hξ.rel_update Z (block_matrix_extension_block_matrix_extension_invariance w s₀) (wt a) (Sum.inl α₀) (Sum.inr α₀) 0 1 Sum.inl_ne_inr one_point_weighted_sum_probabilistic_independence_bounds
      (block_extension_is_unit_det hw s₀) (fun k => le_of_eq rfl), ih]

theorem submatrix_change_of_variables (hξ : encoding_properties ζ ξ κ) {w : Matrix ι ι (witt_vector_over_Zp p)} (hw : IsUnit w.det)
    {M : Matrix (ι ⊕ ι) (ι ⊕ ι) (witt_vector_over_Zp p)} (hM : matrix_linear_independent M) (e : ι ↪ ι ⊕ ι) (L : Matrix ι (ι ⊕ ι) ℤ)
    (hML : M.submatrix e id = w * L.map (Int.cast : ℤ → witt_vector_over_Zp p))
    (Z : ι ⊕ ι → product_finite_type → ZMod (p ^ n)) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) (Y : ι → product_finite_type → ZMod (p ^ n))
    (hY : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * Z β ω = Y α ω) (h_det_is_unit_2 : uniform_random_variable fun ω α => Y α ω)
    (b : (ι ⊕ ι) × Fin n → ℝ≥0) (a : ι × Fin n → ℝ≥0) (corollary_Q : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (hba : ∀ q, b (e q.1, q.2) = a q) :
    ξ Z M b = ξ Y w a := by
  have hw' : matrix_linear_independent w := spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties.diagonal_matrix_scalar_property.unit_det_implies hw
  have h_intro_11 : uniform_random_variable fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω := by
    simp only [hY]
    exact h_det_is_unit_2
  have pullback_pos_def_instance := hξ.pull Z L w a one_point_weighted_sum_probabilistic_independence_bounds h_intro_11 hw'
  have hY' : (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) = Y := funext fun α => funext fun ω => hY α ω
  rw [hY'] at pullback_pos_def_instance
  have hb : (fun q : ι × Fin n => b (e q.1, q.2)) = a := funext hba
  rw [hξ.sub Z M e b one_point_weighted_sum_probabilistic_independence_bounds hM corollary_Q, hML, hb, pullback_pos_def_instance]

theorem le_reflexivity (hξ : encoding_properties ζ ξ κ) {w : Matrix ι ι (witt_vector_over_Zp p)} (hw : IsUnit w.det) (a : ι × Fin n → ℝ≥0) :
    Le (fun E : product_finite_type → ι → ZMod (p ^ n) => ξ (fun α ω => E ω α) w a)
      (fun E : product_finite_type → ι → ZMod (p ^ n) => ξ (fun α ω => E ω α) w a) := by
  intro E E' h_idempotent
  show ξ (fun α ω => E ω α + E' ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a =
    ξ (fun α ω => E ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a
  set Z : ι ⊕ ι → product_finite_type → ZMod (p ^ n) := Sum.elim (fun α ω => E ω α) (fun α ω => E' ω α) with z_def_4
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω := by
    have h := independent_family_measure.indep_equiv_map h_idempotent (Equiv.sumArrowEquivProdArrow ι ι (ZMod (p ^ n))).symm
    convert h using 1
    funext ω β
    cases β <;> rfl
  have hE : uniform_random_variable fun ω α => E ω α := independent_family_measure.indep_fst h_idempotent
  have h_k_exists_2 : uniform_random_variable fun ω α => E' ω α := independent_family_measure.pair_independent_snd h_idempotent
  have hS : uniform_random_variable fun ω α => E ω α + E' ω α := by
    have h := uniform_random_variable.comp h_idempotent (surjective_add_hom_is_measurable (AddMonoidHom.fst (ι → ZMod (p ^ n)) (ι → ZMod (p ^ n)) +
      AddMonoidHom.snd (ι → ZMod (p ^ n)) (ι → ZMod (p ^ n))) fun y => ⟨(y, 0), by simp⟩)
    convert h using 1
    funext ω α
    simp
  have h_last_bound_3 : ∀ q : (ι ⊕ ι) × Fin n, q.1 ∉ Set.range (⟨Sum.inl, Sum.inl_injective⟩ : ι ↪ ι ⊕ ι) → sum_inr_zero_extension a q = 0 := by
    rintro ⟨i | i, j⟩ h
    · exact absurd ⟨i, rfl⟩ h
    · rfl
  have hr0 : ∀ q : (ι ⊕ ι) × Fin n, q.1 ∉ Set.range (⟨Sum.inr, Sum.inr_injective⟩ : ι ↪ ι ⊕ ι) → right_injection_weight a q = 0 := by
    rintro ⟨i | i, j⟩ h
    · rfl
    · exact absurd ⟨i, rfl⟩ h
  have h1 : ξ Z (block_matrix_extension_block_matrix_extension_invariance w Finset.univ) (sum_inr_zero_extension a) = ξ (fun α ω => E ω α + E' ω α) w a :=
    submatrix_change_of_variables hξ hw (block_extension_is_unit_det hw _) ⟨Sum.inl, Sum.inl_injective⟩ (Matrix.fromCols 1 1)
      (by ext α (β | β) <;> simp [block_matrix_extension_block_matrix_extension_invariance, Matrix.mul_apply, Matrix.one_apply])
      Z one_point_weighted_sum_probabilistic_independence_bounds _ (fun α ω => by simp [Fintype.sum_sum_type, z_def_4, Matrix.one_apply]) hS (sum_inr_zero_extension a) a h_last_bound_3 fun q => rfl
  have h2 : ξ Z (block_matrix_extension_block_matrix_extension_invariance w Finset.univ) (right_injection_weight a) = ξ (fun α ω => E' ω α) w a :=
    submatrix_change_of_variables hξ hw (block_extension_is_unit_det hw _) ⟨Sum.inr, Sum.inr_injective⟩ (Matrix.fromCols 0 1)
      (by ext α (β | β) <;> simp [block_matrix_extension_block_matrix_extension_invariance, Matrix.mul_apply, Matrix.one_apply])
      Z one_point_weighted_sum_probabilistic_independence_bounds _ (fun α ω => by simp [Fintype.sum_sum_type, z_def_4, Matrix.one_apply]) h_k_exists_2 (right_injection_weight a) a hr0 fun q => rfl
  have h3 : ξ Z (block_matrix_extension_block_matrix_extension_invariance w ∅) (sum_inr_zero_extension a) = ξ (fun α ω => E ω α) w a :=
    submatrix_change_of_variables hξ hw (block_extension_is_unit_det hw _) ⟨Sum.inl, Sum.inl_injective⟩ (Matrix.fromCols 1 0)
      (by ext α (β | β) <;> simp [block_matrix_extension_block_matrix_extension_invariance, Matrix.mul_apply, Matrix.one_apply])
      Z one_point_weighted_sum_probabilistic_independence_bounds _ (fun α ω => by simp [Fintype.sum_sum_type, z_def_4, Matrix.one_apply]) hE (sum_inr_zero_extension a) a h_last_bound_3 fun q => rfl
  have h4 : ξ Z (block_matrix_extension_block_matrix_extension_invariance w ∅) (right_injection_weight a) = ξ (fun α ω => E' ω α) w a :=
    submatrix_change_of_variables hξ hw (block_extension_is_unit_det hw _) ⟨Sum.inr, Sum.inr_injective⟩ (Matrix.fromCols 0 1)
      (by ext α (β | β) <;> simp [block_matrix_extension_block_matrix_extension_invariance, Matrix.mul_apply, Matrix.one_apply])
      Z one_point_weighted_sum_probabilistic_independence_bounds _ (fun α ω => by simp [Fintype.sum_sum_type, z_def_4, Matrix.one_apply]) h_k_exists_2 (right_injection_weight a) a hr0 fun q => rfl
  calc ξ (fun α ω => E ω α + E' ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a
      = ξ Z (block_matrix_extension_block_matrix_extension_invariance w Finset.univ) (sum_inr_zero_extension a) ⊞₂ ξ Z (block_matrix_extension_block_matrix_extension_invariance w Finset.univ) (right_injection_weight a) := by rw [h1, h2]
    _ = ξ Z (block_matrix_extension_block_matrix_extension_invariance w Finset.univ) (wt a) := by
      rw [← hξ.add Z _ _ _ one_point_weighted_sum_probabilistic_independence_bounds (block_extension_is_unit_det hw _), right_plus_doubled_eq_full]
    _ = ξ Z (block_matrix_extension_block_matrix_extension_invariance w ∅) (wt a) := invariant_under_finset hξ hw Z one_point_weighted_sum_probabilistic_independence_bounds a _
    _ = ξ Z (block_matrix_extension_block_matrix_extension_invariance w ∅) (sum_inr_zero_extension a) ⊞₂ ξ Z (block_matrix_extension_block_matrix_extension_invariance w ∅) (right_injection_weight a) := by
      rw [← right_plus_doubled_eq_full, hξ.add Z _ _ _ one_point_weighted_sum_probabilistic_independence_bounds (block_extension_is_unit_det hw _)]
    _ = ξ (fun α ω => E ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a := by rw [h3, h4]

theorem eqv_2 (hξ : encoding_properties ζ ξ κ) {w : Matrix ι ι (witt_vector_over_Zp p)} (hw : IsUnit w.det) (a : ι × Fin n → ℝ≥0) :
    Eqv (fun E : product_finite_type → ι → ZMod (p ^ n) => ξ (fun α ω => E ω α) w a) := fun g E hE =>
  hξ.r_equivariance_under_sl2z (fun α ω => E ω α) w a g hE
    (spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties.diagonal_matrix_scalar_property.unit_det_implies hw)

end Blocks

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : encoding_function_type W (m + 1)} {Z : Fin (r + 1) → product_finite_type → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem modular_bound_and_le (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hξ : full_level_property S U lam m ξ)
    (hc : antitone_finitely_supported (m + 1) c) (x : witt_vector_over_Zp p) :
    eqv_and_measurable_structure (fun E : product_finite_type → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c)) ∧
      Le (fun E : product_finite_type → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c))
        (fun E : product_finite_type → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c)) := by
  have hw : IsUnit (binomial_lower_triangular_matrix (R := witt_vector_over_Zp p) r x).det := by rw [elementary_matrix_det_eq_one]; exact isUnit_one
  exact ⟨⟨eqv_2 hξ.2 hw _, fun E hE => disjoint_dependence_and_matrix_invariants.unit_det_preserves_nonzero hξ.2 hw _ hE⟩, le_reflexivity hξ.2 hw _⟩

end spectral_character_approximation.cone_evaluation_bounds.block_matrix_extension_invariance
