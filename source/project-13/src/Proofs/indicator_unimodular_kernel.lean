import Proofs.teichmuller_frobenius_bounds

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace indicator_matrix_construction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def indicator_weight_function_indicator_matrix_construction {ρ : Type} (j : Fin n) (c : ρ → ℝ≥0) : ρ × Fin n → ℝ≥0 :=
  fun q => if q.2 = j then c q.1 else 0

theorem indicator_weight_smul_compat {ρ : Type} (j : Fin n) (t : ℝ≥0) (c : ρ → ℝ≥0) : indicator_weight_function_indicator_matrix_construction j (t • c) =
    t • indicator_weight_function_indicator_matrix_construction j c := by
  funext q
  simp only [indicator_weight_function_indicator_matrix_construction, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem double_sum_indicator_kernel {ρ : Type} [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (j : Fin n) (c d : ρ → ℝ≥0) :
    ∑ x, ∑ y, (indicator_weight_function_indicator_matrix_construction j c x : ℝ) * measure_minkowski_constructions.inner_product_of_up_maps_formula ρ n κ x y * indicator_weight_function_indicator_matrix_construction j d y =
      ((j : ℕ) + 1) * κ * ∑ r, (c r : ℝ) * d r := by
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single j (fun j' _ h => by simp [indicator_weight_function_indicator_matrix_construction, h]) (by simp), Fintype.sum_prod_type,
    Finset.sum_eq_single r (fun r' _ h => by simp [measure_minkowski_constructions.inner_product_of_up_maps_formula, Ne.symm h]) (by simp),
    Finset.sum_eq_single j (fun j' _ h => by simp [indicator_weight_function_indicator_matrix_construction, h]) (by simp)]
  simp [indicator_weight_function_indicator_matrix_construction, measure_minkowski_constructions.inner_product_of_up_maps_formula]
  ring

omit [Fact p.Prime] in
theorem uniqueness_from_sum_elim {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z : A → product_finite_type → ZMod (p ^ n)) (V : B → product_finite_type → ZMod (p ^ n))
    (hU : uniform_random_variable fun ω α => Sum.elim Z V α ω) : uniform_random_variable fun ω α => Z α ω := by
  let f : (A ⊕ B → ZMod (p ^ n)) →+ (A → ZMod (p ^ n)) :=
    { toFun := fun g a => g (Sum.inl a), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact hU.comp (probabilistic_independence_bounds.surj_hom_preserves_independence f fun g => ⟨Sum.elim g 0, rfl⟩)

omit [NeZero p] in
theorem row_update_preserves_unimodularity {A σ : Type} [Fintype σ] [DecidableEq σ] {w : Matrix σ A (witt_vector_over_Zp p)}
    {α γ : σ}
    (hαγ : α ≠ γ) (s : witt_vector_over_Zp p) (hw : matrix_submodule_retraction w) : matrix_submodule_retraction (w.updateRow α (w α + s • w γ)) := by
  rw [matrix_submodule_retraction, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ x l, ((w.updateRow α (w α + s • w γ)) x l).coeff 0 =
      (w x l).coeff 0 + if x = α then s.coeff 0 * (w γ l).coeff 0 else 0 := fun x l => by
    by_cases hx : x = α
    · subst hx
      simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [hx]
  have key := hw (g + Pi.single γ (g α * s.coeff 0)) (by
    rw [← hg]
    funext l
    simp only [row, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Pi.single_apply,
      ite_mul, zero_mul]
    ring)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using key α
  intro x
  by_cases hx : x = γ
  · subst hx
    simpa [hα] using key x
  · simpa [Pi.single_apply, hx] using key x

variable {ζ : greedy_basis_inductive W n} {ξ : morphism_family_type W n} {κ : ℝ}

theorem xi_vanishes_at_zero (hξ : good_morphism_structure ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) (hU : uniform_random_variable fun ω α => Z α ω)
    (hw : matrix_submodule_retraction w) :
    ξ Z w 0 = 0 := by
  simpa using hξ.smul Z w 0 0 hU hw

theorem xi_additive_over_finset (hξ : good_morphism_structure ζ ξ κ) {A σ ι : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) (hU : uniform_random_variable fun ω α => Z α ω)
    (hw : matrix_submodule_retraction w)
    (s : Finset ι) (g : ι → σ × Fin n → ℝ≥0) :
    probabilistic_independence_bounds.box_finset_sum s (fun x => ξ Z w (g x)) = ξ Z w (∑ x ∈ s, g x) := by
  have key : ∀ l : List ι, (l.map fun x => ξ Z w (g x)).foldr (· ⊞₂ ·) 0 = ξ Z w (l.map g).sum := by
    intro l
    induction l with
    | nil => exact (xi_vanishes_at_zero hξ Z w hU hw).symm
    | cons x l ih => rw [List.map_cons, List.foldr_cons, ih, List.map_cons, List.sum_cons,
                       hξ.add Z w _ _ hU hw]
  rw [probabilistic_independence_bounds.box_finset_sum, key, Finset.sum_map_toList]

theorem xi_single_row_reduction (hξ : good_morphism_structure ζ ξ κ) {A ρ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    [DecidableEq ρ]
    (Z : A → product_finite_type → ZMod (p ^ n)) (M : Matrix ρ A (witt_vector_over_Zp p)) (hU : uniform_random_variable fun ω α => Z α ω)
    (hM : matrix_submodule_retraction M) (j : Fin n)
    (r : ρ) {v : A → witt_vector_over_Zp p} (boolean_component_weight : M r = v) :
    ξ Z M (indicator_weight_function_indicator_matrix_construction j (Pi.single r 1)) = ξ Z (witt_vector_col_matrix v) (Pi.single ((), j) 1) := by
  rw [hξ.sub Z M ⟨fun _ : Unit => r, fun _ _ _ => rfl⟩ _ hU hM ?_]
  · subst boolean_component_weight
    congr 1
    funext q
    obtain ⟨⟨⟩, j'⟩ := q
    show indicator_weight_function_indicator_matrix_construction j (Pi.single r 1) (r, j') =
        (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) ((), j')
    simp [indicator_weight_function_indicator_matrix_construction, Pi.single_apply]
  · rintro ⟨r', j'⟩ hr
    have : r' ≠ r := fun h => hr ⟨(), h.symm⟩
    simp [indicator_weight_function_indicator_matrix_construction, this]

theorem xi_invariance_under_sum_elim (hξ : good_morphism_structure ζ ξ κ) {A B σ : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B]
    [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ n)) (V : B → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p))
    (a : σ × Fin n → ℝ≥0) (hU : uniform_random_variable fun ω α => Sum.elim Z V α ω) (hw : matrix_submodule_retraction w) :
    ξ Z w a = ξ (Sum.elim Z V) (Matrix.of fun s => Sum.elim (w s) 0) a := by
  let P : Matrix A (A ⊕ B) ℤ := Matrix.of fun α β => if β = Sum.inl α then 1 else 0
  have e : ∀ α ω, ∑ β, (P α β : ZMod (p ^ n)) * Sum.elim Z V β ω = Z α ω := fun α ω => by
    simp [P]
  have h := hξ.pull (Sum.elim Z V) P w a hU (by simp only [e]; exact uniqueness_from_sum_elim Z V hU) hw
  simp only [e] at h
  rw [h]
  congr 1
  ext s β
  cases β <;> simp [P, Matrix.mul_apply]

theorem row_update_preserves_xi_value (hξ : good_morphism_structure ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ]
    (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) (a : σ × Fin n → ℝ≥0) (α : σ)
    (χ : σ → witt_vector_over_Zp p)
    (hU : uniform_random_variable fun ω α => Z α ω) (hw : matrix_submodule_retraction w)
    (h_pos_zero_two : ∀ γ m, tag_of (fun j => a (α, j)) m ≤ tag_of (fun j => a (γ, j)) m) (s : Finset σ)
    (hs : α ∉ s) :
    matrix_submodule_retraction (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, add_zero, Matrix.updateRow_eq_self]
    exact ⟨hw, rfl⟩
  | @insert γ s hγ ih =>
    have kernel_nonzero : α ≠ γ := fun h => hs (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨hf, he⟩ := ih fun h => hs (Finset.mem_insert_of_mem h)
    have eq : w.updateRow α (w α + ∑ x ∈ insert γ s, χ x • w x) =
        (w.updateRow α (w α + ∑ x ∈ s, χ x • w x)).updateRow α
          ((w.updateRow α (w α + ∑ x ∈ s, χ x • w x)) α +
            ((p : witt_vector_over_Zp p) ^ 0 * χ γ) • (w.updateRow α (w α + ∑ x ∈ s, χ x • w x)) γ) := by
      ext r x
      by_cases hr : r = α
      · subst hr
        simp [Finset.sum_insert hγ, Matrix.updateRow_ne kernel_nonzero.symm, Finset.sum_apply]
        ring_nf
      · simp [Matrix.updateRow_ne hr]
    rw [eq]
    refine ⟨?_, (hξ.shear_map Z _ a α γ 0 (χ γ) kernel_nonzero hU hf fun m => by simpa using h_pos_zero_two γ m).trans he⟩
    simpa using row_update_preserves_unimodularity kernel_nonzero (χ γ) hf

def indicator_pair_column {A N L : Type} [DecidableEq N] (i : N) : A ⊕ N × L → witt_vector_over_Zp p :=
  Sum.elim 0 fun q => if q.1 = i then 1 else 0

def binary_tree_leftmost_leaf {A N L : Type} [DecidableEq A] [DecidableEq N] [DecidableEq L] (k : L → A) (c : L → ℕ)
    (t : L → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (i : N) (l : L) : A ⊕ N × L → witt_vector_over_Zp p :=
  Sum.elim (Pi.single (k l) ((p : witt_vector_over_Zp p) ^ c l * WittVector.teichmuller p (t l)))
      (Pi.single (i, l) 1)

section Frames

variable {A : Type} [DecidableEq A] {L : ℕ} (k : Fin (L + 1) → A) (c : Fin (L + 1) → ℕ)
  (t : Fin (L + 1) → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)

def base_matrix_construction (N : ℕ) : Matrix (Option (Fin (N + 1) × Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1))
    (witt_vector_over_Zp p) :=
  Matrix.of fun r => r.elim (Sum.elim (weighted_teichmuller_sum k c t) 0) fun q =>
    if q.2 = Fin.last L then indicator_pair_column q.1 else binary_tree_leftmost_leaf k c t q.1 q.2

def matrix_selector {N : ℕ} (i : Fin (N + 1)) (r : Option (Fin (L + 1))) :
    Option (Fin (N + 1) × Fin (L + 1)) :=
  r.elim (some (i, Fin.last L)) fun l => if l = Fin.last L then none else some (i, l)

omit [Fact p.Prime] [NeZero p] in
theorem row_index_embedding_injective {N : ℕ} (i : Fin (N + 1)) : Function.Injective (matrix_selector (L := L) i) := by
  rintro (_ | l) (_ | l') h
  · rfl
  · simp only [matrix_selector, Option.elim] at h
    split_ifs at h with h1
    simp_all
  · simp only [matrix_selector, Option.elim] at h
    split_ifs at h with h1
    simp_all
  · simp only [matrix_selector, Option.elim] at h
    split_ifs at h with h1 h2 <;> simp_all

def submatrix_with_last_row_special {N : ℕ} (i : Fin (N + 1)) :
    Matrix (Option (Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (witt_vector_over_Zp p) :=
  Matrix.of fun r => r.elim (indicator_pair_column i) fun l => if l =
      Fin.last L then Sum.elim (weighted_teichmuller_sum k c t) 0 else binary_tree_leftmost_leaf k c t i l

def submatrix_without_last_row_special {N : ℕ} (i : Fin (N + 1)) :
    Matrix (Option (Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (witt_vector_over_Zp p) :=
  Matrix.of fun r => r.elim (indicator_pair_column i) (binary_tree_leftmost_leaf k c t i)

def last_row_coefficient (r : Option (Fin (L + 1))) : witt_vector_over_Zp p :=
  r.elim 1 fun l => if l = Fin.last L then 0 else -1

omit [NeZero p] in
theorem submatrix_equals_block_submatrix {N : ℕ} (i : Fin (N + 1)) : submatrix_with_last_row_special k c t i =
    (base_matrix_construction k c t N).submatrix (matrix_selector i) id := by
  ext r x : 2
  rcases r with _ | l
  · simp [submatrix_with_last_row_special, base_matrix_construction, matrix_selector]
  · by_cases hl : l = Fin.last L <;> simp [submatrix_with_last_row_special, base_matrix_construction, matrix_selector, hl]

omit [NeZero p] in
theorem row_update_decomposition {N : ℕ} (i : Fin (N + 1)) : submatrix_without_last_row_special k c t i =
    (submatrix_with_last_row_special k c t i).updateRow (some (Fin.last L))
    (submatrix_with_last_row_special k c t i (some (Fin.last L)) +
      ∑ γ ∈ Finset.univ.erase (some (Fin.last L)),
          (last_row_coefficient γ : witt_vector_over_Zp p) • submatrix_with_last_row_special k c t i γ) := by
  rw [Finset.sum_erase _ (by simp [last_row_coefficient])]
  have kernel_nonzero : ∀ m : Fin L, Fin.last L ≠ m.castSucc := fun m => (Fin.castSucc_ne_last m).symm
  ext r x : 2
  rcases r with _ | l
  · simp [submatrix_without_last_row_special, submatrix_with_last_row_special, Matrix.updateRow_apply]
  · by_cases hl : l = Fin.last L
    · subst hl
      rcases x with a | ⟨i', l'⟩
      · simp [submatrix_without_last_row_special, submatrix_with_last_row_special, last_row_coefficient, binary_tree_leftmost_leaf, indicator_pair_column, weighted_teichmuller_sum, Fintype.sum_option,
            Finset.sum_apply,
          Fin.sum_univ_castSucc]
      · simp [submatrix_without_last_row_special, submatrix_with_last_row_special, last_row_coefficient, binary_tree_leftmost_leaf, indicator_pair_column, Fintype.sum_option, Finset.sum_apply,
          Fin.sum_univ_castSucc, Pi.single_apply]
        by_cases hi : i' = i
        · subst hi
          induction l' using Fin.lastCases with
          | last => simp [kernel_nonzero]
          | cast m => simp [Fin.castSucc_inj, Finset.filter_eq, Fin.castSucc_ne_last]
        · simp [hi]
    · simp [submatrix_without_last_row_special, submatrix_with_last_row_special, hl, Matrix.updateRow_apply]

omit [NeZero p] in
theorem block_matrix_unimodularity (N : ℕ) (hw : matrix_submodule_retraction (witt_vector_col_matrix (weighted_teichmuller_sum k c t))) :
    matrix_submodule_retraction (base_matrix_construction k c t N) := by
  have hw0 := LinearIndependent.ne_zero () hw
  unfold matrix_submodule_retraction
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ x, ∑ r, g r * (base_matrix_construction k c t N r x).coeff 0 = 0 := fun x => by
    simpa [Finset.sum_apply] using congrFun hg x
  have h_set_eq_singleton : ∀ i, g (some (i, Fin.last L)) = 0 := fun i => by
    have := ev (Sum.inr (i, Fin.last L))
    rw [Fintype.sum_eq_single (some (i, Fin.last L))] at this
    · simpa [base_matrix_construction, indicator_pair_column] using this
    · rintro (_ | ⟨i', l'⟩) hr
      · simp [base_matrix_construction]
      · by_cases hl : l' = Fin.last L
        · subst hl
          have hi : i' ≠ i := fun h => hr (h ▸ rfl)
          simp [base_matrix_construction, indicator_pair_column, Ne.symm hi]
        · simp [base_matrix_construction, binary_tree_leftmost_leaf, hl]
  have h_extra_12 : ∀ i (m : Fin L), g (some (i, m.castSucc)) = 0 := fun i m => by
    have := ev (Sum.inr (i, m.castSucc))
    rw [Fintype.sum_eq_single (some (i, m.castSucc))] at this
    · simpa [base_matrix_construction, binary_tree_leftmost_leaf, Fin.castSucc_ne_last] using this
    · rintro (_ | ⟨i', l'⟩) hr
      · simp [base_matrix_construction]
      · by_cases hl : l' = Fin.last L
        · subst hl
          by_cases hi : i' = i
          · subst hi
            simp [h_set_eq_singleton]
          · simp [base_matrix_construction, indicator_pair_column, Ne.symm hi]
        · have hq : (i, m.castSucc) ≠ (i', l') := fun h => hr (h ▸ rfl)
          simp [base_matrix_construction, binary_tree_leftmost_leaf, hl, Pi.single_eq_of_ne hq]
  have hsome : ∀ q, g (some q) = 0 := by
    rintro ⟨i, l⟩
    induction l using Fin.lastCases with
    | last => exact h_set_eq_singleton i
    | cast m => exact h_extra_12 i m
  have hnone : g none = 0 := by
    by_contra h
    refine hw0 (funext fun a => ?_)
    have := ev (Sum.inl a)
    simpa [Fintype.sum_option, hsome, base_matrix_construction, witt_vector_col_matrix, h] using this
  rintro (_ | q)
  · exact hnone
  · exact hsome q

def point_mass_vector (N : ℕ) (i : Fin (N + 1)) : Option (Fin (N + 1) × Fin (L + 1)) → ℝ≥0 :=
  fun r => r.elim 1 fun q => if q.1 = i then 1 else 0

def uniform_weight_function (N : ℕ) : Option (Fin (N + 1) × Fin (L + 1)) → ℝ≥0 :=
  fun r => r.elim 1 fun _ => ((N + 1 : ℕ) : ℝ≥0)⁻¹

omit [Fact p.Prime] [NeZero p] in
theorem point_mass_average_equals_uniform (N : ℕ) (j : Fin n) :
    ∑ i, indicator_weight_function_indicator_matrix_construction j (((N + 1 : ℕ) : ℝ≥0)⁻¹ • point_mass_vector (L := L) N i) = indicator_weight_function_indicator_matrix_construction j (uniform_weight_function N) := by
  funext ⟨r, j'⟩
  simp only [indicator_weight_function_indicator_matrix_construction, Finset.sum_apply]
  by_cases h : j' = j
  · rcases r with _ | ⟨i', l⟩
    · simp [h, point_mass_vector, uniform_weight_function]
    · simp [h, point_mass_vector, uniform_weight_function]
  · simp [h]

variable {ζ : greedy_basis_inductive W n} {ξ : morphism_family_type W n} {κ : ℝ}

theorem coefficient_extraction_compatibility (hξ : good_morphism_structure ζ ξ κ) [Fintype A] (Z : A → product_finite_type → ZMod (p ^ n)) {N : ℕ}
    (V : Fin (N + 1) × Fin (L + 1) → product_finite_type → ZMod (p ^ n)) (j : Fin n)
    (hU : uniform_random_variable fun ω α => Sum.elim Z V α ω)
    (hw : matrix_submodule_retraction (witt_vector_col_matrix (weighted_teichmuller_sum k c t))) (i : Fin (N + 1)) :
    mixed_indexed_bilinear_form ξ Z V k c t j i = ξ (Sum.elim Z V) (base_matrix_construction k c t N) (indicator_weight_function_indicator_matrix_construction j (point_mass_vector N i)) := by
  have hB := block_matrix_unimodularity k c t N hw
  have hF : matrix_submodule_retraction (submatrix_with_last_row_special k c t i) := by
    rw [submatrix_equals_block_submatrix]
    exact hB.comp _ (row_index_embedding_injective i)
  obtain ⟨hG, const_fn_bound⟩ := row_update_preserves_xi_value hξ (Sum.elim Z V) (submatrix_with_last_row_special k c t i) (indicator_weight_function_indicator_matrix_construction j 1)
      (some (Fin.last L)) last_row_coefficient
    hU hF (fun _ _ => by simp [indicator_weight_function_indicator_matrix_construction]) (Finset.univ.erase (some (Fin.last L)))
        (Finset.notMem_erase _ _)
  rw [← row_update_decomposition] at hG const_fn_bound
  have height_bound_bilinear : (fun l => ξ (Sum.elim Z V) (witt_vector_col_matrix (binary_tree_leftmost_leaf k c t i l)) (Pi.single ((), j) 1)) =
      fun l => ξ (Sum.elim Z V) (submatrix_without_last_row_special k c t i) (indicator_weight_function_indicator_matrix_construction j (Pi.single (some l) 1)) :=
    funext fun l => (xi_single_row_reduction hξ _ _ hU hG j (some l) (v := binary_tree_leftmost_leaf k c t i l) rfl).symm
  change ξ (Sum.elim Z V) (witt_vector_col_matrix (indicator_pair_column i)) (Pi.single ((), j) 1) ⊞₂
    probabilistic_independence_bounds.box_finset_sum Finset.univ (fun l =>
        ξ (Sum.elim Z V) (witt_vector_col_matrix (binary_tree_leftmost_leaf k c t i l)) (Pi.single ((), j) 1)) = _
  rw [height_bound_bilinear, ← xi_single_row_reduction hξ _ _ hU hG j none (v := indicator_pair_column i) rfl, xi_additive_over_finset hξ _ _ hU hG,
      ← hξ.add _ _ _ _ hU hG]
  have hsum : indicator_weight_function_indicator_matrix_construction j (Pi.single none 1) + ∑ l, indicator_weight_function_indicator_matrix_construction j (Pi.single (some l) 1) =
      indicator_weight_function_indicator_matrix_construction j (1 : Option (Fin (L + 1)) → ℝ≥0) := by
    funext ⟨r, j'⟩
    simp only [indicator_weight_function_indicator_matrix_construction, Pi.add_apply, Finset.sum_apply]
    by_cases h : j' = j
    · rcases r with _ | l <;> simp [h, Pi.single_apply]
    · simp [h]
  rw [hsum, const_fn_bound, hξ.sub _ (base_matrix_construction k c t N) ⟨matrix_selector i, row_index_embedding_injective i⟩ _ hU hB ?_]
  · congr 1
    · exact submatrix_equals_block_submatrix k c t i
    funext ⟨r, j'⟩
    show indicator_weight_function_indicator_matrix_construction j 1 (r, j') = indicator_weight_function_indicator_matrix_construction j (point_mass_vector N i) (matrix_selector i r, j')
    by_cases h : j' = j
    · rcases r with _ | l
      · simp [indicator_weight_function_indicator_matrix_construction, point_mass_vector, matrix_selector, h]
      · by_cases hl : l = Fin.last L <;> simp [indicator_weight_function_indicator_matrix_construction, point_mass_vector, matrix_selector, h, hl]
    · simp [indicator_weight_function_indicator_matrix_construction, h]
  · rintro ⟨r, j'⟩ hr
    rcases r with _ | ⟨i', l⟩
    · exact absurd ⟨some (Fin.last L), by simp [matrix_selector]⟩ hr
    · by_cases hi : i' = i
      · subst hi
        by_cases hl : l = Fin.last L
        · exact absurd ⟨none, by simp [matrix_selector, hl]⟩ hr
        · exact absurd ⟨some l, by simp [matrix_selector, hl]⟩ hr
      · simp [indicator_weight_function_indicator_matrix_construction, point_mass_vector, hi]

end Frames

end indicator_matrix_construction

open indicator_matrix_construction in
theorem approximation_error_bound_witt_vector_fundamentals_4 : indicator_matrix_construction := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z N L V k c t j hU hw
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := by
    rcases L with _ | L
    · exact absurd (funext fun a => by simp [witt_vector_col_matrix, weighted_teichmuller_sum]) (LinearIndependent.ne_zero () hw)
    · exact ⟨L, rfl⟩
  have hB := block_matrix_unimodularity k c t N hw
  have h_sum_elim_eq : (fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • mixed_indexed_bilinear_form ξ Z V k c t j i) =
      fun i => ξ (Sum.elim Z V) (base_matrix_construction k c t N) (indicator_weight_function_indicator_matrix_construction j (((N + 1 : ℕ) : ℝ≥0)⁻¹ • point_mass_vector N i)) :=
    funext fun i => by rw [coefficient_extraction_compatibility k c t hξ Z V j hU hw i, indicator_weight_smul_compat, hξ.smul _ _ _ _ hU hB]
  rw [h_sum_elim_eq, xi_additive_over_finset hξ _ _ hU hB, point_mass_average_equals_uniform,
    (xi_invariance_under_sum_elim hξ Z V _ _ hU hw).trans (xi_single_row_reduction hξ _ _ hU hB j none
        (v := Sum.elim (weighted_teichmuller_sum k c t) 0) rfl).symm,
    dist_sq_formula_geodesic_square_embedding, ← dist_self_eq_norm_sq, ← dist_self_eq_norm_sq, hξ.gram _ _ _ _ hU hB, hξ.gram _ _ _ _ hU hB,
        hξ.gram _ _ _ _ hU hB,
    double_sum_indicator_kernel, double_sum_indicator_kernel, double_sum_indicator_kernel]
  apply le_of_eq
  simp [Fintype.sum_option, uniform_weight_function, Pi.single_apply]
  field_simp
  ring

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
