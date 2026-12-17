import Proofs.witt_vector_approximation

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace indicator_matrix_construction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def indicator_pair_fn {ρ : Type} (j : Fin n) (c : ρ → ℝ≥0) : ρ × Fin n → ℝ≥0 := fun q => if q.2 = j then c q.1 else 0

theorem indicator_pair_smul {ρ : Type} (j : Fin n) (t : ℝ≥0) (c : ρ → ℝ≥0) : indicator_pair_fn j (t • c) = t • indicator_pair_fn j c := by
  funext q
  simp only [indicator_pair_fn, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem double_sum_indicator_kernel {ρ : Type} [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (j : Fin n) (c d : ρ → ℝ≥0) :
    ∑ x, ∑ y, (indicator_pair_fn j c x : ℝ) * measure_minkowski_constructions.inner_product_of_Z_up ρ n κ x y * indicator_pair_fn j d y =
      ((j : ℕ) + 1) * κ * ∑ r, (c r : ℝ) * d r := by
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single j (fun j' _ h => by simp [indicator_pair_fn, h]) (by simp), Fintype.sum_prod_type,
    Finset.sum_eq_single r (fun r' _ h => by simp [measure_minkowski_constructions.inner_product_of_Z_up, Ne.symm h]) (by simp),
    Finset.sum_eq_single j (fun j' _ h => by simp [indicator_pair_fn, h]) (by simp)]
  simp [indicator_pair_fn, measure_minkowski_constructions.inner_product_of_Z_up]
  ring

omit [Fact p.Prime] in
theorem unif_from_component {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (Z : A → saturation_set → ZMod (p ^ n)) (V : B → saturation_set → ZMod (p ^ n))
    (hU : proper_analytic_action_data fun ω α => Sum.elim Z V α ω) : proper_analytic_action_data fun ω α => Z α ω := by
  let f : (A ⊕ B → ZMod (p ^ n)) →+ (A → ZMod (p ^ n)) :=
    { toFun := fun g a => g (Sum.inl a), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact hU.comp (probabilistic_independence_bounds.surjective_add_hom_is_measurable f fun g => ⟨Sum.elim g 0, rfl⟩)

omit [NeZero p] in
theorem row_update_preserves_condition {A σ : Type} [Fintype σ] [DecidableEq σ] {w : Matrix σ A (witt_vector_over_Zp p)} {α γ : σ}
    (hαγ : α ≠ γ) (s : witt_vector_over_Zp p) (hw : matrix_factorization_of_submodule w) : matrix_factorization_of_submodule (w.updateRow α (w α + s • w γ)) := by
  rw [matrix_factorization_of_submodule, Fintype.linearIndependent_iff] at hw ⊢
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
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.single_apply,
      ite_mul, zero_mul]
    ring)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using key α
  intro x
  by_cases hx : x = γ
  · subst hx
    simpa [hα] using key x
  · simpa [Pi.single_apply, hx] using key x

variable {ζ : greedy_basis_inductive W n} {ξ : encoding_function_type W n} {κ : ℝ}

theorem xi_zero_at_zero (hξ : encoding_properties ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Z : A → saturation_set → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) (hU : proper_analytic_action_data fun ω α => Z α ω) (hw : matrix_factorization_of_submodule w) :
    ξ Z w 0 = 0 := by
  simpa using hξ.smul Z w 0 0 hU hw

theorem xi_additive (hξ : encoding_properties ζ ξ κ) {A σ ι : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Z : A → saturation_set → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) (hU : proper_analytic_action_data fun ω α => Z α ω) (hw : matrix_factorization_of_submodule w)
    (s : Finset ι) (g : ι → σ × Fin n → ℝ≥0) :
    probabilistic_independence_bounds.span_of_finset_pairwise s (fun x => ξ Z w (g x)) = ξ Z w (∑ x ∈ s, g x) := by
  have key : ∀ l : List ι, (l.map fun x => ξ Z w (g x)).foldr (· ⊞₂ ·) 0 = ξ Z w (l.map g).sum := by
    intro l
    induction l with
    | nil => exact (xi_zero_at_zero hξ Z w hU hw).symm
    | cons x l ih => rw [List.map_cons, List.foldr_cons, ih, List.map_cons, List.sum_cons, hξ.add Z w _ _ hU hw]
  rw [probabilistic_independence_bounds.span_of_finset_pairwise, key, Finset.sum_map_toList]

theorem xi_single_coord_reduction (hξ : encoding_properties ζ ξ κ) {A ρ : Type} [Fintype A] [DecidableEq A] [Fintype ρ] [DecidableEq ρ]
    (Z : A → saturation_set → ZMod (p ^ n)) (M : Matrix ρ A (witt_vector_over_Zp p)) (hU : proper_analytic_action_data fun ω α => Z α ω) (hM : matrix_factorization_of_submodule M) (j : Fin n)
    (r : ρ) {v : A → witt_vector_over_Zp p} (boolean_component_weight : M r = v) :
    ξ Z M (indicator_pair_fn j (Pi.single r 1)) = ξ Z (witt_vector_col_matrix v) (Pi.single ((), j) 1) := by
  rw [hξ.sub Z M ⟨fun _ : Unit => r, fun _ _ _ => rfl⟩ _ hU hM ?_]
  · subst boolean_component_weight
    congr 1
    funext q
    obtain ⟨⟨⟩, j'⟩ := q
    show indicator_pair_fn j (Pi.single r 1) (r, j') = (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) ((), j')
    simp [indicator_pair_fn, Pi.single_apply]
  · rintro ⟨r', j'⟩ hr
    have : r' ≠ r := fun h => hr ⟨(), h.symm⟩
    simp [indicator_pair_fn, this]

theorem xi_sum_elim_extension (hξ : encoding_properties ζ ξ κ) {A B σ : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype σ] (Z : A → saturation_set → ZMod (p ^ n)) (V : B → saturation_set → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p))
    (a : σ × Fin n → ℝ≥0) (hU : proper_analytic_action_data fun ω α => Sum.elim Z V α ω) (hw : matrix_factorization_of_submodule w) :
    ξ Z w a = ξ (Sum.elim Z V) (Matrix.of fun s => Sum.elim (w s) 0) a := by
  let P : Matrix A (A ⊕ B) ℤ := Matrix.of fun α β => if β = Sum.inl α then 1 else 0
  have e : ∀ α ω, ∑ β, (P α β : ZMod (p ^ n)) * Sum.elim Z V β ω = Z α ω := fun α ω => by
    simp [P]
  have h := hξ.pull (Sum.elim Z V) P w a hU (by simp only [e]; exact unif_from_component Z V hU) hw
  simp only [e] at h
  rw [h]
  congr 1
  ext s β
  cases β <;> simp [P, Matrix.mul_apply]

theorem xi_row_update_invariance (hξ : encoding_properties ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → saturation_set → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) (a : σ × Fin n → ℝ≥0) (α : σ) (χ : σ → witt_vector_over_Zp p)
    (hU : proper_analytic_action_data fun ω α => Z α ω) (hw : matrix_factorization_of_submodule w)
    (h_pos_zero_two : ∀ γ m, tag_of (fun j => a (α, j)) m ≤ tag_of (fun j => a (γ, j)) m) (s : Finset σ) (hs : α ∉ s) :
    matrix_factorization_of_submodule (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) ∧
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
    refine ⟨?_, (hξ.apply_equiv_x Z _ a α γ 0 (χ γ) kernel_nonzero hU hf fun m => by simpa using h_pos_zero_two γ m).trans he⟩
    simpa using row_update_preserves_condition kernel_nonzero (χ γ) hf


def indicator_pair_column {A N L : Type} [DecidableEq N] (i : N) : A ⊕ N × L → witt_vector_over_Zp p :=
  Sum.elim 0 fun q => if q.1 = i then 1 else 0

def orbit_set_def {A N L : Type} [DecidableEq A] [DecidableEq N] [DecidableEq L] (k : L → A) (c : L → ℕ) (t : L → positive_valuation_set p)
    (i : N) (l : L) : A ⊕ N × L → witt_vector_over_Zp p :=
  Sum.elim (Pi.single (k l) ((p : witt_vector_over_Zp p) ^ c l * WittVector.teichmuller p (t l))) (Pi.single (i, l) 1)

section Frames

variable {A : Type} [DecidableEq A] {L : ℕ} (k : Fin (L + 1) → A) (c : Fin (L + 1) → ℕ) (t : Fin (L + 1) → positive_valuation_set p)

def base_matrix_construction (N : ℕ) : Matrix (Option (Fin (N + 1) × Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (witt_vector_over_Zp p) :=
  Matrix.of fun r => r.elim (Sum.elim (witt_teichmuller_sum_witt_vector_fundamentals k c t) 0) fun q =>
    if q.2 = Fin.last L then indicator_pair_column q.1 else orbit_set_def k c t q.1 q.2

def one_point_case_split_teichmuller_lift_aggregation {N : ℕ} (i : Fin (N + 1)) (r : Option (Fin (L + 1))) : Option (Fin (N + 1) × Fin (L + 1)) :=
  r.elim (some (i, Fin.last L)) fun l => if l = Fin.last L then none else some (i, l)

omit [Fact p.Prime] [NeZero p] in
theorem row_index_embedding_injective {N : ℕ} (i : Fin (N + 1)) : Function.Injective (one_point_case_split_teichmuller_lift_aggregation (L := L) i) := by
  rintro (_ | l) (_ | l') h
  · rfl
  · simp only [one_point_case_split_teichmuller_lift_aggregation, Option.elim] at h
    split_ifs at h with h1
    simp_all
  · simp only [one_point_case_split_teichmuller_lift_aggregation, Option.elim] at h
    split_ifs at h with h1
    simp_all
  · simp only [one_point_case_split_teichmuller_lift_aggregation, Option.elim] at h
    split_ifs at h with h1 h2 <;> simp_all

def submatrix_with_last_row {N : ℕ} (i : Fin (N + 1)) : Matrix (Option (Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (witt_vector_over_Zp p) :=
  Matrix.of fun r => r.elim (indicator_pair_column i) fun l => if l = Fin.last L then Sum.elim (witt_teichmuller_sum_witt_vector_fundamentals k c t) 0 else orbit_set_def k c t i l

def submatrix_simplified {N : ℕ} (i : Fin (N + 1)) : Matrix (Option (Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (witt_vector_over_Zp p) :=
  Matrix.of fun r => r.elim (indicator_pair_column i) (orbit_set_def k c t i)

def row_coefficient (r : Option (Fin (L + 1))) : witt_vector_over_Zp p := r.elim 1 fun l => if l = Fin.last L then 0 else -1

omit [NeZero p] in
theorem submatrix_equals_submatrix_of_embedding {N : ℕ} (i : Fin (N + 1)) : submatrix_with_last_row k c t i = (base_matrix_construction k c t N).submatrix (one_point_case_split_teichmuller_lift_aggregation i) id := by
  ext r x : 2
  rcases r with _ | l
  · simp [submatrix_with_last_row, base_matrix_construction, one_point_case_split_teichmuller_lift_aggregation]
  · by_cases hl : l = Fin.last L <;> simp [submatrix_with_last_row, base_matrix_construction, one_point_case_split_teichmuller_lift_aggregation, hl]

omit [NeZero p] in
theorem row_update_formula {N : ℕ} (i : Fin (N + 1)) : submatrix_simplified k c t i = (submatrix_with_last_row k c t i).updateRow (some (Fin.last L))
    (submatrix_with_last_row k c t i (some (Fin.last L)) +
      ∑ γ ∈ Finset.univ.erase (some (Fin.last L)), (row_coefficient γ : witt_vector_over_Zp p) • submatrix_with_last_row k c t i γ) := by
  rw [Finset.sum_erase _ (by simp [row_coefficient])]
  have kernel_nonzero : ∀ m : Fin L, Fin.last L ≠ m.castSucc := fun m => (Fin.castSucc_ne_last m).symm
  ext r x : 2
  rcases r with _ | l
  · simp [submatrix_simplified, submatrix_with_last_row, Matrix.updateRow_apply]
  · by_cases hl : l = Fin.last L
    · subst hl
      rcases x with a | ⟨i', l'⟩
      · simp [submatrix_simplified, submatrix_with_last_row, row_coefficient, orbit_set_def, indicator_pair_column, witt_teichmuller_sum_witt_vector_fundamentals, Fintype.sum_option, Finset.sum_apply,
          Fin.sum_univ_castSucc]
      · simp [submatrix_simplified, submatrix_with_last_row, row_coefficient, orbit_set_def, indicator_pair_column, Fintype.sum_option, Finset.sum_apply,
          Fin.sum_univ_castSucc, Pi.single_apply]
        by_cases hi : i' = i
        · subst hi
          induction l' using Fin.lastCases with
          | last => simp [kernel_nonzero]
          | cast m => simp [Fin.castSucc_inj, Finset.filter_eq, Fin.castSucc_ne_last]
        · simp [hi]
    · simp [submatrix_simplified, submatrix_with_last_row, hl, Matrix.updateRow_apply]

omit [NeZero p] in
theorem big_matrix_invertible (N : ℕ) (hw : matrix_factorization_of_submodule (witt_vector_col_matrix (witt_teichmuller_sum_witt_vector_fundamentals k c t))) : matrix_factorization_of_submodule (base_matrix_construction k c t N) := by
  have hw0 := LinearIndependent.ne_zero () hw
  unfold matrix_factorization_of_submodule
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
        · simp [base_matrix_construction, orbit_set_def, hl]
  have h_extra_37 : ∀ i (m : Fin L), g (some (i, m.castSucc)) = 0 := fun i m => by
    have := ev (Sum.inr (i, m.castSucc))
    rw [Fintype.sum_eq_single (some (i, m.castSucc))] at this
    · simpa [base_matrix_construction, orbit_set_def, Fin.castSucc_ne_last] using this
    · rintro (_ | ⟨i', l'⟩) hr
      · simp [base_matrix_construction]
      · by_cases hl : l' = Fin.last L
        · subst hl
          by_cases hi : i' = i
          · subst hi
            simp [h_set_eq_singleton]
          · simp [base_matrix_construction, indicator_pair_column, Ne.symm hi]
        · have hq : (i, m.castSucc) ≠ (i', l') := fun h => hr (h ▸ rfl)
          simp [base_matrix_construction, orbit_set_def, hl, Pi.single_eq_of_ne hq]
  have hsome : ∀ q, g (some q) = 0 := by
    rintro ⟨i, l⟩
    induction l using Fin.lastCases with
    | last => exact h_set_eq_singleton i
    | cast m => exact h_extra_37 i m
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

def uniform_vector (N : ℕ) : Option (Fin (N + 1) × Fin (L + 1)) → ℝ≥0 := fun r => r.elim 1 fun _ => ((N + 1 : ℕ) : ℝ≥0)⁻¹

omit [Fact p.Prime] [NeZero p] in
theorem point_mass_average_equals_uniform (N : ℕ) (j : Fin n) :
    ∑ i, indicator_pair_fn j (((N + 1 : ℕ) : ℝ≥0)⁻¹ • point_mass_vector (L := L) N i) = indicator_pair_fn j (uniform_vector N) := by
  funext ⟨r, j'⟩
  simp only [indicator_pair_fn, Finset.sum_apply]
  by_cases h : j' = j
  · rcases r with _ | ⟨i', l⟩
    · simp [h, point_mass_vector, uniform_vector]
    · simp [h, point_mass_vector, uniform_vector]
  · simp [h]

variable {ζ : greedy_basis_inductive W n} {ξ : encoding_function_type W n} {κ : ℝ}

theorem expectation_identity (hξ : encoding_properties ζ ξ κ) [Fintype A] (Z : A → saturation_set → ZMod (p ^ n)) {N : ℕ}
    (V : Fin (N + 1) × Fin (L + 1) → saturation_set → ZMod (p ^ n)) (j : Fin n) (hU : proper_analytic_action_data fun ω α => Sum.elim Z V α ω)
    (hw : matrix_factorization_of_submodule (witt_vector_col_matrix (witt_teichmuller_sum_witt_vector_fundamentals k c t))) (i : Fin (N + 1)) :
    multivariate_witt_vector_approximation ξ Z V k c t j i = ξ (Sum.elim Z V) (base_matrix_construction k c t N) (indicator_pair_fn j (point_mass_vector N i)) := by
  have hB := big_matrix_invertible k c t N hw
  have hF : matrix_factorization_of_submodule (submatrix_with_last_row k c t i) := by
    rw [submatrix_equals_submatrix_of_embedding]
    exact hB.comp _ (row_index_embedding_injective i)
  obtain ⟨hG, const_fn_bound⟩ := xi_row_update_invariance hξ (Sum.elim Z V) (submatrix_with_last_row k c t i) (indicator_pair_fn j 1) (some (Fin.last L)) row_coefficient
    hU hF (fun _ _ => by simp [indicator_pair_fn]) (Finset.univ.erase (some (Fin.last L))) (Finset.notMem_erase _ _)
  rw [← row_update_formula] at hG const_fn_bound
  have height_bound_bilinear : (fun l => ξ (Sum.elim Z V) (witt_vector_col_matrix (orbit_set_def k c t i l)) (Pi.single ((), j) 1)) =
      fun l => ξ (Sum.elim Z V) (submatrix_simplified k c t i) (indicator_pair_fn j (Pi.single (some l) 1)) :=
    funext fun l => (xi_single_coord_reduction hξ _ _ hU hG j (some l) (v := orbit_set_def k c t i l) rfl).symm
  change ξ (Sum.elim Z V) (witt_vector_col_matrix (indicator_pair_column i)) (Pi.single ((), j) 1) ⊞₂
    probabilistic_independence_bounds.span_of_finset_pairwise Finset.univ (fun l => ξ (Sum.elim Z V) (witt_vector_col_matrix (orbit_set_def k c t i l)) (Pi.single ((), j) 1)) = _
  rw [height_bound_bilinear, ← xi_single_coord_reduction hξ _ _ hU hG j none (v := indicator_pair_column i) rfl, xi_additive hξ _ _ hU hG, ← hξ.add _ _ _ _ hU hG]
  have hsum : indicator_pair_fn j (Pi.single none 1) + ∑ l, indicator_pair_fn j (Pi.single (some l) 1) =
      indicator_pair_fn j (1 : Option (Fin (L + 1)) → ℝ≥0) := by
    funext ⟨r, j'⟩
    simp only [indicator_pair_fn, Pi.add_apply, Finset.sum_apply]
    by_cases h : j' = j
    · rcases r with _ | l <;> simp [h, Pi.single_apply]
    · simp [h]
  rw [hsum, const_fn_bound, hξ.sub _ (base_matrix_construction k c t N) ⟨one_point_case_split_teichmuller_lift_aggregation i, row_index_embedding_injective i⟩ _ hU hB ?_]
  · congr 1
    · exact submatrix_equals_submatrix_of_embedding k c t i
    funext ⟨r, j'⟩
    show indicator_pair_fn j 1 (r, j') = indicator_pair_fn j (point_mass_vector N i) (one_point_case_split_teichmuller_lift_aggregation i r, j')
    by_cases h : j' = j
    · rcases r with _ | l
      · simp [indicator_pair_fn, point_mass_vector, one_point_case_split_teichmuller_lift_aggregation, h]
      · by_cases hl : l = Fin.last L <;> simp [indicator_pair_fn, point_mass_vector, one_point_case_split_teichmuller_lift_aggregation, h, hl]
    · simp [indicator_pair_fn, h]
  · rintro ⟨r, j'⟩ hr
    rcases r with _ | ⟨i', l⟩
    · exact absurd ⟨some (Fin.last L), by simp [one_point_case_split_teichmuller_lift_aggregation]⟩ hr
    · by_cases hi : i' = i
      · subst hi
        by_cases hl : l = Fin.last L
        · exact absurd ⟨none, by simp [one_point_case_split_teichmuller_lift_aggregation, hl]⟩ hr
        · exact absurd ⟨some l, by simp [one_point_case_split_teichmuller_lift_aggregation, hl]⟩ hr
      · simp [indicator_pair_fn, point_mass_vector, hi]

end Frames

end indicator_matrix_construction

open indicator_matrix_construction in
theorem approximation_error_bound_restated : indicator_matrix_construction := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z N L V k c t j hU hw
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := by
    rcases L with _ | L
    · exact absurd (funext fun a => by simp [witt_vector_col_matrix, witt_teichmuller_sum_witt_vector_fundamentals]) (LinearIndependent.ne_zero () hw)
    · exact ⟨L, rfl⟩
  have hB := big_matrix_invertible k c t N hw
  have h_sum_elim_eq : (fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • multivariate_witt_vector_approximation ξ Z V k c t j i) =
      fun i => ξ (Sum.elim Z V) (base_matrix_construction k c t N) (indicator_pair_fn j (((N + 1 : ℕ) : ℝ≥0)⁻¹ • point_mass_vector N i)) :=
    funext fun i => by rw [expectation_identity k c t hξ Z V j hU hw i, indicator_pair_smul, hξ.smul _ _ _ _ hU hB]
  rw [h_sum_elim_eq, xi_additive hξ _ _ hU hB, point_mass_average_equals_uniform,
    (xi_sum_elim_extension hξ Z V _ _ hU hw).trans (xi_single_coord_reduction hξ _ _ hU hB j none (v := Sum.elim (witt_teichmuller_sum_witt_vector_fundamentals k c t) 0) rfl).symm,
    dist_sq_expansion_normed_cone_structure, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, hξ.gram _ _ _ _ hU hB, hξ.gram _ _ _ _ hU hB, hξ.gram _ _ _ _ hU hB,
    double_sum_indicator_kernel, double_sum_indicator_kernel, double_sum_indicator_kernel]
  apply le_of_eq
  simp [Fintype.sum_option, uniform_vector, Pi.single_apply]
  field_simp
  ring

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
