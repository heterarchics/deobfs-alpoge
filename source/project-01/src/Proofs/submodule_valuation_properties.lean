module

public import Proofs.norm_entropy_fiber_nonempty
public import Proofs.lattice_hom_norm_duality
public import Proofs.matrix_bundle_homomorphism
public import Proofs.modular_law_relations
public import Proofs.submodule_pow_relations

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_valuation_approximation
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

section lattice
variable (M : distance_structure_entropy_decomposition_determinant.{0} ℚ) {σ : Type} [Fintype σ] (K : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub σ)

def submodule_rel_value (X : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub σ) : ℝ := (M.rel X K).toReal

variable {M K} {T X Y : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub σ}

theorem submodule_rel_value_monotone (h : X ≤ Y) (hY : M.rel Y K ≠ ∞) : submodule_rel_value M K X ≤ submodule_rel_value M K Y :=
  ENNReal.toReal_mono hY (M.rel_mono_left_modular_lattice_metric_2 h K)

theorem submodule_rel_value_modular (hT : M.rel T K ≠ ∞) (hX : K ≤ X) (hY : K ≤ Y) (hX' : X ≤ T) (hY' : Y ≤ T) :
    submodule_rel_value M K (X ⊓ Y) = submodule_rel_value M K X + submodule_rel_value M K Y - submodule_rel_value M K (X ⊔ Y) := by
  have fin {Z : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub σ} (h : Z ≤ T) : M.rel Z K ≠ ∞ := ne_top_of_le_ne_top hT (M.rel_mono_left_modular_lattice_metric_2 h K)
  have h := congrArg ENNReal.toReal (M.rel_modular_law_pair hX hY)
  rw [sup_idem, inf_idem, ENNReal.toReal_add (fin hX') (fin hY'),
    ENNReal.toReal_add (fin (sup_le hX' hY')) (fin (inf_le_left.trans hX'))] at h
  simp only [submodule_rel_value]
  linarith

theorem submodule_rel_value_submodular_ineq {a b c d : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub σ} (ha : K ≤ a) (hb : K ≤ b) (hc : K ≤ c) (hd : K ≤ d)
    (hT : M.rel ((a ⊔ b) ⊔ (c ⊔ d)) K ≠ ∞) :
    submodule_rel_value M K (a ⊓ c) + submodule_rel_value M K (b ⊓ d) - submodule_rel_value M K ((a ⊔ b) ⊓ (c ⊔ d)) ≤ submodule_rel_value M K (a ⊓ d) := by
  have fin {Z : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub σ} (h : Z ≤ a ⊔ b) : M.rel Z K ≠ ∞ :=
    ne_top_of_le_ne_top hT (M.rel_mono_left_modular_lattice_metric_2 (h.trans le_sup_left) K)
  have val_add_lattice := submodule_rel_value_modular (fin le_rfl) (le_inf ha hc) (le_inf hb hd) (inf_le_left.trans le_sup_left)
    (inf_le_left.trans le_sup_right)
  have meet : submodule_rel_value M K ((a ⊓ c) ⊓ (b ⊓ d)) ≤ submodule_rel_value M K (a ⊓ d) :=
    submodule_rel_value_monotone (inf_le_inf inf_le_left inf_le_right) (fin (inf_le_left.trans le_sup_left))
  have join : submodule_rel_value M K ((a ⊓ c) ⊔ (b ⊓ d)) ≤ submodule_rel_value M K ((a ⊔ b) ⊓ (c ⊔ d)) :=
    submodule_rel_value_monotone (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right))
      (fin inf_le_left)
  linarith
end lattice

section sup_map_matrix
variable {M : matroid_structure_entropy_decomposition_determinant_2.{0} ℚ} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem column_valuation_le_matrix_valuation (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : mod_index (fun m => q m i) (U i) ≤ sup_map_matrix q U :=
  le_sup (f := fun i => mod_index (fun m => q m i) (U i)) (mem_univ i)

theorem valuation_le_pow_mixed_sub_approximation_convergence (v : σ → ℚ) (U : M.Sub Unit) : mod_index v U ≤ pow σ U := by
  simpa only [sub_pow_unit_eq_id, mod_index] using sub_pow_map_le (Matrix.of fun i (_ : Unit) => v i) U

theorem identity_matrix_kernel_eq_pow [DecidableEq σ] (K : M.Sub Unit) : row_at_label (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  rw [submodule_unit_pow_eq_inf_map, row_at_label]
  congr 1
  funext k
  congr 1
  funext _ m
  simp [if_then_pick, Matrix.one_apply, eq_comm]

theorem id_eq_id_x [DecidableEq σ] (U : M.Sub Unit) : sup_map_matrix (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U :=
  (valuation_matrix_order.id_eq_id_x _).trans (identity_matrix_kernel_eq_pow U)
end sup_map_matrix

section span
variable {C R : Type} [Preorder C] [Preorder R] {r : norm_structure_indexed_norm_entropy_fiber C R} (ρ : relation_data_indexed_norm_entropy_fiber r) (k : R)
  {ι ι' σ : Type} [Fintype ι] [Fintype ι'] [Fintype σ]

def matrix_image (a : ι → C) (v : Matrix σ ι ℚ) : ρ.Sub σ := sup_map_matrix v (ρ.U ∘ a) ⊔ pow σ (ρ.K k)

theorem submodule_join_bound_ge_pow (a : ι → C) (v : Matrix σ ι ℚ) : pow σ (ρ.K k) ≤ matrix_image ρ k a v := le_sup_right

theorem column_span_le_sup (a : ι → C) (v : Matrix σ ι ℚ) (i : ι) : mod_index (fun m => v m i) (ρ.U (a i)) ≤ matrix_image ρ k a v :=
  (column_valuation_le_matrix_valuation v (ρ.U ∘ a) i).trans le_sup_left

theorem sup_column_spans_le {a : ι → C} {v : Matrix σ ι ℚ} {T : ρ.Sub σ} (hK : pow σ (ρ.K k) ≤ T)
    (h : ∀ i, mod_index (fun m => v m i) (ρ.U (a i)) ≤ T) : matrix_image ρ k a v ≤ T :=
  sup_le (Finset.sup_le fun i _ => h i) hK

theorem submodule_join_bound_rel_eq_N (a : ι → C) (v : Matrix σ ι ℚ) :
    ρ.M.rel (matrix_image ρ k a v) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a v := by
  classical
  have h := ρ.rel_eq a (fun _ : σ => k) 1 v
  rw [Matrix.one_mul] at h
  rw [matrix_image, ρ.M.rel_sup_right, ← identity_matrix_kernel_eq_pow]
  exact h

theorem submodule_join_bound_rel_finite (a : ι → C) (v : Matrix σ ι ℚ) : ρ.M.rel (matrix_image ρ k a v) (pow σ (ρ.K k)) ≠ ∞ := by
  rw [submodule_join_bound_rel_eq_N]
  exact ENNReal.coe_ne_top

theorem submodule_join_bound_rel_value_eq_N (a : ι → C) (v : Matrix σ ι ℚ) :
    submodule_rel_value ρ.M.todistance_structure_entropy_decomposition_determinant (pow σ (ρ.K k)) (matrix_image ρ k a v) = r.N (fun _ : σ => k) a v :=
  congrArg ENNReal.toReal (submodule_join_bound_rel_eq_N ρ k a v)

theorem from_cols_decomp (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    matrix_image ρ k (Sum.elim a a') (Matrix.fromCols v v') = matrix_image ρ k a v ⊔ matrix_image ρ k a' v' := by
  rw [matrix_image, Sum.comp_elim, valuation_matrix_order.fromCols_sup, sup_sup_distrib_right]
  rfl

theorem inclusion_exclusion (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    submodule_rel_value ρ.M.todistance_structure_entropy_decomposition_determinant (pow σ (ρ.K k)) (matrix_image ρ k a v ⊓ matrix_image ρ k a' v') =
      r.N (fun _ : σ => k) a v + r.N (fun _ : σ => k) a' v' -
        r.N (fun _ : σ => k) (Sum.elim a a') (Matrix.fromCols v v') := by
  have hT := submodule_join_bound_rel_finite ρ k (Sum.elim a a') (Matrix.fromCols v v')
  rw [from_cols_decomp] at hT
  rw [submodule_rel_value_modular hT (submodule_join_bound_ge_pow ..) (submodule_join_bound_ge_pow ..) le_sup_left le_sup_right, ← from_cols_decomp, submodule_join_bound_rel_value_eq_N, submodule_join_bound_rel_value_eq_N,
    submodule_join_bound_rel_value_eq_N]

theorem one_matrix_pow [DecidableEq σ] (c : C) : matrix_image ρ k (fun _ : σ => c) 1 = pow σ (ρ.U c ⊔ ρ.K k) := by
  rw [pow_sup_eq, ← id_eq_id_x (ρ.U c)]
  rfl
end span

theorem rN_constant_fintype_card {C R : Type} [Preorder C] [Preorder R] (r : norm_structure_indexed_norm_entropy_fiber C R) (k : R) (c : C) (σ : Type) [Fintype σ]
    [DecidableEq σ] : (r.N (fun _ : σ => k) (fun _ : σ => c) 1 : ℝ) = Fintype.card σ * r.one_2 k c := by
  obtain ⟨ρ⟩ := r.nonempty_indexed_norm_entropy_fiber
  have h (τ : Type) [Fintype τ] [DecidableEq τ] : (r.N (fun _ : τ => k) (fun _ : τ => c) 1 : ℝ) =
      Fintype.card τ * (ρ.M.rel (ρ.U c ⊔ ρ.K k) (ρ.K k)).toReal := by
    rw [← submodule_join_bound_rel_value_eq_N ρ, one_matrix_pow, submodule_rel_value, ρ.M.rel_pow_card_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [norm_structure_indexed_norm_entropy_fiber.one_2, h σ, h Unit, Fintype.card_unit, Nat.cast_one, one_mul]

section kron_id
variable {C C' R : Type} {r : finite_gen_and_algebraic_trivial (C × C') R} (ρ : relation_data_indexed_norm_entropy_fiber r) (k : Tag R)
  {ι κ ι' κ' σ σ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype σ] [Fintype σ']

def kron_id (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) : ρ.Sub (σ × σ') :=
  matrix_image ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v')

theorem kronecker_bound_lower_bound (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    pow (σ × σ') (ρ.K k) ≤ kron_id ρ k a v a' v' := le_sup_right

theorem kronecker_bound_single_entry (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) (i : ι) (j : ι') :
    mod_index (fun m : σ × σ' => v m.1 i * v' m.2 j) (ρ.U ((a i).mul (a' j))) ≤ kron_id ρ k a v a' v' :=
  column_span_le_sup ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') (i, j)

theorem kronecker_bound_sup_left (a : ι → Tag C) (b : κ → Tag C) (v : Matrix σ ι ℚ) (w : Matrix σ κ ℚ) (a' : ι' → Tag C')
    (v' : Matrix σ' ι' ℚ) :
    kron_id ρ k a v a' v' ⊔ kron_id ρ k b w a' v' = kron_id ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' := by
  refine le_antisymm (sup_le (sup_column_spans_le ρ k (submodule_join_bound_ge_pow ..) fun i => ?_) (sup_column_spans_le ρ k (submodule_join_bound_ge_pow ..) fun i => ?_))
    (sup_column_spans_le ρ k (le_sup_of_le_left (submodule_join_bound_ge_pow ..)) ?_)
  · exact kronecker_bound_single_entry ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inl i.1) i.2
  · exact kronecker_bound_single_entry ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inr i.1) i.2
  · rintro ⟨i | i, j⟩
    · exact le_sup_of_le_left (kronecker_bound_single_entry ρ k a v a' v' i j)
    · exact le_sup_of_le_right (kronecker_bound_single_entry ρ k b w a' v' i j)

theorem kronecker_bound_sup_right (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (b' : κ' → Tag C') (v' : Matrix σ' ι' ℚ)
    (w' : Matrix σ' κ' ℚ) :
    kron_id ρ k a v a' v' ⊔ kron_id ρ k a v b' w' = kron_id ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') := by
  refine le_antisymm (sup_le (sup_column_spans_le ρ k (submodule_join_bound_ge_pow ..) fun i => ?_) (sup_column_spans_le ρ k (submodule_join_bound_ge_pow ..) fun i => ?_))
    (sup_column_spans_le ρ k (le_sup_of_le_left (submodule_join_bound_ge_pow ..)) ?_)
  · exact kronecker_bound_single_entry ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inl i.2)
  · exact kronecker_bound_single_entry ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inr i.2)
  · rintro ⟨i, j | j⟩
    · exact le_sup_of_le_left (kronecker_bound_single_entry ρ k a v a' v' i j)
    · exact le_sup_of_le_right (kronecker_bound_single_entry ρ k a v b' w' i j)
end kron_id

theorem rN_subadditivity_mixed {C R : Type} (r : finite_gen_and_algebraic_trivial C R) (k : Tag R) {c₀ : C} (hc : ∀ c, r.rmk_monotone_in_element c c₀) {ι σ : Type}
    [Fintype ι] [Fintype σ] [DecidableEq σ] (a : ι → C) (v : Matrix σ ι ℚ) {c : ℝ} (h0 : 0 ≤ c) :
    (r.N (fun _ : σ => k) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : σ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) +
        r.N (fun _ : σ => k) (fun i => ⟨a i, 0⟩) v ≤
      r.N (fun _ : σ => k) (fun i => ⟨a i, c⟩) v + r.N (fun _ : σ => k) (fun _ : σ => ⟨c₀, 0⟩) 1 := by
  obtain ⟨ρ⟩ := r.nonempty_indexed_norm_entropy_fiber
  have high : matrix_image ρ k (fun i => ⟨a i, 0⟩) v ≤ matrix_image ρ k (fun i => ⟨a i, c⟩) v :=
    sup_column_spans_le ρ k (submodule_join_bound_ge_pow ..) fun i =>
      (valuation_mono_sub _ (ρ.monotone_map_x (show (⟨a i, 0⟩ : Tag C) ≤ ⟨a i, c⟩ from ⟨rfl, h0⟩))).trans
        (column_span_le_sup ρ k (fun i => ⟨a i, c⟩) v i)
  have plain : matrix_image ρ k (fun i => ⟨a i, 0⟩) v ≤ matrix_image ρ k (fun _ : σ => ⟨c₀, 0⟩) 1 := by
    refine sup_column_spans_le ρ k (submodule_join_bound_ge_pow ..) fun i => (valuation_le_pow_mixed_sub_approximation_convergence ..).trans ?_
    rw [one_matrix_pow]
    simpa [relation_data_indexed_norm_entropy_fiber.low] using submodule_unit_pow_mono (ι := σ) (ρ.U_monotone_in_u (hc (a i)) 0 fun _ : Unit => k)
  have meet := submodule_rel_value_monotone (le_inf high plain)
    (ne_top_of_le_ne_top (submodule_join_bound_rel_finite ρ k _ v) (ρ.M.rel_mono_left_modular_lattice_metric_2 inf_le_left _))
  rw [inclusion_exclusion, submodule_join_bound_rel_value_eq_N] at meet
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_valuation_approximation
