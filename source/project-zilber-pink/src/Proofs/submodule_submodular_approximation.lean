module

public import Proofs.nonempty_solution_fiber
public import Proofs.bounded_lattice_norm_limit
public import Proofs.matrix_span_homomorphism
public import Proofs.relation_modular_law
public import Proofs.pow_submodule_relation

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_valuation_approximation
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

section lattice
variable (M : distance_structure_entropy_decomposition_determinant.{0} ℚ) {σ : Type} [Fintype σ] (K : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub σ)

def submodule_rel_value (X : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub σ) : ℝ := (M.rel X K).toReal

variable {M K} {T X Y : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub σ}

theorem submodule_rel_value_monotone (h : X ≤ Y) (hY : M.rel Y K ≠ ∞) : submodule_rel_value M K X ≤ submodule_rel_value M K Y :=
  ENNReal.toReal_mono hY (M.rel_mono_left_modular_lattice_metric_3 h K)

theorem submodular_identity_K_function (hT : M.rel T K ≠ ∞) (hX : K ≤ X) (hY : K ≤ Y) (hX' : X ≤ T) (hY' : Y ≤ T) :
    submodule_rel_value M K (X ⊓ Y) = submodule_rel_value M K X + submodule_rel_value M K Y - submodule_rel_value M K (X ⊔ Y) := by
  have hf : ∀ {Z}, Z ≤ T → M.rel Z K ≠ ∞ := fun h => ne_top_of_le_ne_top hT (M.rel_mono_left_modular_lattice_metric_3 h K)
  have e := congrArg ENNReal.toReal (M.rel_modular_identity_submodule_relation_properties hX hY)
  rw [sup_idem, inf_idem, ENNReal.toReal_add (hf hX') (hf hY'),
    ENNReal.toReal_add (hf (sup_le hX' hY')) (hf (inf_le_left.trans hX'))] at e
  unfold submodule_rel_value; linarith

theorem submodular_inequality_four_elements {a b c d : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub σ} (ha : K ≤ a) (hb : K ≤ b) (hc : K ≤ c) (hd : K ≤ d)
    (hT : M.rel ((a ⊔ b) ⊔ (c ⊔ d)) K ≠ ∞) :
    submodule_rel_value M K (a ⊓ c) + submodule_rel_value M K (b ⊓ d) - submodule_rel_value M K ((a ⊔ b) ⊓ (c ⊔ d)) ≤
      submodule_rel_value M K (a ⊓ d) := by
  have hf : ∀ {Z}, Z ≤ (a ⊔ b) ⊔ (c ⊔ d) → M.rel Z K ≠ ∞ :=
    fun h => ne_top_of_le_ne_top hT (M.rel_mono_left_modular_lattice_metric_3 h K)
  have h1 := submodule_rel_value_monotone (inf_le_inf inf_le_left inf_le_right : (a ⊓ c) ⊓ (b ⊓ d) ≤ a ⊓ d)
    (hf (inf_le_left.trans (le_sup_left.trans le_sup_left)))
  have h2 := submodule_rel_value_monotone (sup_le (inf_le_inf le_sup_left le_sup_left)
    (inf_le_inf le_sup_right le_sup_right) : (a ⊓ c) ⊔ (b ⊓ d) ≤ (a ⊔ b) ⊓ (c ⊔ d))
    (hf (inf_le_left.trans le_sup_left))
  rw [submodular_identity_K_function (hf (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
    (inf_le_right.trans (le_sup_right.trans le_sup_right)))) (le_inf ha hc) (le_inf hb hd)
    le_sup_left le_sup_right] at h1
  linarith
end lattice

section growth_from_cols
variable {M : matroid_structure_entropy_decomposition_determinant_4.{0} ℚ} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem sub_vector_le_pow (v : σ → ℚ) (U : M.Sub Unit) : vec_single_of_vanishing v U ≤ pow σ U := by
  have := pow_map_le_pow_interval_module_maps (M := M) (Matrix.of fun (i : σ) (_ : Unit) => v i) U
  rwa [sub_pow_unit_eq_id] at this

theorem identity_matrix_pow_eq [DecidableEq σ] (K : M.Sub Unit) :
    row_at_label (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  rw [sub_unit_pow_eq_inf_comap]; unfold row_at_label
  refine Finset.inf_congr rfl fun i _ => ?_
  congr 1; ext _ m; simp [ite_choice, Matrix.one_apply, eq_comm]

end growth_from_cols

section span
variable {C R : Type} [Preorder C] [Preorder R] {r : matrix_norm_structure_indexed_norm_entropy_fiber C R} (ρ : relation_data_indexed_norm_entropy_fiber r) (k : R)
  {ι ι' σ : Type} [Fintype ι] [Fintype ι'] [Fintype σ]

def matrix_image (a : ι → C) (v : Matrix σ ι ℚ) : ρ.Sub σ := growth_from_cols v (ρ.U ∘ a) ⊔ pow σ (ρ.K k)

theorem map_polynomial_le_span (a : ι → C) (v : Matrix σ ι ℚ) : pow σ (ρ.K k) ≤ matrix_image ρ k a v := le_sup_right

theorem column_bound_single (a : ι → C) (v : Matrix σ ι ℚ) (i : ι) :
    vec_single_of_vanishing (fun m => v m i) (ρ.U (a i)) ≤ matrix_image ρ k a v :=
  le_sup_of_le_left (le_sup (f := fun i => vec_single_of_vanishing (fun m => v m i) ((ρ.U ∘ a) i)) (mem_univ i))

theorem span_t_le_R_one {a : ι → C} {v : Matrix σ ι ℚ} {T : ρ.Sub σ} (hK : pow σ (ρ.K k) ≤ T)
    (h : ∀ i, vec_single_of_vanishing (fun m => v m i) (ρ.U (a i)) ≤ T) : matrix_image ρ k a v ≤ T :=
  sup_le (Finset.sup_le fun i _ => h i) hK

theorem rel_eq_N_construction (a : ι → C) (v : Matrix σ ι ℚ) :
    ρ.M.rel (matrix_image ρ k a v) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a v := by
  classical
  have := ρ.rel_eq a (fun _ : σ => k) 1 v
  rw [Matrix.one_mul] at this
  rw [matrix_image, ρ.M.rel_sup_right_eq_submodule_relation_properties, ← identity_matrix_pow_eq]; exact this

theorem rel_finite_construction (a : ι → C) (v : Matrix σ ι ℚ) :
    ρ.M.rel (matrix_image ρ k a v) (pow σ (ρ.K k)) ≠ ∞ := by
  rw [rel_eq_N_construction]; exact ENNReal.coe_ne_top

theorem tow_eq_N_construction (a : ι → C) (v : Matrix σ ι ℚ) :
    submodule_rel_value ρ.M.todistance_structure_entropy_decomposition_determinant (pow σ (ρ.K k)) (matrix_image ρ k a v) = r.N (fun _ : σ => k) a v := by
  rw [submodule_rel_value, rel_eq_N_construction, ENNReal.coe_toReal]

theorem from_cols_span_eq_sup (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    matrix_image ρ k (Sum.elim a a') (Matrix.fromCols v v') = matrix_image ρ k a v ⊔ matrix_image ρ k a' v' := by
  rw [matrix_image, matrix_image, matrix_image, Sum.comp_elim, valuation_matrix_order.span_fromCols_sup, sup_sup_distrib_right]

theorem tow_inf_inclusion_exclusion (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    submodule_rel_value ρ.M.todistance_structure_entropy_decomposition_determinant (pow σ (ρ.K k)) (matrix_image ρ k a v ⊓ matrix_image ρ k a' v') =
      r.N (fun _ : σ => k) a v + r.N (fun _ : σ => k) a' v' -
        r.N (fun _ : σ => k) (Sum.elim a a') (Matrix.fromCols v v') := by
  have hT := from_cols_span_eq_sup ρ k a a' v v'
  rw [submodular_identity_K_function (rel_finite_construction ρ k _ _) (map_polynomial_le_span ρ k a v) (map_polynomial_le_span ρ k a' v')
    (hT ▸ le_sup_left) (hT ▸ le_sup_right), ← hT, tow_eq_N_construction, tow_eq_N_construction, tow_eq_N_construction]

theorem span_identity_matrix [DecidableEq σ] (c : C) :
    matrix_image ρ k (fun _ : σ => c) 1 = pow σ (ρ.U c ⊔ ρ.K k) := by
  show growth_from_cols 1 (fun _ => ρ.U c) ⊔ _ = _
  rw [valuation_matrix_order.identity_span_eq, identity_matrix_pow_eq, pow_sup_distrib_submodule_lattice_operations]
end span

theorem N_constant_cardinality {C R : Type} [Preorder C] [Preorder R] (r : matrix_norm_structure_indexed_norm_entropy_fiber C R) (k : R) (c : C)
    (σ : Type) [Fintype σ] [DecidableEq σ] :
    (r.N (fun _ : σ => k) (fun _ : σ => c) 1 : ℝ) = Fintype.card σ * r.one_2 k c := by
  obtain ⟨ρ⟩ := r.nonempty_solution_set_indexed_norm_entropy_fiber
  have e : ∀ (τ : Type) [Fintype τ] [DecidableEq τ], (r.N (fun _ : τ => k) (fun _ : τ => c) 1 : ℝ) =
      Fintype.card τ * (ρ.M.rel (ρ.U c ⊔ ρ.K k) (ρ.K k)).toReal := by
    intro τ _ _
    rw [← ENNReal.coe_toReal, ← rel_eq_N_construction ρ k, span_identity_matrix, ρ.M.rel_pow_fintype_eq_card_nsmul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
  rw [e σ, matrix_norm_structure_indexed_norm_entropy_fiber.one_2, e Unit, Fintype.card_unit, Nat.cast_one, one_mul]

section kron_id
variable {C C' R : Type} {r : finite_generation_bound (C × C') R} (ρ : relation_data_indexed_norm_entropy_fiber r) (k : Tag R)
  {ι κ ι' κ' σ σ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype σ]
  [Fintype σ']

def kron_id (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    ρ.Sub (σ × σ') :=
  matrix_image ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v')

theorem kronecker_pow_lower_bound (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    pow (σ × σ') (ρ.K k) ≤ kron_id ρ k a v a' v' := map_polynomial_le_span ρ k _ _

theorem column_bound_kronecker_sub (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ)
    (i : ι) (j : ι') :
    vec_single_of_vanishing (fun m : σ × σ' => v m.1 i * v' m.2 j) (ρ.U ((a i).mul (a' j))) ≤ kron_id ρ k a v a' v' :=
  column_bound_single ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') (i, j)

theorem kronecker_sup_left_decomposition (a : ι → Tag C) (b : κ → Tag C) (v : Matrix σ ι ℚ) (w : Matrix σ κ ℚ)
    (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    kron_id ρ k a v a' v' ⊔ kron_id ρ k b w a' v' =
      kron_id ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' := by
  apply le_antisymm (sup_le ?_ ?_) (span_t_le_R_one ρ k ((kronecker_pow_lower_bound ρ k a v a' v').trans le_sup_left) ?_)
  · exact span_t_le_R_one ρ k (kronecker_pow_lower_bound ρ k _ (Matrix.fromCols v w) a' v') fun i =>
      column_bound_kronecker_sub ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inl i.1) i.2
  · exact span_t_le_R_one ρ k (kronecker_pow_lower_bound ρ k _ (Matrix.fromCols v w) a' v') fun i =>
      column_bound_kronecker_sub ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inr i.1) i.2
  rintro ⟨i | i, j⟩
  · exact le_sup_of_le_left (column_bound_kronecker_sub ρ k a v a' v' i j)
  · exact le_sup_of_le_right (column_bound_kronecker_sub ρ k b w a' v' i j)

theorem kronecker_sup_right_decomposition (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (b' : κ' → Tag C')
    (v' : Matrix σ' ι' ℚ) (w' : Matrix σ' κ' ℚ) :
    kron_id ρ k a v a' v' ⊔ kron_id ρ k a v b' w' =
      kron_id ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') := by
  apply le_antisymm (sup_le ?_ ?_) (span_t_le_R_one ρ k ((kronecker_pow_lower_bound ρ k a v a' v').trans le_sup_left) ?_)
  · exact span_t_le_R_one ρ k (kronecker_pow_lower_bound ρ k a v _ (Matrix.fromCols v' w')) fun i =>
      column_bound_kronecker_sub ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inl i.2)
  · exact span_t_le_R_one ρ k (kronecker_pow_lower_bound ρ k a v _ (Matrix.fromCols v' w')) fun i =>
      column_bound_kronecker_sub ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inr i.2)
  rintro ⟨i, j | j⟩
  · exact le_sup_of_le_left (column_bound_kronecker_sub ρ k a v a' v' i j)
  · exact le_sup_of_le_right (column_bound_kronecker_sub ρ k a v b' w' i j)
end kron_id

theorem N_subadditivity_with_padding {C R : Type} (r : finite_generation_bound C R) (k : Tag R) {c₀ : C} (hc : ∀ c, r.column_monotone_in_tag c c₀)
    {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ] (a : ι → C) (v : Matrix σ ι ℚ) {c : ℝ}
    (h0 : 0 ≤ c) :
    (r.N (fun _ : σ => k) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : σ => ⟨c₀, 0⟩)
        (Matrix.fromCols v 1) : ℝ) +
        r.N (fun _ : σ => k) (fun i => ⟨a i, 0⟩) v ≤
      r.N (fun _ : σ => k) (fun i => ⟨a i, c⟩) v +
        r.N (fun _ : σ => k) (fun _ : σ => ⟨c₀, 0⟩) 1 := by
  obtain ⟨ρ⟩ := r.nonempty_solution_set_indexed_norm_entropy_fiber
  have hl : ρ.low (fun _ : Unit => k) = ρ.K k := by simp [relation_data_indexed_norm_entropy_fiber.low]
  have hX : matrix_image ρ k (fun i => (⟨a i, 0⟩ : Tag C)) v ≤ matrix_image ρ k (fun i => ⟨a i, c⟩) v :=
    span_t_le_R_one ρ k (map_polynomial_le_span ρ k _ _) fun i =>
      (image_monotone_subset _ (ρ.monotone_map_2 (show (⟨a i, 0⟩ : Tag C) ≤ ⟨a i, c⟩ from ⟨rfl, h0⟩))).trans
        (column_bound_single ρ k (fun i => ⟨a i, c⟩) v i)
  have hY : matrix_image ρ k (fun i => (⟨a i, 0⟩ : Tag C)) v ≤ matrix_image ρ k (fun _ : σ => ⟨c₀, 0⟩) 1 := by
    refine span_t_le_R_one ρ k (map_polynomial_le_span ρ k _ _) fun i => ?_
    rw [span_identity_matrix]
    exact (sub_vector_le_pow _ _).trans (sub_pow_mono (hl ▸ ρ.U_bound_via_relation (hc (a i)) 0 (fun _ : Unit => k)))
  have h := submodule_rel_value_monotone (le_inf hX hY) (ne_top_of_le_ne_top (rel_finite_construction ρ k _ v)
    (ρ.M.rel_mono_left_modular_lattice_metric_3 inf_le_left _))
  rw [tow_eq_N_construction, tow_inf_inclusion_exclusion] at h
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_valuation_approximation
