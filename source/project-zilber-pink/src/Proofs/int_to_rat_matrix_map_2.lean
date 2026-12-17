module
public import Proofs.entropy_step_convolution
public import Proofs.matrix_map_submodule_elimination
public import Proofs.indicator_matrix_lattice
public import Proofs.submodule_relation_props
import Proofs.pi_map_submodule_rank

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace integer_matrix_height_bounds
open matroid_structure_entropy_decomposition_determinant_3 matroid_structure_entropy_decomposition_determinant_4.Sub Matrix
variable {ι ι' κ κ' μ : Type}

theorem int_matrix_map_one_gaussian_theta_transformations [DecidableEq ι] : matrix_map_int_to_ring ℚ (1 : Matrix ι ι ℤ) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one

theorem map_int_matrix_zero : matrix_map_int_to_ring ℚ (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem int_matrix_map_mul_gaussian_theta_transformations [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matrix_map_int_to_ring ℚ (s * t) = matrix_map_int_to_ring ℚ s * matrix_map_int_to_ring ℚ t :=
    Matrix.map_mul (f := Int.castRingHom ℚ)

theorem int_matrix_map_sub (s t : Matrix κ ι ℤ) : matrix_map_int_to_ring ℚ (s - t) = matrix_map_int_to_ring ℚ s - matrix_map_int_to_ring ℚ t :=
    Matrix.map_sub _ Int.cast_sub s t

theorem map_int_matrix_smul_integer_matrix_height_bounds_3 (q : ℤ) (t : Matrix κ ι ℤ) : matrix_map_int_to_ring ℚ (q • t) = (q : ℚ) • matrix_map_int_to_ring ℚ t := by
  ext
  simp [matrix_map_int_to_ring]

theorem map_from_cols (t : Matrix κ ι ℤ) (t' : Matrix κ ι' ℤ) :
    matrix_map_int_to_ring ℚ (fromCols t t') = fromCols (matrix_map_int_to_ring ℚ t) (matrix_map_int_to_ring ℚ t') := by ext i (j | j) <;> rfl

theorem map_int_matrix_from_rows_integer_matrix_height_bounds_3 (t : Matrix κ ι ℤ) (t' : Matrix κ' ι ℤ) :
    matrix_map_int_to_ring ℚ (fromRows t t') = fromRows (matrix_map_int_to_ring ℚ t) (matrix_map_int_to_ring ℚ t') := by ext (i | i) j <;> rfl

theorem map_from_blocks (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    matrix_map_int_to_ring ℚ (fromBlocks t 0 0 t') = fromBlocks (matrix_map_int_to_ring ℚ t) 0 0 (matrix_map_int_to_ring ℚ t') := by
  ext (i | i) (j | j) <;> simp [matrix_map_int_to_ring]

theorem map_int_matrix_injective_integer_matrix_height_bounds_3 : Function.Injective (matrix_map_int_to_ring ℚ : Matrix κ ι ℤ → _) :=
    Matrix.map_injective Int.cast_injective

variable [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem adjugate_entry_nonneg (t : Matrix κ ι ℚ) : 0 < product_of_denominators_entropy_decomposition_determinant t := Finset.prod_pos fun p _ => (t p.1 p.2).den_pos

theorem adjugate_smul_identity (t : Matrix κ ι ℚ) : matrix_map_int_to_ring ℚ (clear_denominators_matrix t) = (product_of_denominators_entropy_decomposition_determinant t : ℚ) • t := by
  ext k i
  obtain ⟨c, hc⟩ : (t k i).den ∣ product_of_denominators_entropy_decomposition_determinant t :=
    Finset.dvd_prod_of_mem (fun p : κ × ι => (t p.1 p.2).den) (Finset.mem_univ (k, i))
  have e : (product_of_denominators_entropy_decomposition_determinant t : ℚ) * t k i = ((c * (t k i).num : ℤ) : ℚ) := by
    rw [hc, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  simp only [clear_denominators_matrix, matrix_map_int_to_ring, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [e, Rat.num_intCast]

theorem integral_clearing_denominators (t : Matrix κ ι ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ), q ≠ 0 ∧ matrix_map_int_to_ring ℚ u = (q : ℚ) • t :=
    ⟨product_of_denominators_entropy_decomposition_determinant t, clear_denominators_matrix t, by exact_mod_cast (adjugate_entry_nonneg t).ne', by rw [adjugate_smul_identity, Int.cast_natCast]⟩

theorem exists_common_denominator_two_matrices (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) : ∃ (q : ℤ) (u : Matrix κ ι ℤ) (u' : Matrix κ' ι' ℤ),
    q ≠ 0 ∧ matrix_map_int_to_ring ℚ u = (q : ℚ) • t ∧ matrix_map_int_to_ring ℚ u' = (q : ℚ) • t' := by
  obtain ⟨q, u, hq, hu⟩ := integral_clearing_denominators t
  obtain ⟨q', u', hq', hu'⟩ := integral_clearing_denominators t'
  refine ⟨q * q', q' • u, q • u', mul_ne_zero hq hq', ?_, ?_⟩ <;>
    simp [map_int_matrix_smul_integer_matrix_height_bounds_3, hu, hu', smul_smul, mul_comm]

private theorem bot_submodule_membership_iff_zero {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} {x : κ → M.W} :
    x ∈ (⊥ : M.Sub κ).1 ↔ x = 0 :=
  Submodule.mem_bot R

omit [Fintype κ] [Fintype κ'] in
private theorem sum_elim_zero_iff_submodule_constructions {W : Type} [Zero W] {a : κ → W} {b : κ' → W} :
    Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← Sum.elim_zero_zero, Sum.elim_eq_iff]

private theorem submodule_map_congruence {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} {t t' : Matrix κ ι R}
    (h : multiplicative_action_instance M.W t = multiplicative_action_instance M.W t') (X : M.Sub ι) : X.map t = X.map t' :=
  Subtype.ext (by rw [sub_map_coe, sub_map_coe, h])

section Ring
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} {X : M.Sub ι} {t t' : Matrix κ ι R}

theorem submodule_le_kernel_implies_col_space_eq (h : X ≤ preimage_2 (t - t') ⊥) {x} (hx : x ∈ X.1) : multiplicative_action_instance M.W t x = multiplicative_action_instance M.W t' x := by
  exact sub_eq_zero.1 <| (matrix_vec_mul_sub t t' x).symm.trans <| bot_submodule_membership_iff_zero.1 ((show X.1 ≤ _ from h) hx)

theorem map_congr_on_fg (h : X ≤ preimage_2 (t - t') ⊥) : X.map t = X.map t' := matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun y => by
  simp only [mem_map_iff_exists]
  exact exists_congr fun x => and_congr_right fun hx => by rw [submodule_le_kernel_implies_col_space_eq h hx]

theorem inf_span_eq_of_le_span_diff_bot (h : X ≤ preimage_2 (t - t') ⊥) : X ⊓ preimage_2 t ⊥ = X ⊓ preimage_2 t' ⊥ := matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => by
  simp only [submodule_inf_carrier, Submodule.mem_inf, mem_preimage_iff_x, bot_submodule_membership_iff_zero]
  exact and_congr_right fun hx => by rw [submodule_le_kernel_implies_col_space_eq h hx]

theorem prod_map_fromCols_eq_inf_map [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    (X.sum_submodule X' ⊓ preimage_2 (fromCols t t') ⊥).map (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) =
      X' ⊓ preimage_2 t' (X.map t) := matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun y => by
  simp only [mem_map_iff_exists, submodule_inf_carrier, Submodule.mem_inf, mem_preimage_iff_x, mem_sub_sup, bot_submodule_membership_iff_zero, matrix_vec_mul_fromCols,
    graded_map_preserves_zero, gl_rep_one, zero_add]
  constructor
  · rintro ⟨z, ⟨⟨hl, hr⟩, h0⟩, rfl⟩
    exact ⟨hr, _, X.1.neg_mem hl, by rw [map_neg]; exact neg_eq_of_add_eq_zero_right h0⟩
  · rintro ⟨hy, x, hx, e⟩
    refine ⟨Sum.elim (-x) y, ⟨⟨X.1.neg_mem hx, hy⟩, ?_⟩, rfl⟩
    show multiplicative_action_instance M.W t (-x) + multiplicative_action_instance M.W t' y = 0
    rw [map_neg, e, neg_add_cancel]

theorem prod_inf_fromCols_eq_prod_inf_map [DecidableEq ι'] (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ ι' R) :
    X.sum_submodule X' ⊓ preimage_2 (fromCols t t') ⊥ ⊓ preimage_2 (fromCols (0 : Matrix ι' ι R) (1 : Matrix ι' ι' R)) ⊥ =
      (X ⊓ preimage_2 t ⊥).sum_submodule ⊥ := matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun z => by
  simp only [submodule_inf_carrier, Submodule.mem_inf, mem_preimage_iff_x, mem_sub_sup, bot_submodule_membership_iff_zero, matrix_vec_mul_fromCols, graded_map_preserves_zero,
    gl_rep_one, zero_add]
  constructor
  · rintro ⟨⟨⟨hl, -⟩, h0⟩, hr⟩
    exact ⟨⟨hl, by simpa [hr] using h0⟩, hr⟩
  · rintro ⟨⟨hl, h0⟩, hr⟩
    exact ⟨⟨⟨hl, by simp [hr]⟩, by simp [hr, h0]⟩, hr⟩

theorem prod_inf_fromBlocks_eq_prod_inf (X : M.Sub ι) (X' : M.Sub ι') (t : Matrix κ ι R) (t' : Matrix κ' ι' R) :
    X.sum_submodule X' ⊓ preimage_2 (fromBlocks t 0 0 t') ⊥ = (X ⊓ preimage_2 t ⊥).sum_submodule (X' ⊓ preimage_2 t' ⊥) := matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun z => by
  simp only [submodule_inf_carrier, Submodule.mem_inf, mem_preimage_iff_x, mem_sub_sup, bot_submodule_membership_iff_zero, block_diag_matrix_vec, graded_map_preserves_zero,
    add_zero, zero_add, sum_elim_zero_iff_submodule_constructions]
  exact and_and_and_comm
end Ring

variable {A : matroid_structure_entropy_decomposition_determinant_3} {S : A.M.Sub ι}

theorem val_eq_under_mutual_morphism {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : matrix_map_int_to_ring ℚ u = q • t)
    (S : A.M.Sub ι) : g_S_bound u S = S.map t := by
  show S.map (matrix_map_int_to_ring ℚ u) = _
  rw [h]
  refine le_antisymm (map_smul_le q t S) ?_
  simpa [smul_smul, inv_mul_cancel₀ hq] using map_smul_le q⁻¹ (q • t) S

theorem target_equals_span_mu_top {t : Matrix κ ι ℚ} {u : Matrix κ ι ℤ} {q : ℚ} (hq : q ≠ 0) (h : matrix_map_int_to_ring ℚ u = q • t)
    (S : A.M.Sub ι) : equiv_extension_pointwise_iff u S = S ⊓ preimage_2 t ⊥ := by
  show S ⊓ preimage_2 (matrix_map_int_to_ring ℚ u) ⊥ = _
  rw [h]
  congr 1
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => by simp only [mem_preimage_iff_x, bot_submodule_membership_iff_zero, matrix_vec_mul_smul, smul_eq_zero, hq, false_or]

theorem action_image_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : g_S_bound (s * t) S = g_S_bound s (g_S_bound t S) := by
  show S.map (matrix_map_int_to_ring ℚ (s * t)) = (S.map (matrix_map_int_to_ring ℚ t)).map (matrix_map_int_to_ring ℚ s)
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, int_matrix_map_mul_gaussian_theta_transformations]

theorem action_t_mul_eq_action (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    g_S_bound t (equiv_extension_pointwise_iff (s * t) S) = equiv_extension_pointwise_iff s (g_S_bound t S) := by
  show (S ⊓ preimage_2 (matrix_map_int_to_ring ℚ (s * t)) ⊥).map (matrix_map_int_to_ring ℚ t) = S.map (matrix_map_int_to_ring ℚ t) ⊓ preimage_2 (matrix_map_int_to_ring ℚ s) ⊥
  rw [int_matrix_map_mul_gaussian_theta_transformations, ← sub_comap_compose, sub_map_inf_comap_eq]

theorem idempotent_composition (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : equiv_extension_pointwise_iff t (equiv_extension_pointwise_iff (s * t) S) = equiv_extension_pointwise_iff t S := by
  have h : preimage_2 (matrix_map_int_to_ring ℚ t) (⊥ : A.M.Sub κ) ≤ preimage_2 (matrix_map_int_to_ring ℚ (s * t)) ⊥ := by
    rw [int_matrix_map_mul_gaussian_theta_transformations, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ bot_le
  show S ⊓ preimage_2 (matrix_map_int_to_ring ℚ (s * t)) ⊥ ⊓ preimage_2 (matrix_map_int_to_ring ℚ t) ⊥ = S ⊓ preimage_2 (matrix_map_int_to_ring ℚ t) ⊥
  rw [inf_assoc, inf_eq_right.2 h]

omit [Fintype κ] in
theorem equiv_reindex_apply (e : ι ≃ κ) (x : ι → A.M.W) : multiplicative_action_instance A.M.W (equivalence_permutation_matrix ℚ e) x = fun k => x (e.symm k) := by
  classical
  rw [show equivalence_permutation_matrix ℚ e = ite_choice ℚ e.symm from
      funext₂ fun _ _ => if_congr e.eq_symm_apply.symm rfl rfl, reindex_map_apply_eq_comp]
  rfl

theorem mem_reindex_iff_comp {e : ι ≃ κ} {x : κ → A.M.W} : x ∈ (perm_2 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  show x ∈ (S.map (equivalence_permutation_matrix ℚ e)).1 ↔ _
  simp only [mem_map_iff_exists, equiv_reindex_apply]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h => ⟨_, h, by simp⟩⟩

theorem sum_inl_reindex_eq_inl_comp (x : ι ⊕ κ → A.M.W) : multiplicative_action_instance A.M.W (matrix_map_int_to_ring ℚ (left_inclusion_matrix ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [mulVec_apply_x, matrix_map_int_to_ring, left_inclusion_matrix]

omit [Fintype ι] in
theorem sum_elim_zero (x : κ → A.M.W) : multiplicative_action_instance A.M.W (matrix_map_int_to_ring ℚ (right_inclusion_matrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  funext j
  cases j with
  | inl i => simp [mulVec_apply_x, matrix_map_int_to_ring, right_inclusion_matrix]
  | inr j =>
    rw [mulVec_apply_x, Finset.sum_eq_single j (fun b _ hb => by
        have : (Sum.inr j : ι ⊕ κ) ≠ .inr b := fun h => hb (Sum.inr_injective h).symm
        simp [matrix_map_int_to_ring, right_inclusion_matrix, this]) fun h => absurd (Finset.mem_univ _) h]
    simp [matrix_map_int_to_ring, right_inclusion_matrix]

omit [Fintype ι] [Fintype κ] in
theorem sum_elim_inl_inr_eq_id {W : Type} (x : ι ⊕ κ → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x :=
    Sum.elim_comp_inl_inr x

theorem inl_eq_flat_bot (X : A.M.Sub (ι ⊕ κ)) : equiv_extension_pointwise_iff (left_inclusion_matrix ι κ) X = finsum_is_O_of_each_is_O ⊥ (flat X) := matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => by
  show x ∈ (X ⊓ preimage_2 (matrix_map_int_to_ring ℚ (left_inclusion_matrix ι κ)) ⊥).1 ↔
    x ∈ ((⊥ : A.M.Sub ι).sum_submodule (preimage_2 (matrix_map_int_to_ring ℚ (right_inclusion_matrix ι κ)) X)).1
  simp only [submodule_inf_carrier, Submodule.mem_inf, mem_preimage_iff_x, mem_sub_sup, bot_submodule_membership_iff_zero, sum_inl_reindex_eq_inl_comp, sum_elim_zero]
  rw [and_comm]
  exact and_congr_right fun h0 => by rw [← h0, sum_elim_inl_inr_eq_id]

theorem composed_map_equals_bot_on_submodule (X : A.M.Sub κ) : g_S_bound (right_inclusion_matrix ι κ) X = finsum_is_O_of_each_is_O ⊥ X := matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun y => by
  show y ∈ (X.map (matrix_map_int_to_ring ℚ (right_inclusion_matrix ι κ))).1 ↔ y ∈ ((⊥ : A.M.Sub ι).sum_submodule X).1
  simp only [mem_map_iff_exists, sum_elim_zero, mem_sub_sup, bot_submodule_membership_iff_zero]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨rfl, hx⟩, fun ⟨h0, hx⟩ => ⟨_, hx, by rw [← h0, sum_elim_inl_inr_eq_id]⟩⟩

theorem equiv_map_submatrix_commute (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    (perm_2 e S).map (t.submatrix f.symm e.symm) = perm_2 f (S.map t) := by
  show (S.map (equivalence_permutation_matrix ℚ e)).map _ = (S.map t).map (equivalence_permutation_matrix ℚ f)
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  refine submodule_map_congruence (LinearMap.ext fun x => ?_) S
  rw [action_composition_group_action_height_bounds_2, action_composition_group_action_height_bounds_2, equiv_reindex_apply, equiv_reindex_apply, matrix_vec_mul_submatrix]
  funext k
  simp [Function.comp_def]

theorem equiv_inf_submatrix_distributes (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℚ) (S : A.M.Sub ι) :
    perm_2 e S ⊓ preimage_2 (t.submatrix f.symm e.symm) ⊥ = perm_2 e (S ⊓ preimage_2 t ⊥) := matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun z => by
  simp only [submodule_inf_carrier, Submodule.mem_inf, mem_reindex_iff_comp, mem_preimage_iff_x, bot_submodule_membership_iff_zero, matrix_vec_mul_submatrix, Equiv.symm_symm,
    Function.comp_def]
  exact and_congr_right fun _ =>
    ⟨fun h => funext fun k => by simpa using congrFun h (f k), fun h => funext fun k => by simp [h]⟩

theorem val_invariant_under_reindexing (e : ι ≃ κ) (S : A.M.Sub ι) : finite_strict_complete_distance.theta_log_map (perm_2 e S) = finite_strict_complete_distance.theta_log_map S := by
  have hk : S ⊓ preimage_2 (equivalence_permutation_matrix ℚ e) ⊥ = ⊥ := matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => by
    simp only [submodule_inf_carrier, Submodule.mem_inf, mem_preimage_iff_x, bot_submodule_membership_iff_zero, equiv_reindex_apply]
    exact ⟨fun ⟨_, h⟩ => funext fun i => by simpa using congrFun h (e i),
      fun h => ⟨by simp [h], by rw [h]; rfl⟩⟩
  rw [finite_strict_complete_distance.rank_map_decomposition (equivalence_permutation_matrix ℚ e) S, hk, finite_strict_complete_distance.rank_bot_zero, add_zero]

variable (d : entropy_structure A)

private theorem deg_zero_outside_range {U : A.M.Sub Unit} (h : U ∈ A.step_family)
    (h' : Real.binEntropy (finite_strict_complete_distance.theta_log_map U) = 0) : d.deg U = 0 :=
  le_antisymm (d.nonpos U (base_case_is_good h)) (by simpa [h'] using d.step U h)

theorem degree_preserved_under_reindex (e : ι ≃ κ) (hS : A.sub_module_closure_inductive S) {T : A.M.Sub κ} (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) :
    d.deg T = d.deg S := by
  rw [show T = perm_2 e S from matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => by rw [h, mem_reindex_iff_comp]]
  exact d.reindex e S hS

theorem degree_of_empty_index_is_zero [IsEmpty ι] (S : A.M.Sub ι) : d.deg S = 0 := by
  have all : ∀ {κ : Type} [Fintype κ] [IsEmpty κ] (T : A.M.Sub κ) (y : κ → A.M.W), y ∈ T.1 :=
    fun T y => Subsingleton.elim 0 y ▸ T.1.zero_mem
  have hS : S = ⊥ := matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => iff_of_true (all _ _) (all _ _)
  have h := degree_preserved_under_reindex d (Equiv.sumEmpty ι ι) (good_closed_under_sum_type bottom_submodule_is_good bottom_submodule_is_good) (T := S) fun x =>
    iff_of_true (all _ _) (all _ _)
  rw [d.sum_submodule _ _ bottom_submodule_is_good bottom_submodule_is_good, ← hS] at h
  linarith

theorem degree_subprod_eq_sum (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.sub_module_closure_inductive (S j)) →
    d.deg (iInf_mem_x S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := by
  refine Fintype.induction_empty_option
    (P := fun J [Fintype J] => ∀ S : J → A.M.Sub ι, (∀ j, A.sub_module_closure_inductive (S j)) →
      d.deg (iInf_mem_x S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j)) ?_ ?_ ?_ J
  · intro α β _ e ih S hS
    let _ := Fintype.ofEquiv β e.symm
    rw [degree_preserved_under_reindex d ((Equiv.refl ι).prodCongr e) (sub_preserves fun a => hS (e a)) fun x => by
        simp only [mem_sub_iSup]
        exact ⟨fun h a => h (e a), fun h b => by simpa using h (e.symm b)⟩,
      ih _ fun a => hS (e a)]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro S _
    simp [degree_of_empty_index_is_zero]
  · intro α _ ih S hS
    let e : (ι × α) ⊕ ι ≃ ι × Option α :=
      ⟨Sum.elim (fun p => (p.1, some p.2)) fun i => (i, none),
        fun p => p.2.elim (.inr p.1) fun a => .inl (p.1, a),
        by rintro (⟨_, _⟩ | _) <;> rfl, by rintro ⟨_, _ | _⟩ <;> rfl⟩
    rw [degree_preserved_under_reindex d e (good_closed_under_sum_type (sub_preserves fun a => hS (some a)) (hS none)) fun x => by
        simp only [mem_sub_iSup, mem_sub_sup, Option.forall]
        exact and_comm,
      d.sum_submodule _ _ (sub_preserves fun a => hS (some a)) (hS none), ih _ fun a => hS (some a),
      Fintype.sum_option]
    ring

theorem degree_union_sum {U : ι → A.M.Sub Unit} (h : ∀ j, A.sub_module_closure_inductive (U j)) : d.deg (matrix_step_filtration_foundations.singletons_iInf U) = ∑ j, d.deg (U j) := by
  rw [degree_preserved_under_reindex d (Equiv.punitProd ι) (sub_preserves h) fun x => by rw [matrix_step_filtration_foundations.pi_mem_iff_forall, mem_sub_iSup]; rfl,
    degree_subprod_eq_sum d ι U h]

theorem algebraic_independence_from_number_field : d.deg (⊥ : A.M.Sub ι) = 0 := by
  rw [← matrix_step_filtration_foundations.pi_bot_x (J := ι), degree_union_sum d fun _ => bottom_submodule_is_good]
  exact Finset.sum_eq_zero fun _ _ =>
    deg_zero_outside_range d (bot_in A) (by rw [finite_strict_complete_distance.rank_bot_zero, Real.binEntropy_zero])

theorem degree_top_eq_zero_height_and_prime_bounds_2 : d.deg (⊤ : A.M.Sub ι) = 0 := by
  rw [← matrix_step_filtration_foundations.pi_map_top (J := ι), degree_union_sum d fun _ => top_submodule_is_good]
  refine Finset.sum_eq_zero fun _ _ => deg_zero_outside_range d (top_in A) ?_
  rw [finite_strict_complete_distance.rank_top_formula, A.mass, Fintype.card_unit, Nat.cast_one, one_mul, Real.binEntropy_one]

end integer_matrix_height_bounds
end entropy_decomposition_determinant
