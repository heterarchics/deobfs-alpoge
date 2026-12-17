module
public import Proofs.height_lattice_reduction
public import Proofs.height_basic_inequalities

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem infinite_place_max_ge_one (w : InfinitePlace F) {m : ℕ} (l : Fin m → F) :
    1 ≤ infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold infinite_place_sup_norm_height_and_lattice_definitions
  refine le_ciSup_of_le (Set.finite_range _).bddAbove 0 ?_
  simp

theorem finite_place_max_ge_one (v : FinitePlace F) {m : ℕ} (l : Fin m → F) :
    1 ≤ finite_place_sup_norm v (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold finite_place_sup_norm
  refine le_ciSup_of_le (Set.finite_range _).bddAbove 0 ?_
  simp

theorem house_cons_one_ge_one {m : ℕ} (l : Fin m → F) : 1 ≤ height_product_height_and_lattice_definitions (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold height_product_height_and_lattice_definitions
  have h1 : 1 ≤ ∏ w : InfinitePlace F, infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 l : Fin (m + 1) → F) ^ w.mult :=
    Finset.one_le_prod₀ fun w _ => one_le_pow₀ (infinite_place_max_ge_one w l)
  have h2 : 1 ≤ ∏ᶠ v : FinitePlace F, finite_place_sup_norm v (Fin.cons 1 l : Fin (m + 1) → F) :=
    finprod_induction (fun y : ℝ => 1 ≤ y) le_rfl
      (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) (fun v => finite_place_max_ge_one v l)
  exact one_le_mul_of_one_le_of_one_le h1 h2

theorem infinite_place_product_single_eq_one (w : InfinitePlace F) {m : ℕ} (j : Fin m) :
    infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 (Pi.single j 1) : Fin (m + 1) → F) = 1 := by
  refine le_antisymm ?_ (infinite_place_max_ge_one w _)
  unfold infinite_place_sup_norm_height_and_lattice_definitions
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_apply, h]

theorem finite_place_product_single_eq_one (v : FinitePlace F) {m : ℕ} (j : Fin m) :
    finite_place_sup_norm v (Fin.cons 1 (Pi.single j 1) : Fin (m + 1) → F) = 1 := by
  refine le_antisymm ?_ (finite_place_max_ge_one v _)
  unfold finite_place_sup_norm
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_apply, h]

theorem height_singleton_formula {m : ℕ} (j : Fin m) : height_with_unity_prepended (Pi.single j 1 : Fin m → F) = 0 := by
  unfold height_with_unity_prepended degree_weight_finsupp height_product_height_and_lattice_definitions
  simp [infinite_place_product_single_eq_one, finite_place_product_single_eq_one]

theorem transformed_height_identity {n : ℕ} (α : Fin n → F) : sup_height_over_rows (cons_single_extension α) = height_with_unity_prepended α := by
  unfold sup_height_over_rows
  refine le_antisymm (ciSup_le fun r => ?_)
    (le_ciSup_of_le (Set.finite_range _).bddAbove 0 (by simp [cons_single_extension]))
  refine Fin.cases ?_ (fun j => ?_) r
  · simp [cons_single_extension]
  · simp only [cons_single_extension, Fin.cons_succ]
    rw [height_singleton_formula]
    exact nonneg_quantity α

theorem transformed_norm_identity {n : ℕ} (α : Fin n → F) : simplified_place_product_bound (cons_single_extension α) = height_bound_alpha α := by
  unfold simplified_place_product_bound height_bound_alpha
  rw [transformed_height_identity]

theorem transform_diagonal_gives_original {n : ℕ} (α : Fin n → F) (i₀ : Fin n) :
    cons_single_extension α (index_skip_reindex i₀ i₀) = α := by
  simp [cons_single_extension, index_skip_reindex]

theorem transform_off_diagonal_gives_single {n : ℕ} (α : Fin n → F) {i₀ i : Fin n} (h : i ≠ i₀) :
    cons_single_extension α (index_skip_reindex i₀ i) = Pi.single i 1 := by
  simp [cons_single_extension, index_skip_reindex, h]

theorem transform_columns_linearly_independent {n : ℕ} (α : Fin n → F) (i₀ : Fin n) (h : α i₀ ≠ 0) :
    LinearIndependent F (fun i => cons_single_extension α (index_skip_reindex i₀ i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ k, ∑ i, c i * cons_single_extension α (index_skip_reindex i₀ i) k = 0 := by
    intro k
    have hk := congrFun hc k
    rw [Finset.sum_apply] at hk
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hk
  have hc0 : c i₀ = 0 := by
    have h1 := key i₀
    have hs : ∑ i, c i * cons_single_extension α (index_skip_reindex i₀ i) i₀ = c i₀ * α i₀ := by
      rw [Finset.sum_eq_single i₀, transform_diagonal_gives_original]
      · intro i _ hi
        rw [transform_off_diagonal_gives_single α hi, Pi.single_apply, if_neg (Ne.symm hi), mul_zero]
      · intro hn; exact absurd (Finset.mem_univ i₀) hn
    rw [hs] at h1
    exact (mul_eq_zero.mp h1).resolve_right h
  intro i
  by_cases hi : i = i₀
  · rw [hi]; exact hc0
  · have h1 := key i
    have hs : ∑ k, c k * cons_single_extension α (index_skip_reindex i₀ k) i = c i := by
      rw [Finset.sum_eq_single i, transform_off_diagonal_gives_single α hi, Pi.single_apply, if_pos rfl,
        mul_one]
      · intro k _ hk
        by_cases transition_matrix_existence : k = i₀
        · rw [transition_matrix_existence, hc0, zero_mul]
        · rw [transform_off_diagonal_gives_single α transition_matrix_existence, Pi.single_apply, if_neg (Ne.symm hk), mul_zero]
      · intro hn; exact absurd (Finset.mem_univ i) hn
    rw [hs] at h1
    exact h1

theorem single_entry_embedding_sum (σ : F →+* ℂ) {n : ℕ} (i : Fin n) (x : Fin n → ℤ) :
    ∑ j, σ ((Pi.single i 1 : Fin n → F) j) * (x j : ℂ) = x i := by
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_apply, if_neg hj, map_zero, zero_mul]
  · intro hn; exact absurd (Finset.mem_univ i) hn

theorem abs_coord_le_max_norm {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : |(x i : ℝ)| ≤ sup_norm_integer_vector x := by
  unfold sup_norm_integer_vector
  exact le_ciSup (Set.finite_range fun k => |(x k : ℝ)|).bddAbove i

theorem transformed_sum_product_bound {n : ℕ} (α : Fin n → F) (i₀ : Fin n) (σ : F →+* ℂ) (x : Fin n → ℤ) :
    ∏ i : Fin n, ‖∑ j : Fin n, σ (cons_single_extension α (index_skip_reindex i₀ i) j) * (x j : ℂ)‖ ≤
      ‖∑ j, σ (α j) * (x j : ℂ)‖ * sup_norm_integer_vector x ^ (n - 1) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [transform_diagonal_gives_original]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i ∈ Finset.univ.erase i₀, ‖∑ j : Fin n, σ (cons_single_extension α (index_skip_reindex i₀ i) j) * (x j : ℂ)‖
      ≤ ∏ _i ∈ Finset.univ.erase i₀, sup_norm_integer_vector x := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi => ?_)
        rw [transform_off_diagonal_gives_single α (Finset.ne_of_mem_erase hi), single_entry_embedding_sum,
          Complex.norm_intCast]
        exact abs_coord_le_max_norm x i
    _ = sup_norm_integer_vector x ^ (n - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]

theorem linear_independence_product_bound_holds : linear_independence_and_product_bound := fun _ _ _ _ α i₀ h =>
  ⟨transform_columns_linearly_independent α i₀ h, transformed_norm_identity α, fun σ x => transformed_sum_product_bound α i₀ σ x⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
