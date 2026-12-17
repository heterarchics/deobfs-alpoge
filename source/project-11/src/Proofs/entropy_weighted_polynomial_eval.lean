import Proofs.weighted_solution_construction
import Proofs.graded_ideal_witt_constructions

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.combinatorial_weight_encoding
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

variable [size_parameter_class]

section lists

private theorem filter_map_sum_eq_map_if_sum {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]

theorem finset_filter_sum_eq_finset_sum {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [filter_map_sum_eq_map_if_sum, Finset.sum_filter]
  exact Finset.sum_map_toList _ _

end lists

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem le_n_combinatorial_weight_encoding (hn : 0 < n) (l : tower_double_exp_bound.entropy_method_data ι κ φ s) : tower_double_exp_bound.color_assignment ι κ φ n s l
    ≤ n := by
  rcases l with m | c | twisted_determinant | valuation_ratio_of_bases | u <;> simp [tower_double_exp_bound.color_assignment] <;> omega

theorem inr_inr_inl_mem (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : tower_double_exp_bound.entropy_method_data ι κ φ s) ∈ (tower_double_exp_bound.filtered_prefix_subset κ i : Finset
        (tower_double_exp_bound.entropy_method_data ι κ φ s)) := by
  simp [tower_double_exp_bound.filtered_prefix_subset]

theorem monotone_subset_x {i j : Fin s} (h : j ≤ i) : (tower_double_exp_bound.filtered_prefix_subset κ j : Finset (tower_double_exp_bound.entropy_method_data ι
    κ φ s)) ⊆ tower_double_exp_bound.filtered_prefix_subset κ i := by
  intro l hl
  rcases l with m | c | twisted_determinant | ⟨j', m⟩ | u <;> simp [tower_double_exp_bound.filtered_prefix_subset] at hl ⊢
  exact hl.trans h

theorem subset_combinatorial_weight_encoding (i : Fin s) : (tower_double_exp_bound.special_elements_subset κ : Finset (tower_double_exp_bound.entropy_method_data ι κ φ s)) ⊆
    tower_double_exp_bound.filtered_prefix_subset κ i := by
  intro l hl
  rcases l with m | c | twisted_determinant | ⟨j', m⟩ | u
      <;> simp [tower_double_exp_bound.filtered_prefix_subset, tower_double_exp_bound.special_elements_subset] at hl ⊢

def eval_rename_map {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) :
    tower_double_exp_bound.entropy_method_data ι κ φ s → MvPolynomial (Fin d) ℤ
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, f))) => rename e (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

private def eval_weighted_map (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) (w : ι → ℤ) :
    tower_double_exp_bound.entropy_method_data ι κ φ s → ℤ
  | .inl m => w m
  | .inr (.inl c) => eval w (ρ c)
  | .inr (.inr (.inl (j, f))) => eval w (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then w m else 0
  | .inr (.inr (.inr (.inr _))) => 0

theorem eval_rename_commutes_combinatorial_weight_encoding {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (w : ι → ℤ) (l : tower_double_exp_bound.entropy_method_data ι κ φ s) :
    eval (fun a => w (e.symm a)) (eval_rename_map e ρ u i l) = eval_weighted_map ρ u i w l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u' <;> simp only [eval_rename_map, eval_weighted_map] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

theorem eq_combinatorial_weight_encoding (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (tower_double_exp_bound.bound_index ι n s k + 1)) (l : tower_double_exp_bound.entropy_method_data ι κ φ s) :
    tower_double_exp_bound.eval_sum_type_case (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l = eval_weighted_map ρ u i
        (fun m => (g m : ℤ)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  all_goals first
    | rfl
    | (simp only [evaluation_map_hilbert_nullstellensatz_core, eval_weighted_map]; split_ifs <;> rfl)

theorem congruent_mod_pow_combinatorial_weight_encoding (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s)
    (hρ : ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)) (l : tower_double_exp_bound.entropy_method_data ι κ φ s) :
    eval_weighted_map ρ u i z l ≡ tower_double_exp_bound.eval_sum_type_case (s := s) (k := k) n z ρ u (.inr (.inl i)) l [ZMOD (p : ℤ) ^
                      n] := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  · exact Int.ModEq.refl _
  · exact Int.modEq_zero_iff_dvd.2 (hρ c)
  · exact Int.ModEq.refl _
  · simp only [eval_weighted_map, tower_double_exp_bound.eval_sum_type_case]
    split_ifs <;> exact Int.ModEq.refl _
  · exact Int.ModEq.refl _

theorem eval_independent_of_index_order (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {i j : Fin s} (h : j ≤ i) (l : tower_double_exp_bound.entropy_method_data ι κ φ s) (hl : l ∈ (tower_double_exp_bound.filtered_prefix_subset κ j :
        Finset (tower_double_exp_bound.entropy_method_data ι κ φ s))) :
    tower_double_exp_bound.eval_sum_type_case (s := s) (k := k) n z ρ u (.inr (.inl j)) l = tower_double_exp_bound.eval_sum_type_case (s := s)
        (k := k) n z ρ u (.inr
        (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u'
  all_goals first
    | rfl
    | (simp [tower_double_exp_bound.filtered_prefix_subset] at hl; simp [tower_double_exp_bound.eval_sum_type_case, hl, hl.trans h])

theorem eval_unit_equals_inr_inl (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (l : tower_double_exp_bound.entropy_method_data ι κ φ s) (hl : l ∈ (tower_double_exp_bound.special_elements_subset κ : Finset
        (tower_double_exp_bound.entropy_method_data ι κ φ s))) :
    tower_double_exp_bound.eval_sum_type_case (s := s) (k := k) n z ρ u (.inl ()) l = tower_double_exp_bound.eval_sum_type_case (s := s) (k :=
        k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u' <;> simp [tower_double_exp_bound.special_elements_subset] at hl <;> rfl

theorem eval_congruence_mod_p_pow (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
    {y' : tower_double_exp_bound.number_field_height ι s (tower_double_exp_bound.bound_index ι n s k) → tower_double_exp_bound.entropy_method_data ι κ φ s → ℤ} (hy :
        tower_double_exp_bound.pointwise_congruence_mod_p_n p n y' (tower_double_exp_bound.eval_sum_type_case (s := s) (k := k) n z ρ u))
    {v w : tower_double_exp_bound.number_field_height ι s (tower_double_exp_bound.bound_index ι n s k)} {l : tower_double_exp_bound.entropy_method_data ι κ φ s}
    (h : tower_double_exp_bound.eval_sum_type_case (s := s) (k := k) n z ρ u v l = tower_double_exp_bound.eval_sum_type_case (s := s) (k := k)
        n z ρ u w l) :
    y' v l ≡ y' w l [ZMOD (p : ℤ) ^ tower_double_exp_bound.color_assignment ι κ φ n s l] :=
  ((hy v l).trans (by rw [h]; exact (hy w l).symm)).of_dvd (pow_dvd_pow _ (le_n_combinatorial_weight_encoding hn l))

end spec

section sz_and_log_bounds

private theorem inv_twelve_k_sq_positive {k : ℕ} (hk : 1 ≤ k) : 0 < tower_double_exp_bound.inv_twelve_k_sq k := by
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
  unfold tower_double_exp_bound.inv_twelve_k_sq
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos transition_matrix_existence 2))

private theorem opaque_fn_over_k_sq_le_one {k : ℕ} (hk : 1 ≤ k) : tower_double_exp_bound.inv_twelve_k_sq k / (k : ℝ) ^ 2 ≤ 1 := by
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ from_membership
  rw [div_le_one (by linarith)]
  unfold tower_double_exp_bound.inv_twelve_k_sq
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

theorem opaque_fn_monotone_in_j {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : tower_double_exp_bound.geometric_term k s 1 ≤
    tower_double_exp_bound.geometric_term k s j := by
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
  unfold tower_double_exp_bound.geometric_term
  rw [if_neg one_ne_zero, if_neg (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by unfold tower_double_exp_bound.k_sq_plus_k_recursive_bound_estimates; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (inv_twelve_k_sq_positive hk).le (sq_nonneg _)) (opaque_fn_over_k_sq_le_one hk) (by omega)

end sz_and_log_bounds

end multivariate_polynomial_homogeneous.combinatorial_weight_encoding
