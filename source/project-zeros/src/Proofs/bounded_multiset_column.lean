module

public import Proofs.spectral_approximation_main

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.bounded_multiset_column_operations

def parameter_constraints_modular_lift_approximations (r₁ r₂ N : ℕ) (M : Multiset (ℕ × ℕ)) : Prop := (∀ t ∈ M, t.1 ≤ r₁ ∧ t.2 ≤ r₂) ∧ Multiset.card M ≤ N

theorem bounded_multiset_intro {r₁ r₂ N : ℕ} {S : Multiset (ℕ × ℕ)} (h1 : ∀ t ∈ S, t.1 ≤ r₁ ∧ t.2 ≤ r₂)
    (h2 : Multiset.card S ≤ N) : parameter_constraints_modular_lift_approximations r₁ r₂ N S :=
  And.intro h1 h2

def Sub_scaled (c k : ℕ) : Multiset (ℕ × ℕ) := (Multiset.range k).map fun j => (c, j + 1)

theorem column_multiset_zero (c : ℕ) : Sub_scaled c 0 = 0 := by simp [Sub_scaled]

theorem column_multiset_succ (c k : ℕ) : Sub_scaled c (k + 1) = (c, k + 1) ::ₘ Sub_scaled c k := by
  simp [Sub_scaled, Multiset.range_succ]

theorem column_multiset_card (c k : ℕ) : Multiset.card (Sub_scaled c k) = k := by simp [Sub_scaled]

theorem bounded_cons_preserved {r₁ r₂ a b : ℕ} {S : Multiset (ℕ × ℕ)} (ha : a ≤ r₁) (hb : b ≤ r₂)
    (hS : ∀ u ∈ S, u.1 ≤ r₁ ∧ u.2 ≤ r₂) : ∀ u ∈ (a, b) ::ₘ S, u.1 ≤ r₁ ∧ u.2 ≤ r₂ := by
  intro u hu
  rcases Multiset.mem_cons.1 hu with rfl | hu
  · exact ⟨ha, hb⟩
  · exact hS u hu

theorem bounded_add_preserved {r₁ r₂ : ℕ} {S T : Multiset (ℕ × ℕ)} (hS : ∀ u ∈ S, u.1 ≤ r₁ ∧ u.2 ≤ r₂)
    (hT : ∀ u ∈ T, u.1 ≤ r₁ ∧ u.2 ≤ r₂) : ∀ u ∈ S + T, u.1 ≤ r₁ ∧ u.2 ≤ r₂ := by
  intro u hu
  rcases Multiset.mem_add.1 hu with hu | hu
  · exact hS u hu
  · exact hT u hu

theorem column_multiset_bounded {r₁ r₂ c k : ℕ} (hc : c ≤ r₁) (hk : k ≤ r₂) :
    ∀ u ∈ Sub_scaled c k, u.1 ≤ r₁ ∧ u.2 ≤ r₂ := by
  intro u hu
  simp only [Sub_scaled, Multiset.mem_map, Multiset.mem_range] at hu
  obtain ⟨j, hj, rfl⟩ := hu
  exact ⟨hc, show j + 1 ≤ r₂ by omega⟩

theorem lift_fiber_construction {r₁ r₂ N : ℕ} {δ : ℝ} {φ : Multiset (ℕ × ℕ) → ℝ}
    (bound_add_diophantine_approximation_bounds_7 : ∀ M t, parameter_constraints_modular_lift_approximations r₁ r₂ N (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (X : Multiset (ℕ × ℕ)) (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (c : ℕ) (hc : c ≤ r₁) (k : ℕ)
    (hk : k ≤ r₂) (hN : Multiset.card X + k ≤ N) : φ X ≤ φ (X + Sub_scaled c k) + k * δ := by
  induction k with
  | zero => simp [column_multiset_zero]
  | succ k ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := bound_add_diophantine_approximation_bounds_7 (X + Sub_scaled c k) (c, k + 1)
      (bounded_multiset_intro (bounded_cons_preserved hc hk (bounded_add_preserved hX (column_multiset_bounded hc (by omega))))
        (by simp only [Multiset.card_cons, Multiset.card_add, column_multiset_card]; omega))
    rw [column_multiset_succ, Multiset.add_cons]
    push_cast
    linarith

theorem shift {r₁ r₂ N : ℕ} {δ : ℝ} {φ : Multiset (ℕ × ℕ) → ℝ}
    (bound_add_diophantine_approximation_bounds_7 : ∀ M t, parameter_constraints_modular_lift_approximations r₁ r₂ N (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (lin_diff_eq : ∀ M t, parameter_constraints_modular_lift_approximations r₁ r₂ N (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, parameter_constraints_modular_lift_approximations r₁ r₂ N ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ)
    (c : ℕ) (hc : c + 1 ≤ r₁) (k : ℕ) (hk : k + 1 ≤ r₂) (X : Multiset (ℕ × ℕ))
    (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (hN : Multiset.card X + k + 3 ≤ N) :
    φ ((c + 1, k + 1) ::ₘ (X + Sub_scaled c k)) ≤ φ (X + Sub_scaled c (k + 1)) + (k + 3) * δ := by
  induction k generalizing X with
  | zero =>
    have h1 := bound_add_diophantine_approximation_bounds_7 ((c + 1, 1) ::ₘ X) (c, 0)
      (bounded_multiset_intro (bounded_cons_preserved (by omega) (by omega) (bounded_cons_preserved hc (by omega) hX))
        (by simp only [Multiset.card_cons]; omega))
    have h2 := hswap X c 0
      (bounded_multiset_intro (bounded_cons_preserved hc hk (bounded_cons_preserved (by omega) (by omega) hX))
        (by simp only [Multiset.card_cons]; omega))
    have h3 := lin_diff_eq ((c, 1) ::ₘ X) (c + 1, 0)
      (bounded_multiset_intro (bounded_cons_preserved hc (by omega) (bounded_cons_preserved (by omega) (by omega) hX))
        (by simp only [Multiset.card_cons]; omega)) (Or.inr rfl)
    rw [Multiset.cons_swap] at h1
    rw [column_multiset_succ]
    simp only [column_multiset_zero, add_zero, Multiset.add_cons, Nat.cast_zero, zero_add] at h1 h2 h3 ⊢
    linarith
  | succ k ih =>
    have theta_series_eq := hswap (X + Sub_scaled c k) c (k + 1)
      (bounded_multiset_intro (bounded_cons_preserved hc hk (bounded_cons_preserved (by omega) (by omega)
        (bounded_add_preserved hX (column_multiset_bounded (by omega) (by omega)))))
        (by simp only [Multiset.card_cons, Multiset.card_add, column_multiset_card]; omega))
    have hi := ih (by omega) ((c, k + 1 + 1) ::ₘ X) (bounded_cons_preserved (by omega) hk hX)
      (by simp only [Multiset.card_cons]; omega)
    have e1 : X + Sub_scaled c (k + 1) = (c, k + 1) ::ₘ (X + Sub_scaled c k) := by
      rw [column_multiset_succ, Multiset.add_cons]
    have e2 : ((c, k + 1 + 1) ::ₘ X) + Sub_scaled c k = (c, k + 1 + 1) ::ₘ (X + Sub_scaled c k) :=
      Multiset.cons_add _ _ _
    have eval_rename_sum_inr_eq_aeval_map : ((c, k + 1 + 1) ::ₘ X) + Sub_scaled c (k + 1) = X + Sub_scaled c (k + 1 + 1) := by
      rw [Multiset.cons_add, column_multiset_succ c (k + 1), Multiset.add_cons]
    rw [e2, eval_rename_sum_inr_eq_aeval_map] at hi
    rw [e1]
    push_cast at hi ⊢
    linarith

theorem restrict_parameters_to_smaller_exponent {r₁ r₂ N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {φ : Multiset (ℕ × ℕ) → ℝ}
    (bound_add_diophantine_approximation_bounds_7 : ∀ M t, parameter_constraints_modular_lift_approximations r₁ r₂ N (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (lin_diff_eq : ∀ M t, parameter_constraints_modular_lift_approximations r₁ r₂ N (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, parameter_constraints_modular_lift_approximations r₁ r₂ N ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ)
    (c : ℕ) (hc : c + 1 ≤ r₁) (b : ℕ) (hb : b ≤ r₂) (X : Multiset (ℕ × ℕ))
    (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (hN : Multiset.card X + b + 2 ≤ N) :
    φ (X + Sub_scaled (c + 1) b) ≤ φ (X + Sub_scaled c b) + b * (b + 2) * δ := by
  induction b generalizing X with
  | zero => simp [column_multiset_zero]
  | succ b ih =>
    have hi := ih (by omega) ((c + 1, b + 1) ::ₘ X) (bounded_cons_preserved hc hb hX)
      (by simp only [Multiset.card_cons]; omega)
    have hs := shift bound_add_diophantine_approximation_bounds_7 lin_diff_eq hswap c hc b hb X hX (by omega)
    have e : ((c + 1, b + 1) ::ₘ X) + Sub_scaled c b = (c + 1, b + 1) ::ₘ (X + Sub_scaled c b) :=
      Multiset.cons_add _ _ _
    rw [e] at hi
    rw [column_multiset_succ (c + 1) b, Multiset.add_cons, ← Multiset.cons_add]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hδ]

theorem reduce_first_coord_to_zero {r₁ r₂ N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {φ : Multiset (ℕ × ℕ) → ℝ}
    (bound_add_diophantine_approximation_bounds_7 : ∀ M t, parameter_constraints_modular_lift_approximations r₁ r₂ N (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (lin_diff_eq : ∀ M t, parameter_constraints_modular_lift_approximations r₁ r₂ N (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, parameter_constraints_modular_lift_approximations r₁ r₂ N ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ)
    (b : ℕ) (hb : b ≤ r₂) (X : Multiset (ℕ × ℕ)) (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂)
    (hN : Multiset.card X + b + 2 ≤ N) (c : ℕ) (hc : c ≤ r₁) :
    φ (X + Sub_scaled c b) ≤ φ (X + Sub_scaled 0 b) + c * (b * (b + 2)) * δ := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 := restrict_parameters_to_smaller_exponent hδ bound_add_diophantine_approximation_bounds_7 lin_diff_eq hswap c hc b hb X hX hN
    have h2 := ih (by omega)
    push_cast
    nlinarith

theorem clear {r₁ r₂ N : ℕ} {δ : ℝ} {φ : Multiset (ℕ × ℕ) → ℝ}
    (lin_diff_eq : ∀ M t, parameter_constraints_modular_lift_approximations r₁ r₂ N (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (X : Multiset (ℕ × ℕ)) (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (b : ℕ) (hb : b ≤ r₂)
    (hN : Multiset.card X + b ≤ N) : φ (X + Sub_scaled 0 b) ≤ φ X + b * δ := by
  induction b with
  | zero => simp [column_multiset_zero]
  | succ b ih =>
    have h1 := lin_diff_eq (X + Sub_scaled 0 b) (0, b + 1)
      (bounded_multiset_intro (bounded_cons_preserved (Nat.zero_le _) hb (bounded_add_preserved hX (column_multiset_bounded (Nat.zero_le _)
        (by omega)))) (by simp only [Multiset.card_cons, Multiset.card_add, column_multiset_card]; omega))
      (Or.inl rfl)
    have h2 := ih (by omega) (by omega)
    rw [column_multiset_succ, Multiset.add_cons]
    push_cast
    linarith

theorem add_corner_bound {r₁ r₂ n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {φ : Multiset (ℕ × ℕ) → ℝ}
    (bound_add_diophantine_approximation_bounds_7 : ∀ M t, parameter_constraints_modular_lift_approximations r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (lin_diff_eq : ∀ M t, parameter_constraints_modular_lift_approximations r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) →
      φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, parameter_constraints_modular_lift_approximations r₁ r₂ (n + r₂ + 1) ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ)
    (X : Multiset (ℕ × ℕ)) (hX : ∀ u ∈ X, u.1 ≤ r₁ ∧ u.2 ≤ r₂) (hN : Multiset.card X + 1 ≤ n) :
    φ ((r₁, r₂) ::ₘ X) ≤ φ X + 4 * (r₁ + 1) * (r₂ + 1) ^ 2 * δ := by
  have hr1 : (0 : ℝ) ≤ r₁ := Nat.cast_nonneg _
  have norm_inv_two_real_le_one : (0 : ℝ) ≤ r₂ := Nat.cast_nonneg _
  by_cases h0 : r₁ = 0 ∨ r₂ = 0
  · have h := lin_diff_eq X (r₁, r₂) (bounded_multiset_intro (bounded_cons_preserved le_rfl le_rfl hX)
      (by simp only [Multiset.card_cons]; omega)) h0
    have hC : (1 : ℝ) ≤ 4 * (r₁ + 1) * (r₂ + 1) ^ 2 := by
      nlinarith [mul_nonneg hr1 norm_inv_two_real_le_one, mul_nonneg norm_inv_two_real_le_one norm_inv_two_real_le_one, mul_nonneg hr1 (mul_nonneg norm_inv_two_real_le_one norm_inv_two_real_le_one)]
    nlinarith [mul_nonneg (sub_nonneg.2 hC) hδ]
  · push_neg at h0
    obtain ⟨c, rfl⟩ : ∃ c, r₁ = c + 1 := ⟨r₁ - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, r₂ = k + 1 := ⟨r₂ - 1, by omega⟩
    have hf := lift_fiber_construction bound_add_diophantine_approximation_bounds_7 ((c + 1, k + 1) ::ₘ X) (bounded_cons_preserved le_rfl le_rfl hX) c (by omega) k
      (by omega) (by simp only [Multiset.card_cons]; omega)
    rw [Multiset.cons_add] at hf
    have hs := shift bound_add_diophantine_approximation_bounds_7 lin_diff_eq hswap c le_rfl k le_rfl X hX (by omega)
    have hd := reduce_first_coord_to_zero hδ bound_add_diophantine_approximation_bounds_7 lin_diff_eq hswap (k + 1) le_rfl X hX (by omega) c (by omega)
    have hc := clear lin_diff_eq X hX (k + 1) le_rfl (by omega)
    push_cast at hd hc ⊢
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h_deg : (0 : ℝ) ≤ 4 * ((c : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 1) ^ 2 -
        ((k : ℝ) + ((k : ℝ) + 3) + (c : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 1 + 2)) + ((k : ℝ) + 1)) := by
      nlinarith [mul_nonneg hc0 (sq_nonneg ((k : ℝ) + 2)), sq_nonneg (k : ℝ)]
    nlinarith [mul_nonneg h_deg hδ]

theorem smul_corner_bound (r₁ r₂ n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (φ : Multiset (ℕ × ℕ) → ℝ) (h0 : φ 0 = 0)
    (bound_add_diophantine_approximation_bounds_7 : ∀ M t, parameter_constraints_modular_lift_approximations r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + δ)
    (lin_diff_eq : ∀ M t, parameter_constraints_modular_lift_approximations r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) → φ (t ::ₘ M) ≤ φ M + δ)
    (hswap : ∀ M i j, parameter_constraints_modular_lift_approximations r₁ r₂ (n + r₂ + 1) ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + δ) :
    φ (n • {(r₁, r₂)}) ≤ 4 * n * (r₁ + 1) * (r₂ + 1) ^ 2 * δ := by
  have key : ∀ m, m ≤ n →
      φ (Multiset.replicate m (r₁, r₂)) ≤ m * (4 * (r₁ + 1) * (r₂ + 1) ^ 2 * δ) := by
    intro m
    induction m with
    | zero => intro _; simp [h0]
    | succ m ih =>
      intro hm
      have h1 := add_corner_bound hδ bound_add_diophantine_approximation_bounds_7 lin_diff_eq hswap (Multiset.replicate m (r₁, r₂))
        (fun u hu => by rw [Multiset.eq_of_mem_replicate hu]; exact ⟨le_rfl, le_rfl⟩)
        (by rw [Multiset.card_replicate]; omega)
      have h2 := ih (by omega)
      rw [Multiset.replicate_succ]
      push_cast
      linarith
  rw [Multiset.nsmul_singleton]
  exact (key n le_rfl).trans_eq (by ring)

end spectral_character_approximation.bounded_multiset_column_operations

end
