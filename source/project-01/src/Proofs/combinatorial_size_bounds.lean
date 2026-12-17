import Proofs.diophantine_complexity_bounds
import Proofs.eigenvalue_transfer
import Proofs.exp_growth_bounds

namespace bounded_height_framework_2.adelic_transcendence_setup
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions hilbert_nullstellensatz_core hilbert_nullstellensatz_core.transcendence_size_parameter
open hilbert_nullstellensatz_core.conditions (quartic_polynomial_bound power_bound_ideal_membership_bounds growth_factor_real_power_bound)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}

theorem node_type_cardinality_bound (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 1 ≤ a) :
    Fintype.card (compatible_norm_map_structure ι κ φ s) ≤ (2 * s + 3) * a := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  nlinarith [Nat.mul_le_mul_left s hφ, Nat.mul_le_mul_left s hι]

theorem card_iterated_bound (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 1 ≤ a)
    (hn : 0 < n) : Fintype.card (tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) ≤ (2 * s + 3) * a * n := by
  have dep : ∀ l, node_weight_hilbert_nullstellensatz_core ι κ φ n s l ≤ n := fun l => by unfold node_weight_hilbert_nullstellensatz_core; split <;> omega
  have h := Fintype.card_le_of_injective
    (fun v : tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s) => (v.1.1, (⟨v.1.2, lt_of_lt_of_le v.2 (dep _)⟩ : Fin n))) (by
      rintro ⟨⟨l, i⟩, hi⟩ ⟨⟨l', j⟩, hj⟩ h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl)
  rw [Fintype.card_prod, Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right n (node_type_cardinality_bound hι hκ hφ ha))
end

theorem card_exponential_bound {k s d n : ℕ} (hk : 1 ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    weighted_degree_support.bound_d_n_M d n (ceil_ratio_k k s) ≤ (2 * k + 2) ^ (n + (4 * s + 15) * n) := by
  have h₁ : (n - 1).factorial ≤ (2 * k + 2) ^ n :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have h₂ : n * d * ceil_ratio_k k s ≤ (2 * k + 2) ^ (4 * s + 14) := by
    rw [ceil_ratio_closed_form k s hk]
    calc _ ≤ (2 * k + 2) * (2 * k + 2) * ((2 * k + 2) * (2 * k + 2) ^ (4 * s + 11)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul (by omega) (power_bound_ideal_membership_bounds hk le_rfl))
      _ = _ := by rw [← pow_succ', mul_assoc, ← pow_succ', ← pow_succ']
  have h₃ : 2 * n * d * ceil_ratio_k k s + 1 ≤ (2 * k + 2) ^ (4 * s + 15) := by
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * s + 14) := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_right ((2 * k + 2) ^ (4 * s + 14)) (show 4 ≤ 2 * k + 2 by omega)
    rw [mul_assoc 2 n, mul_assoc 2, show 4 * s + 15 = 4 * s + 14 + 1 from rfl, pow_succ']
    omega
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₃ _)

theorem block_count_exponential_upper_bound {k s d n a : ℕ} (hk : 1 ≤ k) (hd : d ≤ a) :
    block_count_with_ceil d n k s ≤ (2 * k + 2) ^ ((4 * s + 14) * 3 ^ (n * a)) := by
  have h₁ : block_count_with_ceil d n k s ≤ recursive_bound (n * a) (ceil_ratio_k k s) := fiber_nonempty_under_nonvanishing.1 (n * d) (n * a) _ _ (Nat.mul_le_mul_left n hd) le_rfl
  have h₂ : 8 * ceil_ratio_k k s + 8 ≤ (2 * k + 2) ^ (4 * s + 14) := by
    have hX := Nat.mul_le_mul_left k (power_bound_ideal_membership_bounds (s := s) hk le_rfl)
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * s + 11) := Nat.one_le_pow _ _ (by omega)
    have h3 : 8 * k + 8 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 8 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2 + 16 * k) := by ring
      omega
    rw [ceil_ratio_closed_form k s hk, show 4 * s + 14 = 3 + (4 * s + 11) by ring, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right _ h3)
    rw [add_mul, mul_assoc 8 k]
    omega
  rw [pow_mul]
  exact (h₁.trans (fiber_nonempty_under_nonvanishing.2 _ _)).trans (Nat.pow_le_pow_left h₂ _)

theorem log_bound_on_opaque_function {a k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ a) :
    Real.log ((block_count_with_ceil d n k s + 2) * (k + 1)) ≤ (((2 * k + 2) ^ (n * a + 4) : ℕ) : ℝ) := by
  have hg := block_count_exponential_upper_bound (s := s) (n := n) hk hd
  have hG : (4 * s + 14) * 3 ^ (n * a) + 2 ≤ (2 * k + 2) ^ (n * a + 3) := by
    have h1 : 1 ≤ 3 ^ (n * a) := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 4 * s + 16 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 24 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2) := by ring
      omega
    calc _ ≤ 3 ^ (n * a) * (4 * s + 16) := by nlinarith
      _ ≤ (2 * k + 2) ^ (n * a) * (2 * k + 2) ^ 3 := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) h3
      _ = _ := (pow_add _ _ _).symm
  generalize (4 * s + 14) * 3 ^ (n * a) = G at hg hG
  have h₁ : (block_count_with_ceil d n k s + 2) * (k + 1) ≤ (2 * k + 2) ^ (G + 2) := by
    have h1 : 1 ≤ (2 * k + 2) ^ G := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_left ((2 * k + 2) ^ G) (show 4 ≤ 2 * k + 2 by omega)
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h₂ : ((block_count_with_ceil d n k s : ℝ) + 2) * (k + 1) ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (G + 2) := by exact_mod_cast h₁
  have h₃ : Real.log ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := Real.log_le_self (Nat.cast_nonneg _)
  refine (Real.log_le_log (by positivity) h₂).trans ?_
  rw [Real.log_pow, show n * a + 4 = n * a + 3 + 1 from rfl, pow_succ, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.2 hG) h₃ (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem main_combinatorial_bound_diophantine_complexity_bounds [size_bound_class] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k E : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 1 ≤ a) (hak : a ≤ k)
    (quadratic_form_real_part_nonnegativity : 0 < n) (hn : n ≤ k) (hs : s ≤ k) (hR : size_bound_class.sz k = (2 * k + 2) ^ E)
    (hE : (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2) ≤ E)
    (depth_bound_hypothesis : cycle_depth_indicator ι n s k ≤ weighted_degree_support.bound_d_n_M (Fintype.card ι) n (ceil_ratio_k k s)) : good_state_structure ι κ φ n s k := by
  have hk : 1 ≤ k := ha.trans hak
  have q := quartic_polynomial_bound k
  have hX := power_bound_ideal_membership_bounds (s := s) hk le_rfl
  have hg := depth_bound_hypothesis.trans (card_exponential_bound hk (hι.trans hak) hn)
  have hw : s + ((n + (4 * s + 15) * n + 1) * a + 2) + n * a + 18 + 4 * s ≤ E := by
    have h₁ : a ≤ n * a := Nat.le_mul_of_pos_left a quadratic_form_real_part_nonnegativity
    have h₂ : (4 * s + 14) * ((2 * s + 3) * a * n) = (n + (4 * s + 15) * n) * a + 2 * (n * a) +
      (8 * s ^ 2 + 36 * s + 24) * (n * a) := by ring
    rw [add_mul _ 1]
    omega
  have he : 4 * (s + 1) + (4 * s + 11) + (4 * s + 11 + 1) * ((2 * s + 3) * a * n) < E := by
    have := Nat.mul_le_mul_right ((2 * s + 3) * a * n) (show 4 * s + 11 + 1 ≤ 4 * s + 14 by omega)
    omega
  clear hE depth_bound_hypothesis
  generalize n + (4 * s + 15) * n = G at hg hw
  have w_analytic_at : G + 1 ≤ (G + 1) * a := Nat.le_mul_of_pos_right _ ha
  have up : ∀ {e : ℕ}, e ≤ E → (2 * k + 2) ^ e ≤ size_bound_class.sz k := fun h =>
    hR ▸ Nat.pow_le_pow_right (by omega) h
  have one : ∀ e : ℕ, 1 ≤ (2 * k + 2) ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have four : ∀ e : ℕ, 4 * (2 * k + 2) ^ e ≤ (2 * k + 2) ^ (e + 1) := fun e => by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have hg1 : cycle_depth_indicator ι n s k + 1 ≤ (2 * k + 2) ^ (G + 1) := by
    have := four G
    have := one G
    omega
  have h_pos_x : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le two_pos (denominator_at_least_two k s hk))
  have four_a_sq_bound := (Nat.mul_le_mul_left 4 hX).trans (four _)
  refine ⟨hs, positive_hilbert_nullstellensatz_core_3 k s hk, ?_, ?_, ?_, ?_, ?_⟩
  · have hB : (1 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2 * k + 2 by omega)
    have hB0 : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := one_pos.trans hB
    have hθ : 1 / ((2 * k + 2 : ℕ) : ℝ) ^ (4 * s + 11 + 1) ≤ base_scale_factor k s / 2 := by
      rw [formula_hilbert_nullstellensatz_core k s hk, div_div]
      refine one_div_le_one_div_of_le (mul_pos h_pos_x two_pos) ?_
      have h4 : (4 : ℝ) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤
          ((2 * k + 2 : ℕ) : ℝ) ^ (4 * s + 11 + 1) := by exact_mod_cast four_a_sq_bound
      linarith
    have hc := Nat.mul_le_mul_left (4 * s + 11 + 1) (card_iterated_bound (s := s) hι hκ hφ ha quadratic_form_real_part_nonnegativity)
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hθ _)
    rw [hR, Nat.cast_pow, div_pow, one_pow, ← pow_mul, div_lt_div_iff₀ (pow_pos hB0 _) (pow_pos hB0 _), one_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (growth_factor_real_power_bound hk le_rfl) (pow_pos hB0 _).le) ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ hB (by omega)
  · rw [formula_hilbert_nullstellensatz_core k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ h_pos_x]
    have h3 : 3 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ size_bound_class.sz k :=
      (Nat.mul_le_mul_right _ (by norm_num)).trans (four_a_sq_bound.trans (up (by omega)))
    exact_mod_cast h3
  · exact lt_of_lt_of_le (by omega) (hg1.trans (up (by omega)))
  · have h_k_le_d : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have nonvanishing_log_representation := log_bound_on_opaque_function           (n := n) hk hs hι
    have heq : inverse_twelve_k_sq k / k * (size_bound_class.sz k : ℝ) = (size_bound_class.sz k : ℝ) / (12 * (k : ℝ) ^ 3) := by unfold inverse_twelve_k_sq; field_simp
    have h₁ : (k + 1) * (2 * k + 2)   ^ (n * a + 4) ≤ (2 * k + 2) ^ (n * a + 4 + 1) := by
      rw [pow_succ' _ (n * a + 4)]
      exact Nat.mul_le_mul_right _    (by omega)
    have h₂ : ((k + 1) * (2 * k +     2) ^ (n * a + 4) + 2) * (12 * k ^ 3) ≤ size_bound_class.sz k := by
      have h4 := four (n * a + 4 +    1)
      have h1 := one (n * a + 4 +     1)
      refine le_trans ?_ (up (e :=    n * a + 4 + 1 + 1 + 4) (by omega))
      rw [pow_add _ (n * a + 4 + 1    + 1)]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h₃ : (((k : ℝ) + 1) * (((2   * k + 2) ^ (n * a + 4) : ℕ) : ℝ) + 2) * (12 * (k : ℝ) ^ 3) ≤ size_bound_class.sz k := by
      exact_mod_cast h₂
    rw [heq, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h₃
    gcongr
  · have h₁ : (k + 2) ^ s ≤ (2 * k + 2) ^ s := Nat.pow_le_pow_left (by omega) _
    have h₂ : (cycle_depth_indicator ι n s k + 1) ^ Fintype.card ι ≤ (2 * k + 2) ^ ((G + 1) * a) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left hg1 _).trans (Nat.pow_le_pow_right (one _) hι)
    have h₃ := four ((G + 1) * a)
    have h₄ := four ((G + 1) * a + 1)
    have h₅ := one ((G + 1) * a)
    refine le_trans ?_ (up (e := s + ((G + 1) * a + 2)) (by omega))
    rw [pow_add _ s]
    exact Nat.mul_le_mul h₁ (le_trans (by omega) h₄)

@[reducible] def mk_size_bound_instance (a s n : ℕ) : size_bound_class where
  sz := tower_exponent_fn a s n
  sigma_tendsto_at_top k := ((sz_bound_construct 0).sigma_tendsto_at_top k).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exists_floor_interval d n M := min (weighted_degree_support.bound_d_n_M d n M) (scaled_recursive_bound d n M)
  block_count_ceil_ratio_bound _ _ _ := min_le_right _ _

theorem size_bound_instance_satisfies_membership_transfer (a s n : ℕ) (h : weighted_degree_support.auxiliary_vanishing_condition_B weighted_degree_support.bound_d_n_M) : @transcendence_size_parameter.main_rank_bound (mk_size_bound_instance a s n) := by
  intro d n M
  simpa only [size_bound_class.exists_floor_interval] using nat_property_transfer_eigenvalue_invariance 0 h d n M

theorem trivial_implication_wrapper : main_implication_final := by
  intro hS F hF ι κ φ _ _ _ n s a k hι hκ hφ ha hak hn hnk hs
  letI := mk_size_bound_instance a s n
  have cubic_growth_dominance : good_state_structure ι κ φ n s k :=
    main_combinatorial_bound_diophantine_complexity_bounds hι hκ hφ ha hak hn hnk hs (E := (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2)) rfl le_rfl
      (min_le_left (weighted_degree_support.bound_d_n_M (Fintype.card ι) n (ceil_ratio_k k s)) (scaled_recursive_bound (Fintype.card ι) n (ceil_ratio_k k s)))
  refine bounded_covering_property_transcendence_size_parameter (size_bound_instance_satisfies_membership_transfer a s n hS) (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk cubic_growth_dominance
    fun x wf hτ => hF _ ((2 * s + 3) * a * n) wf hτ ?_
  show Fintype.card (compatible_norm_map_structure ι κ φ s) * n ≤ _
  exact Nat.mul_le_mul_right n (node_type_cardinality_bound hι hκ hφ ha)

end bounded_height_framework_2.adelic_transcendence_setup
