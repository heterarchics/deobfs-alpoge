import Proofs.diophantine_complexity_bounds
import Proofs.valid_weighted_assignment
import Proofs.family_reindex_expansion
import Proofs.admissible_approximation_framework
import Proofs.filtration_submodule_def
import Proofs.witt_filtration_frobenius
import Proofs.graded_ideal_membership
import Proofs.witt_vector_filtration
import Proofs.sieve_parameter_inequalities
import Proofs.graded_ideal_witt_constructions
import Proofs.witt_vector_evaluation
import Proofs.finsupp_weight_bounds
import Proofs.witt_vector_variables
import Proofs.expression_node_count
import Proofs.submodule_weight_bounds
import Proofs.tau_upper_bound
import Proofs.hilbert_nullstellensatz_core
import Proofs.parametric_integral_rename
import Proofs.size_parameter_config
import Proofs.iterated_power_growth_bound
import Proofs.bounded_height_growth_framework
import Proofs.base_case_lift_transfer
import Proofs.cell_measurable_ops
import Proofs.transference_struct
import Proofs.indexed_element_transference
import Proofs.graded_index_bound_transference
import Proofs.schwarz_lemma_nullstellensatz
import Proofs.hilbert_nullstellensatz_scale_factor
import Proofs.alg_hom_submodule_membership
import Proofs.scaled_monomial_transform
import Proofs.witt_vector_endomorphism
import Proofs.house_value_properties
import Proofs.house_function_bounds
import Proofs.algebraic_height_properties
import Proofs.monomial_degree_bounds
import Proofs.house_bound_embeddings
import Proofs.height_log_norm_identity
import Proofs.ideal_factor_multiplicity
import Proofs.log_height_subadditive
import Proofs.constant_shift_index
import Proofs.smooth_curve_polynomials
import Proofs.witt_vector_valuation_rename
import Proofs.witt_congruence_pair
import Proofs.pair_smooth_curve_def
import Proofs.valuation_measure_bounds
import Proofs.homogeneous_poly_involution
import Proofs.weight_bound_inductive_estimates
import Proofs.parameter_size_bounds
import Proofs.inequality_chain_bound
import Proofs.sieve_inequality_chain
import Proofs.energy_zeta_bound
import Proofs.sieve_zeta_multiplicative
import Proofs.polynomial_inequality_chain
import Proofs.sieve_separation_bound
import Proofs.prime_interval_power_bound
import Proofs.opaque_prop_instance
import Proofs.power_bound_geometric_decay
import Proofs.monotone_bounded_height
import Proofs.schanuel_sieving_mono
import Proofs.valuation_approximation_framework
import Proofs.polynomial_vanishing_bounds
import Proofs.polynomial_exponential_bounds

namespace bounded_height_framework.adelic_transcendence_setup
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions hilbert_nullstellensatz_core hilbert_nullstellensatz_core.transcendence_size_parameter
open hilbert_nullstellensatz_core.field_structure_field_extension_transfer (quartic_polynomial_inequality exponential_bound_inequality_ideal_membership_bounds real_exponential_bound)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}

theorem card_finite_construction_bound (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a)
    (ha : 1 ≤ a) :
    Fintype.card (diagram_energy_bounds ι κ φ s) ≤ (2 * s + 3) * a := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  nlinarith [Nat.mul_le_mul_left s hφ, Nat.mul_le_mul_left s hι]

theorem card_iterated_construction_bound (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a)
    (ha : 1 ≤ a)
    (hn : 0 < n) : Fintype.card (tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) ≤ (2 * s + 3) * a * n := by
  have dep : ∀ l, node_weight_hilbert_nullstellensatz_core ι κ φ n s l ≤ n := fun l => by unfold node_weight_hilbert_nullstellensatz_core; split <;> omega
  have h := Fintype.card_le_of_injective
    (fun v : tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s) => (v.1.1, (⟨v.1.2, lt_of_lt_of_le v.2 (dep _)⟩ : Fin n))) (by
      rintro ⟨⟨l, i⟩, hi⟩ ⟨⟨l', j⟩, hj⟩ h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl)
  rw [Fintype.card_prod, Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right n (card_finite_construction_bound hι hκ hφ ha))
end

theorem polynomial_degree_exponential_bound_diophantine_complexity_bounds {k s d n : ℕ} (hk : 1 ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    weighted_degree_support.bound_d_n_M d n (ceil_ratio_k k s) ≤ (2 * k + 2) ^ (n + (4 * s + 15) * n) := by
  have h₁ : (n - 1).factorial ≤ (2 * k + 2) ^ n :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
  have h₂ : n * d * ceil_ratio_k k s ≤ (2 * k + 2) ^ (4 * s + 14) := by
    rw [ceil_ratio_closed_form k s hk]
    calc _ ≤ (2 * k + 2) * (2 * k + 2) * ((2 * k + 2) * (2 * k + 2) ^ (4 * s + 11)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
              (Nat.mul_le_mul (by omega) (exponential_bound_inequality_ideal_membership_bounds hk le_rfl))
      _ = _ := by rw [← pow_succ', mul_assoc, ← pow_succ', ← pow_succ']
  have h₃ : 2 * n * d * ceil_ratio_k k s + 1 ≤ (2 * k + 2) ^ (4 * s + 15) := by
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * s + 14) := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_right ((2 * k + 2) ^ (4 * s + 14)) (show 4 ≤ 2 * k + 2 by omega)
    rw [mul_assoc 2 n, mul_assoc 2, show 4 * s + 15 = 4 * s + 14 + 1 from rfl, pow_succ']
    omega
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₃ _)

theorem iterated_exponential_bound_diophantine_complexity_bounds {k s d n a : ℕ} (hk : 1 ≤ k) (hd : d ≤ a) :
    block_count_with_ceil d n k s ≤ (2 * k + 2) ^ ((4 * s + 14) * 3 ^ (n * a)) := by
  have h₁ : block_count_with_ceil d n k s ≤ recursive_bound (n * a) (ceil_ratio_k k s) :=
      fiber_nonempty_under_nonvanishing.1 (n * d) (n * a) _ _ (Nat.mul_le_mul_left n hd) le_rfl
  have h₂ : 8 * ceil_ratio_k k s + 8 ≤ (2 * k + 2) ^ (4 * s + 14) := by
    have hX := Nat.mul_le_mul_left k (exponential_bound_inequality_ideal_membership_bounds (s := s) hk le_rfl)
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

theorem log_of_quantity_bound {a k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ a) :
    Real.log ((block_count_with_ceil d n k s + 2) * (k + 1)) ≤ (((2 * k + 2) ^ (n * a + 4) : ℕ) : ℝ) := by
  have hg := iterated_exponential_bound_diophantine_complexity_bounds (s := s) (n := n) hk hd
  have hG : (4 * s + 14) * 3 ^ (n * a) + 2 ≤ (2 * k + 2) ^ (n * a + 3) := by
    have h1 : 1 ≤ 3 ^ (n * a) := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 4 * s + 16 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 24 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2) := by ring
      omega
    calc _ ≤ 3 ^ (n * a) * (4 * s + 16) := by nlinarith
      _ ≤ (2 * k + 2) ^ (n * a) * (2 * k + 2) ^ 3 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) h3
      _ = _ := (pow_add _ _ _).symm
  generalize (4 * s + 14) * 3 ^ (n * a) = G at hg hG
  have h₁ : (block_count_with_ceil d n k s + 2) * (k + 1) ≤ (2 * k + 2) ^ (G + 2) := by
    have h1 : 1 ≤ (2 * k + 2) ^ G := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_left ((2 * k + 2) ^ G) (show 4 ≤ 2 * k + 2 by omega)
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h₂ : ((block_count_with_ceil d n k s : ℝ) + 2) * (k + 1) ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (G + 2) := by
    exact_mod_cast h₁
  have h₃ : Real.log ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
  refine (Real.log_le_log (by positivity) h₂).trans ?_
  rw [Real.log_pow, show n * a + 4 = n * a + 3 + 1 from rfl, pow_succ, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.2 hG) h₃ (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem main_cardinality_inequality [size_parameter_class] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k E : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 1 ≤ a)
    (hak : a ≤ k)
    (quadratic_form_real_part_nonnegativity : 0 < n) (hn : n ≤ k) (hs : s ≤ k) (hR : size_parameter_class.sz k = (2 * k + 2) ^ E)
    (hE : (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2) ≤ E)
    (depth_bound_hypothesis : cycle_depth_indicator ι n s k ≤ weighted_degree_support.bound_d_n_M (Fintype.card ι) n (ceil_ratio_k k s)) :
        good_state_structure ι κ φ n s k := by
  have hk : 1 ≤ k := ha.trans hak
  have q := quartic_polynomial_inequality k
  have hX := exponential_bound_inequality_ideal_membership_bounds (s := s) hk le_rfl
  have hg := depth_bound_hypothesis.trans (polynomial_degree_exponential_bound_diophantine_complexity_bounds hk (hι.trans hak) hn)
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
  have up : ∀ {e : ℕ}, e ≤ E → (2 * k + 2) ^ e ≤ size_parameter_class.sz k := fun h =>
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
    Nat.cast_pos.2 (lt_of_lt_of_le two_pos (lower_bound_polynomial_expression k s hk))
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
    have hc := Nat.mul_le_mul_left (4 * s + 11 + 1) (card_iterated_construction_bound (s := s) hι hκ hφ ha quadratic_form_real_part_nonnegativity)
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hθ _)
    rw [hR, Nat.cast_pow, div_pow, one_pow, ← pow_mul,
        div_lt_div_iff₀ (pow_pos hB0 _) (pow_pos hB0 _), one_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (real_exponential_bound hk le_rfl) (pow_pos hB0 _).le) ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ hB (by omega)
  · rw [formula_hilbert_nullstellensatz_core k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ h_pos_x]
    have h3 : 3 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ size_parameter_class.sz k :=
      (Nat.mul_le_mul_right _ (by norm_num)).trans (four_a_sq_bound.trans (up (by omega)))
    exact_mod_cast h3
  · exact lt_of_lt_of_le (by omega) (hg1.trans (up (by omega)))
  · have h_k_le_d : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have nonvanishing_log_representation := log_of_quantity_bound           (n := n) hk hs hι
    have heq : inverse_twelve_k_sq k / k * (size_parameter_class.sz k : ℝ) = (size_parameter_class.sz k : ℝ) / (12 * (k : ℝ) ^ 3) := by
      unfold inverse_twelve_k_sq; field_simp
    have h₁ : (k + 1) * (2 * k + 2)   ^ (n * a + 4) ≤ (2 * k + 2) ^ (n * a + 4 + 1) := by
      rw [pow_succ' _ (n * a + 4)]
      exact Nat.mul_le_mul_right _    (by omega)
    have h₂ : ((k + 1) * (2 * k +     2) ^ (n * a + 4) + 2) * (12 * k ^ 3) ≤ size_parameter_class.sz k := by
      have h4 := four (n * a + 4 +    1)
      have h1 := one (n * a + 4 +     1)
      refine le_trans ?_ (up (e :=    n * a + 4 + 1 + 1 + 4) (by omega))
      rw [pow_add _ (n * a + 4 + 1    + 1)]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h₃ : (((k : ℝ) + 1) * (((2   * k + 2) ^ (n * a + 4) : ℕ) : ℝ) + 2) * (12 * (k : ℝ) ^ 3) ≤
        size_parameter_class.sz k := by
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

@[reducible] def size_bound_instance (a s n : ℕ) : size_parameter_class where
  sz := exponent_bound_formula_diophantine_complexity_bounds a s n
  lam_ge_100 k := by
    have h : (2 * k + 2) ^ 8 ≤ exponent_bound_formula_diophantine_complexity_bounds a s n k := Nat.pow_le_pow_right (by omega) (by omega)
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 :=
        (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega
  clamped_quantized_step d n M := min (weighted_degree_support.bound_d_n_M d n M) (scaled_recursive_bound d n M)
  block_count_ceil_ratio_bound _ _ _ := min_le_right _ _

end bounded_height_framework.adelic_transcendence_setup
