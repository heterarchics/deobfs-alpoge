import Proofs.transcendence_degree_height_bounds

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding.sigma_equivariant_coefficients

open Module special_subvariety_dynamical_conjectures scheme_height_bounds computable_polynomial_axioms_and_schanuel
open scoped Classical

def eval_term {k : Type} [Field k] (r : ℕ) (x : ℕ → k) (i j u : ℕ) : k :=
  if u % 2 = 0 then step_indicator_diff_orthogonal_pair_lattice_steps r x u / x (2 * i) else cons_nat 1 (step_indicator_diff_orthogonal_pair_lattice_steps r x) (u / 2) / cons_nat 1 x j

def solution_point_data {k : Type} [Field k] (r : ℕ) (x : ℕ → k) (m n N : ℕ) (f : k) : Prop :=
  ∀ i < r, ∀ j ≤ 2 * r, ∀ l < r, x (2 * i) * cons_nat 1 x j = 0 ∨
    step_case N (f * x (2 * l + 1) ^ (m * n + 1) / (x (2 * i) ^ (m * n) * cons_nat 1 x j ^ n)) (eval_term r x i j)

theorem divisibility_iff_nonzero_witness {k : Type} [Field k] {r : ℕ} {x : ℕ → k} {m n N : ℕ} :
    nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 r x m n N ↔ ∃ f ≠ (0 : k), solution_point_data r x m n N f := Iff.rfl

section
variable {k k' : Type} [Field k] [Field k'] (σ : k →+* k') {r : ℕ} {x : ℕ → k} {x' : ℕ → k'}

theorem truncation_commutes_with_sigma (h : ∀ u < 2 * r, x' u = σ (x u)) (u : ℕ) : step_indicator_diff_orthogonal_pair_lattice_steps r x' u = σ (step_indicator_diff_orthogonal_pair_lattice_steps r x u) := by
  unfold step_indicator_diff_orthogonal_pair_lattice_steps
  split_ifs with hu
  · exact h u hu
  · simp

theorem scaled_sequence_commutes_with_map (h : ∀ u < 2 * r, x' u = σ (x u)) {j : ℕ} (hj : j ≤ 2 * r) : cons_nat 1 x' j = σ (cons_nat 1 x j) := by
  cases j with
  | zero => exact (map_one σ).symm
  | succ j => exact h j hj

theorem parity_coeff_commutes_with_sigma (h : ∀ u < 2 * r, x' u = σ (x u)) {i j : ℕ} (hi : i < r) (hj : j ≤ 2 * r) :
    eval_term r x' i j = σ ∘ eval_term r x i j := by
  funext u
  simp only [eval_term, Function.comp]
  split_ifs
  · rw [map_div₀, truncation_commutes_with_sigma σ h, h _ (by omega)]
  · rw [map_div₀, scaled_sequence_commutes_with_map σ h hj]
    congr 1
    cases u / 2 with
    | zero => exact (map_one σ).symm
    | succ j => exact truncation_commutes_with_sigma σ h j

theorem divisibility_condition_sigma_equiv (hC : integral_dependence_axioms) (h : ∀ u < 2 * r, x' u = σ (x u)) {m n N : ℕ} {f : k} :
    solution_point_data r x' m n N (σ f) ↔ solution_point_data r x m n N f := by
  refine forall₂_congr fun i hi => forall₂_congr fun j hj => forall₂_congr fun l hl => ?_
  rw [parity_coeff_commutes_with_sigma σ h hi hj, scaled_sequence_commutes_with_map σ h hj, h (2 * i) (by omega), h (2 * l + 1) (by omega), ← hC.map σ, ← map_mul,
    map_eq_zero]
  simp only [map_div₀, map_mul, map_pow]

end

theorem truncation_coeff_agrees_low {k : Type} [Field k] {r : ℕ} (x : ℕ → k) {j : ℕ} (hj : j ≤ 2 * r) :
    cons_nat 1 (step_indicator_diff_orthogonal_pair_lattice_steps r x) j = cons_nat 1 x j := by
  cases j with
  | zero => rfl
  | succ j => exact ite_eq_left hj

theorem truncation_coeff_vanishes_high {k : Type} [Field k] {r : ℕ} (x : ℕ → k) {j : ℕ} (hj : 2 * r < j) :
    cons_nat 1 (step_indicator_diff_orthogonal_pair_lattice_steps r x) j = 0 := by
  cases j with
  | zero => omega
  | succ j => exact ite_eq_right (by omega)

theorem number_field_finite_subset_range (hP : main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem) (ι : Type) [Finite ι] (a : ι → dual_algebraic_closure_Q) : ∃ (E : Type) (_ : Field E)
    (_ : NumberField E) (_ : Algebra E dual_algebraic_closure_Q) (_ : Ext E), ∀ i, is_rational_over E (a i) := by
  have := Fintype.ofFinite ι
  obtain ⟨E, _, _, _, -, h⟩ := (hP.plain ℚ).2.1 (Finset.univ.image a)
  obtain ⟨T, -⟩ := hP.ext E
  exact ⟨E, _, inferInstance, _, T, fun i => h _ (Finset.mem_image_of_mem a (Finset.mem_univ i))⟩

theorem norm_sum_le_sup (value_group_s : matrix_step_function_data_structure.adelic_height_axioms) {E : Type} [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q] (T : Ext E)
    {A B C : AbsoluteValue dual_algebraic_closure_Q ℝ → ℝ} {a b c p q n e : ℝ} {g : dual_algebraic_closure_Q} (hg : is_rational_over E g)
    (hA : T.sum_phi A = finrank ℚ E * a ∧ matrix_step_function_data_structure.finite_support_adelic_weight T A) (hB : T.sum_phi B = finrank ℚ E * b ∧ matrix_step_function_data_structure.finite_support_adelic_weight T B)
    (hC : T.sum_phi C = finrank ℚ E * c ∧ matrix_step_function_data_structure.finite_support_adelic_weight T C)
    (h : ∀ v : AbsoluteValue dual_algebraic_closure_Q ℝ, Real.log (v g) + p * A v ≤ q * B v + n * C v + e ∧
      (IsNonarchimedean v → Real.log (v g) + p * A v ≤ q * B v + n * C v)) : p * a ≤ q * b + n * c + e := by
  obtain ⟨le_add_dup, s1, s2, -, main_theorem_chain_3_main_implication_chains⟩ := value_group_s E T
  obtain ⟨g1, g2⟩ := main_theorem_chain_3_main_implication_chains g hg
  obtain ⟨a1, a2⟩ := s2 A p hA.2
  obtain ⟨exponential_size_bound, product_le_exponential⟩ := s2 B q hB.2
  obtain ⟨c1, c2⟩ := s2 C n hC.2
  obtain ⟨l1, q_times_H1_times_exp_le_H1_pi, -⟩ := s1 _ _ g1 a1
  obtain ⟨r1, r2, -⟩ := s1 _ _ exponential_size_bound c1
  have := (s1 _ _ l1 r1).2.2 e (fun v => (h _).1) fun v => (h _).2 (le_add_dup v)
  rw [q_times_H1_times_exp_le_H1_pi, r2, g2, a2, product_le_exponential, c2, hA.1, hB.1, hC.1] at this
  have hd : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  exact le_of_mul_le_mul_left (by linarith) hd

theorem nonneg_cone_fundamental_theory {ι : Type} [Finite ι] (a : ι → dual_algebraic_closure_Q) : 0 ≤ log_height_with_one a :=
  div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

end bounded_height_framework.algebraic_independence_bounding.sigma_equivariant_coefficients
