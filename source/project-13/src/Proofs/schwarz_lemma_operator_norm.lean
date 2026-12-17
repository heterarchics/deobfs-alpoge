import Proofs.local_height_telescoping

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system

namespace coprime_operator_norm_boundedness

theorem coprime_pow_preservation {R : Type} [CommRing R] {ℓ : ℕ} (hℓ : ℓ.Prime) {a b : R} (h : not_divisible_linear_combination ℓ a b)
    (n : ℕ) :
    not_divisible_linear_combination ℓ (a ^ n) (b ^ n) := by
  obtain ⟨x, y, m, hm, hxy⟩ := h
  have mem : (m : R) ^ (2 * n) ∈ Ideal.span ({a ^ n, b ^ n} : Set R) := by
    rw [← hxy]
    refine Ideal.add_pow_mem_of_pow_mem_of_le _ (m := n) (n := n) ?_ ?_ (by omega)
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 mem
  exact ⟨c, d, m ^ (2 * n), fun h => hm (hℓ.dvd_of_dvd_pow h), by rw [hcd, Nat.cast_pow]⟩

theorem coprime_difference_in_span {R : Type} [CommRing R] {s Q : R} (h : IsCoprime s Q) (M M' : ℤ) :
    ((M - M' : ℤ) : R) ∈ Ideal.span ({s - M * Q, s - M' * Q} : Set R) := by
  obtain ⟨x, y, hxy⟩ := h
  refine Ideal.mem_span_pair.2 ⟨(M - M') * x - (y + x * M), y + x * M, ?_⟩
  push_cast
  linear_combination ((M : R) - M') * hxy

theorem inverse_bounded {κ ι : Type} [Fintype κ] [Fintype ι] (f : κ → ι → ℝ) : ∃ c, 0 ≤ c ∧ ∀ p i,
    f p i ≤ c :=
  ⟨∑ p, ∑ i, |f p i|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
      fun p i =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |f p i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun p => ∑ i, |f p i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)))⟩

theorem operator_finite_value {A : masking_structure} (h_degree_bound_21 : degree_bound_condition_algebraic_number_theory_minkowski A.dg) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.computable_with_exp_bound) (S : A.M.Sub ι) (hS : A.B.sub_module_closure_inductive S) (ℓ : Nat.Primes) :
        A.B.relation_defect ℓ t S ≠ ∞ := by
  obtain ⟨c, hc, hle⟩ := inverse_bounded fun p i => log_house (t p i)
  exact (h_degree_bound_21 t S c ∅ hS hc hle).1 ℓ

theorem operator_norm_power_bound (A : masking_structure) (ℓ : Nat.Primes) (a : A.computable_with_exp_bound) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.prime_subgroup ℓ).T.o ≤ lattice_sup_construction_main_estimates_and_descent_3 A ℓ a Z r :=
  le_sup_right

theorem schwarz_lemma_sum_bound (h_intro_29 : padic_norm_lattice_bound) (h_pairwise_sum_bound : pairwise_coprime_lattice_sum_main_estimates_and_descent_2) (diophantine_approximation_main_tower_exponent_height_bounds : operator_bound_from_coprime) {A : masking_structure}
    {k R H : ℕ}
    {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z) (ℓ : Nat.Primes) (s : A.computable_with_exp_bound) (Q e : ℕ)
    (a : Fin k → A.computable_with_exp_bound) (U : A.M.Sub Unit) (ha : ∀ v, a v ≠ 0 ∧ divisibility_avoidance ℓ (a v) (s - N v * Q))
    (co_intertwining : Pairwise fun v w => not_divisible_linear_combination ℓ (a v) (a w)) :
    ∑ v, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ (a v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (finite_strict_complete_distance.log_cubed_bound U - finite_strict_complete_distance.log_cubed_bound ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ U) (A.B.op ℓ (matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) e)
          (A.B.map_stab ℓ (C.E.atom_collection e))) := by
  refine (Finset.sum_le_sum fun v _ => h_intro_29 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i))
      (2 * R) U (ha v).1
    fun i i' h => (z v).anti (by have : (i : ℝ) ≤ i' := Nat.cast_le.2 h; linarith)).trans ?_
  exact h_pairwise_sum_bound A ℓ k (fun v => a v ^ (2 * R))
      (fun v => lattice_sup_construction_main_estimates_and_descent_3 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R))
    _ U (fun v w hvw => coprime_pow_preservation ℓ.2 (co_intertwining hvw) (2 * R))
    fun v => ⟨operator_norm_power_bound _ _ _ _ _, diophantine_approximation_main_tower_exponent_height_bounds A C ℓ s (a v) Q e v (ha v).2⟩

end coprime_operator_norm_boundedness

open coprime_operator_norm_boundedness in
theorem schwarz_lemma_framework : coprime_operator_norm_boundedness := by
  intro h_intro_29 h_pairwise_sum_bound diophantine_approximation_main_tower_exponent_height_bounds h_main_hypothesis h_bounding_const bounding_constant_existence_2 A k R H N z C s Q h_main_hypothesis_5 kernel_nonzero hQ h_s_q_le_eta
  obtain ⟨-, h_degree_bound_21⟩ := h_main_hypothesis_5
  set u : Fin k → A.computable_with_exp_bound := fun v => s - (N v : A.computable_with_exp_bound) * (Q : A.computable_with_exp_bound)
  have hu0 : ∀ v, u v ≠ 0 := fun v => sub_ne_zero.2 (kernel_nonzero v)
  have hX : 0 ≤ Real.log (2 * H) := by
    rcases Nat.eq_zero_or_pos H with h | h
    · simp [h]
    · exact Real.log_nonneg (by have : (1 : ℝ) ≤ H := Nat.one_le_cast.2 h; linarith)
  have pair : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      (D : A.computable_with_exp_bound) ∈ Ideal.span {u v, u w} := by
    intro v w hvw
    have hD : N v - N w ≠ 0 := sub_ne_zero.2 (C.inj.ne hvw)
    refine ⟨N v - N w, hD, ?_, coprime_difference_in_span h_s_q_le_eta _ _⟩
    have hD' : ((N v - N w : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
    refine Real.log_le_log (abs_pos.2 hD') ?_
    have h₁ := C.le v
    have h₂ := C.le w
    have : |N v - N w| ≤ 2 * (H : ℤ) := (abs_sub _ _).trans (by linarith)
    rw [← Int.cast_abs]
    exact_mod_cast this
  obtain ⟨𝔓, a, log_height_division_bound, ha, co_intertwining, hx⟩ := h_main_hypothesis A.F k u (Real.log (2 * H)) hu0 hX pair
  refine ⟨𝔓, fun v => ∑ ℓ ∈ 𝔓, Real.log ℓ *
      (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F),
    log_height_division_bound, hx, ?_⟩
  obtain ⟨-, hint, -, h_degree, -⟩ := bounding_constant_existence_2 A C s Q kernel_nonzero hQ
  set y := scaled_approximation C s Q with hy
  have hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R := fun v => by
    have := C.E.int v
    rwa [C.approximation_step_frobenius_approximation_convergence v, C.range v] at this
  have nonvanishing_log_representation : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  obtain ⟨-, hint, -, h_degree, -⟩ := bounding_constant_existence_2 A C s Q kernel_nonzero hQ
  have hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R := fun v => by
    have := C.E.int v
    rwa [C.approximation_step_frobenius_approximation_convergence v, C.range v] at this
  have nonvanishing_log_representation : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  have key : ∀ j ∈ Finset.range (2 * (k * R)), ∀ ℓ ∈ 𝔓,
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (finite_strict_complete_distance.log_cubed_bound ((scaled_approximation C s Q).step ((k * R : ℕ) - (j : ℝ))) - finite_strict_complete_distance.log_cubed_bound
            ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.B.relation_defect ℓ (matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) (j + 1)) (C.E.atom_collection (j + 1))).toReal := by
    intro j _ ℓ _
    have hfin := operator_finite_value h_degree_bound_21 (matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) (j + 1)) (C.E.atom_collection (j + 1))
      (C.E.unit_set_membership_of_bounds (fun v => (C.E.fin v).2) (j + 1) (j + 1)).2 ℓ
    have hle := schwarz_lemma_sum_bound h_intro_29 h_pairwise_sum_bound diophantine_approximation_main_tower_exponent_height_bounds C ℓ s Q (j + 1) (a ℓ)
        ((scaled_approximation C s Q).step ((k * R : ℕ) - (j : ℝ)))
      (ha ℓ) (co_intertwining ℓ)
    rw [← (h_degree j).2] at hle
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.dim_ge_one))
        (Finset.sum_nonneg fun _ _ => le_max_right _ _)]
    rw [← (h_degree j).2]
    exact hle
  have comon : ∀ v, ((k * R : ℝ) + (scaled_approximation C s Q).step_mean) * (R - (z v).step_mean) - norm_from_origin
      (scaled_approximation C s Q).shift_by_neg_mean * norm_from_origin (z v).shift_by_neg_mean ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ i ∈ Finset.range (2 * R),
        max (finite_strict_complete_distance.log_cubed_bound ((scaled_approximation C s Q).step ((k * R : ℕ) - (j : ℝ))) - finite_strict_complete_distance.log_cubed_bound
            ((z v).step ((R : ℝ) - i))) 0 := fun v => by
    have := h_bounding_const A (scaled_approximation C s Q) (z v) (k * R) R hint (hz v)
    push_cast at this ⊢
    exact this
  have hx0 : ∀ v, 0 ≤ ∑ ℓ ∈ 𝔓, Real.log ℓ *
      (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F : ℝ) :=
    fun v => Finset.sum_nonneg fun ℓ _ => mul_nonneg (nonvanishing_log_representation ℓ) (by positivity)
  have last : ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓, Real.log ℓ *
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (finite_strict_complete_distance.log_cubed_bound ((scaled_approximation C s Q).step ((k * R : ℕ) - (j : ℝ))) - finite_strict_complete_distance.log_cubed_bound
            ((z v).step ((R : ℝ) - i))) 0) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.relation_defect ℓ (matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) (j + 1)) (C.E.atom_collection (j + 1))).toReal :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun ℓ hℓ =>
        mul_le_mul_of_nonneg_left (key j hj ℓ hℓ) (nonvanishing_log_representation ℓ)
  beta_reduce
  refine le_trans (Finset.sum_le_sum (ι := Fin k) (N := ℝ) fun v _ =>
      mul_le_mul_of_nonneg_left (comon v) (hx0 v))
    (le_of_eq_of_le ?_ last)
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [masking_structure.dim]
  ring

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant NumberField

variable {A : masking_structure} {ℓ : Nat.Primes}

private def unit_matrix_submodule (A : masking_structure) (ℓ : Nat.Primes) (a : A.computable_with_exp_bound) (i : ℕ) : (A.prime_subgroup ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit :=
  A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.prime_subgroup ℓ).T.o

private theorem op_monotone_x {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.computable_with_exp_bound)
    {S S' : (A.prime_subgroup ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  have e := A.B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

private theorem op_bounded_by_o (S : A.M.Sub Unit) : A.B.map_stab ℓ S ≤ (A.prime_subgroup ℓ).T.o := by
  rw [A.B.uniform_avg_eq, ← (A.prime_subgroup ℓ).matrix_sub_top_eq_pow]
  exact (A.prime_subgroup ℓ).map_stab.mono le_top

private theorem valuation_mul_main_estimates_and_descent (b c : A.computable_with_exp_bound) :
    (Matrix.of fun _ _ : Unit => b) * (Matrix.of fun _ _ : Unit => c) = Matrix.of fun _ _ : Unit =>
        b * c := by
  ext
  simp [Matrix.mul_apply]

private theorem map_unit_matrix (c : A.computable_with_exp_bound) :
    matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (Matrix.of fun _ _ : Unit => c) = (c : A.F) • (1 : Matrix Unit Unit A.F) := by
  ext
  simp [matrix_map_algebra_map_algebraic_number_theory_minkowski_3]

private theorem op_le_identity (c : A.computable_with_exp_bound) (S : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.map_stab ℓ S) ≤ A.B.map_stab ℓ S := by
  refine (A.B.tate_data ℓ _ S).trans ((A.B.map_stab ℓ).mono ?_)
  rw [map_unit_matrix]
  exact (matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_map_smul_monotone _ _ S).trans_eq (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one S)

private theorem op_const_le_top (c : A.computable_with_exp_bound) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.prime_subgroup ℓ).T.o ≤
    (A.prime_subgroup ℓ).T.o := by
  have h := op_le_identity (ℓ := ℓ) c ⊤
  rwa [A.B.uniform_avg_eq, (A.prime_subgroup ℓ).matrix_sub_top_eq_pow] at h

private theorem filtration_antitone_main_estimates_and_descent (a : A.computable_with_exp_bound) {i j : ℕ} (h : i ≤ j) : unit_matrix_submodule A ℓ a j ≤
    unit_matrix_submodule A ℓ a i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [unit_matrix_submodule, unit_matrix_submodule, pow_add, ← valuation_mul_main_estimates_and_descent, A.B.op_mul]
  exact op_monotone_x _ (op_const_le_top _)

private theorem bound_monotone_sequence (a : A.computable_with_exp_bound) {Z : ℕ → A.M.Sub Unit} (morphism_evaluation_at_points : Monotone Z) {i r : ℕ} (hi : i < r) :
    lattice_sup_construction_main_estimates_and_descent_3 A ℓ a Z r ≤ A.B.map_stab ℓ (Z i) ⊔ unit_matrix_submodule A ℓ a (i + 1) := by
  refine sup_le (Finset.sup_le fun j _ => ?_) (le_sup_of_le_right (filtration_antitone_main_estimates_and_descent a hi))
  rcases le_or_gt j i with hj | hj
  · exact le_sup_of_le_left ((op_le_identity _ _).trans ((A.B.map_stab ℓ).mono (morphism_evaluation_at_points hj)))
  · exact le_sup_of_le_right ((op_monotone_x _ (op_bounded_by_o _)).trans (filtration_antitone_main_estimates_and_descent a hj))

private theorem padic_val_norm_pow (a : A.computable_with_exp_bound) (n : ℕ) :
    (padicValInt ℓ (Algebra.norm ℤ (a ^ n)) : ℝ) = n * padicValInt ℓ (Algebra.norm ℤ a) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [map_pow, padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]

private theorem filtration_step_relation (a : A.computable_with_exp_bound) (ha : a ≠ 0) (S : A.M.Sub Unit) (i : ℕ) :
    (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ S ⊓ unit_matrix_submodule A ℓ a i) (unit_matrix_submodule A ℓ a (i + 1)) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * finite_strict_complete_distance.log_cubed_bound S) := by
  set c : ℝ := padicValInt ℓ (Algebra.norm ℤ a) / A.dim * finite_strict_complete_distance.log_cubed_bound S
  have hc : 0 ≤ c := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.dim_ge_one))
      (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule S)
  have scalar : ∀ n : ℕ, (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ S) (unit_matrix_submodule A ℓ a n) =
      ENNReal.ofReal (n * c) := by
    intro n
    rw [unit_matrix_submodule, A.B.tate_bound ℓ (a ^ n) S (pow_ne_zero n ha), padic_val_norm_pow a n]
    simp only [c, masking_structure.dim]
    ring_nf
  have hle : unit_matrix_submodule A ℓ a (i + 1) ≤ unit_matrix_submodule A ℓ a i :=
      filtration_antitone_main_estimates_and_descent a (Nat.le_succ i)
  have key := (A.prime_subgroup ℓ).T.rel_add (A := A.B.map_stab ℓ S) (inf_le_inf_left _ hle) inf_le_left
  have e : A.B.map_stab ℓ S ⊓ unit_matrix_submodule A ℓ a i ⊓ unit_matrix_submodule A ℓ a (i + 1) =
      A.B.map_stab ℓ S ⊓ unit_matrix_submodule A ℓ a (i + 1) := by
    rw [inf_assoc, inf_eq_right.2 hle]
  rw [(A.prime_subgroup ℓ).T.rel_inf_eq_rel, (A.prime_subgroup ℓ).T.rel_inf_eq_rel, ← e, (A.prime_subgroup ℓ).T.rel_inf_eq_rel, scalar, scalar,
      Nat.cast_succ, add_one_mul,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hc) hc] at key
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 key).symm

private theorem filtration_step_upper_bound (a : A.computable_with_exp_bound) (ha : a ≠ 0) (Z : ℕ → A.M.Sub Unit) (i : ℕ) (U : A.M.Sub Unit) :
    ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (finite_strict_complete_distance.log_cubed_bound U - finite_strict_complete_distance.log_cubed_bound (Z i)) 0) ≤
      (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ U ⊓ unit_matrix_submodule A ℓ a i)
        (A.B.map_stab ℓ (Z i) ⊔ unit_matrix_submodule A ℓ a (i + 1)) := by
  set P := A.B.map_stab ℓ U ⊓ unit_matrix_submodule A ℓ a i
  set Y := A.B.map_stab ℓ (Z i)
  set C := unit_matrix_submodule A ℓ a (i + 1)
  have boolean_component_weight : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
      div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.dim_ge_one)
  have hC : C ≤ unit_matrix_submodule A ℓ a i := filtration_antitone_main_estimates_and_descent a (Nat.le_succ i)
  have triangular_map := (A.prime_subgroup ℓ).T.rel_triangle_inequality_modular_lattice_metric_3 P (Y ⊓ unit_matrix_submodule A ℓ a i ⊔ C) C
  rw [(A.prime_subgroup ℓ).T.rel_sup_right, filtration_step_relation a ha U i, filtration_step_relation a ha (Z i) i] at triangular_map
  have infimum_related_value : Y ⊓ unit_matrix_submodule A ℓ a i ⊔ C = (Y ⊔ C) ⊓ unit_matrix_submodule A ℓ a i := by
    rw [sup_comm, ← sup_inf_assoc_of_le _ hC, sup_comm C]
  have hP : (A.prime_subgroup ℓ).T.rel P (Y ⊓ unit_matrix_submodule A ℓ a i ⊔ C) = (A.prime_subgroup ℓ).T.rel P (Y ⊔ C) := by
    refine (A.prime_subgroup ℓ).T.rel_eq_of_inf_eq ?_
    rw [infimum_related_value, inf_comm (Y ⊔ C), ← inf_assoc,
        inf_eq_left.2 (inf_le_right : P ≤ unit_matrix_submodule A ℓ a i)]
  rw [hP] at triangular_map
  refine le_trans ?_ (tsub_le_iff_right.2 triangular_map)
  rw [← ENNReal.ofReal_sub _ (mul_nonneg boolean_component_weight (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _))]
  rcases le_total (finite_strict_complete_distance.log_cubed_bound U - finite_strict_complete_distance.log_cubed_bound (Z i)) 0 with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h, mul_sub]

theorem schwarz_lemma_hypothesis_instance : padic_norm_lattice_bound := by
  intro A ℓ a Z r U ha morphism_evaluation_at_points
  set X := lattice_sup_construction_main_estimates_and_descent_3 A ℓ a Z r
  set V := A.B.map_stab ℓ U
  set W : ℕ → (A.prime_subgroup ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit := fun i => V ⊓ (X ⊔ unit_matrix_submodule A ℓ a i)
  have anti : ∀ {i j}, i ≤ j → W j ≤ W i :=
      fun h => inf_le_inf_left _ (sup_le_sup_left (filtration_antitone_main_estimates_and_descent a h) _)
  have chain : ∀ n, (A.prime_subgroup ℓ).T.rel (W 0) (W n) = ∑ i ∈ Finset.range n,
      (A.prime_subgroup ℓ).T.rel (W i) (W (i + 1)) := by
    intro n
    induction n with
    | zero => simp [(A.prime_subgroup ℓ).T.rel_eq_zero_of_le_modular_lattice_metric le_rfl]
    | succ n ih => rw [Finset.sum_range_succ, ← ih,
                     (A.prime_subgroup ℓ).T.rel_add (anti (Nat.le_succ n)) (anti (Nat.zero_le n))]
  have step : ∀ i < r, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max
      (finite_strict_complete_distance.log_cubed_bound U - finite_strict_complete_distance.log_cubed_bound (Z i)) 0) ≤
      (A.prime_subgroup ℓ).T.rel (W i) (W (i + 1)) := by
    intro i hi
    have hle : X ⊔ unit_matrix_submodule A ℓ a (i + 1) ≤ X ⊔ unit_matrix_submodule A ℓ a i :=
      sup_le_sup_left (filtration_antitone_main_estimates_and_descent a (Nat.le_succ i)) _
    have e : W (i + 1) = W i ⊓ (X ⊔ unit_matrix_submodule A ℓ a (i + 1)) := by
      simp only [W]
      rw [inf_assoc, inf_eq_right.2 hle]
    rw [e, (A.prime_subgroup ℓ).T.rel_inf_eq_rel]
    refine (filtration_step_upper_bound a ha Z i U).trans ((A.prime_subgroup ℓ).T.height_equality_via_matrix_invertibility (inf_le_inf_left _ le_sup_right) ?_)
    exact sup_le (bound_monotone_sequence a morphism_evaluation_at_points hi) le_sup_right
  have last : W r = V ⊓ X := by
    simp only [W]
    have h : unit_matrix_submodule A ℓ a r ≤ X := le_sup_right
    rw [sup_eq_left.2 h]
  have top : (A.prime_subgroup ℓ).T.rel (W 0) (W r) = (A.prime_subgroup ℓ).T.rel (W 0) X := by
    refine (A.prime_subgroup ℓ).T.rel_eq_of_inf_eq ?_
    rw [last, ← inf_assoc, inf_eq_left.2 (inf_le_left : W 0 ≤ V)]
  have boolean_component_weight : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
    div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.dim_ge_one)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg boolean_component_weight (le_max_right _ _)]
  calc _ ≤ ∑ i ∈ Finset.range r, (A.prime_subgroup ℓ).T.rel (W i) (W (i + 1)) :=
        Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
    _ = (A.prime_subgroup ℓ).T.rel (W 0) X := (chain r).symm.trans top
    _ ≤ _ := (A.prime_subgroup ℓ).T.rel_mono_left_modular_lattice_metric_2 inf_le_left X

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace algebraic_norm_height_bounds
variable {A : masking_structure}

theorem house_log_bound_algebraic_norm_height_bounds_3 {s : A.computable_with_exp_bound} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) (j : ℕ)
    (i : Fin (j + 1)) :
    log_house (matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) (j + 1) () i) ≤ j * Real.log Q := by
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have simplified_place_product_bound : house ((Q : A.computable_with_exp_bound) : A.F) = Q := by
    rw [show ((Q : A.computable_with_exp_bound) : A.F) = ((Q : ℤ) : A.F) by push_cast; rfl, house_intCast]
    simp
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have key : house ((matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) (j + 1) () i : A.computable_with_exp_bound) : A.F) ≤ (Q : ℝ) ^ j := by
    simp only [matrix_step_filtration_foundations.pair_to_monomial_matrix, map_mul, map_pow]
    calc house ((s : A.F) ^ (i : ℕ) * ((Q : A.computable_with_exp_bound) : A.F) ^ (j + 1 - 1 - i))
        ≤ house (s : A.F) ^ (i : ℕ) * house ((Q : A.computable_with_exp_bound) : A.F) ^ (j + 1 - 1 - i) :=
          (house_mul_le _ _).trans (mul_le_mul (house_pow _ _).le (house_pow _ _).le
            (house_nonneg _) (pow_nonneg (house_nonneg _) _))
      _ ≤ (Q : ℝ) ^ (i : ℕ) * (Q : ℝ) ^ (j - i) := by
          rw [simplified_place_product_bound, show j + 1 - 1 - (i : ℕ) = j - i by omega]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (house_nonneg _) hs _) (by positivity)
      _ = (Q : ℝ) ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [log_house, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ h_q_plus_one_bound) key)

theorem norm_multiplicative_algebraic_norm_height_bounds {ι κ μ : Type} [Fintype κ] (a : Matrix μ κ A.computable_with_exp_bound) (b : Matrix κ ι A.computable_with_exp_bound) :
    matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (a * b) = matrix_map_algebra_map_algebraic_number_theory_minkowski_3 a * matrix_map_algebra_map_algebraic_number_theory_minkowski_3 b :=
  Matrix.map_mul

theorem ring_hom_map_matrix_id {ι κ : Type} (t : Matrix κ ι ℤ) : matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (matrix_map_int_to_ring A.computable_with_exp_bound t) = matrix_map_int_to_ring A.F t := by
  ext k i
  simp [matrix_map_int_to_ring, matrix_map_algebra_map_algebraic_number_theory_minkowski_3]

theorem nat_int_pair_eval_commute (e : ℕ) : matrix_step_filtration_foundations.pair_to_monomial_matrix ((0 : A.computable_with_exp_bound), (1 : A.computable_with_exp_bound)) e =
    matrix_map_int_to_ring A.computable_with_exp_bound (matrix_step_filtration_foundations.pair_to_monomial_matrix ((0 : ℤ), (1 : ℤ)) e) := by
  ext k i
  simp [matrix_step_filtration_foundations.pair_to_monomial_matrix, matrix_map_int_to_ring]

theorem height_submodule_decomposition_bound (homogeneous_component_preserved_under_move : matrix_invertibility_property) (frame_condition : frame_condition_structure A) {q : Nat.Primes} {n : A.X q}
    (h_patch : A.B.scalar_operator_bounded q n) {s : A.computable_with_exp_bound} {Q j : ℕ} (hc : IsCoprime s (Q : A.computable_with_exp_bound))
    (S : A.M.Sub (Fin (j + 1)))
    (hfin : A.B.relation_defect q (matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) (j + 1)) S ≠ ∞) :
    A.B.prime_eval_at_point q S n ≤ A.B.prime_eval_at_point q (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) (j + 1)))
        (⊥ : A.M.Sub Unit)) n +
      A.B.prime_eval_at_point q (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) (j + 1))) : A.M.Sub Unit) n +
      (A.B.relation_defect q (matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) (j + 1)) S).toReal := by
  obtain ⟨m, m', hm⟩ := homogeneous_component_preserved_under_move A.computable_with_exp_bound s Q hc
  obtain ⟨hinv, homogeneous_form_eval_diophantine_approximation_main_2, -⟩ := hm (j + 1)
  set e₀ : Matrix Unit (Fin (j + 1)) ℤ := matrix_step_filtration_foundations.pair_to_monomial_matrix ((0 : ℤ), (1 : ℤ)) (j + 1)
  set t := matrix_step_filtration_foundations.pair_to_monomial_matrix (s, (Q : A.computable_with_exp_bound)) (j + 1)
  set S₁ : A.M.Sub (Fin (j + 1)) := S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (m (j + 1)))
  have ht' : t = matrix_map_int_to_ring A.computable_with_exp_bound e₀ * m (j + 1) := by rw [homogeneous_form_eval_diophantine_approximation_main_2, nat_int_pair_eval_commute]
  have subfield_membership : matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t = matrix_map_int_to_ring A.F e₀ * matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (m (j + 1)) := by
    rw [ht', norm_multiplicative_algebraic_norm_height_bounds, ring_hom_map_matrix_id]
  have himage : (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t) : A.M.Sub Unit) = S₁.map (matrix_map_int_to_ring A.F e₀) := by
    rw [subfield_membership, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map]
  have submodule_map_eq : (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t) (⊥ : A.M.Sub Unit)).map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (m (j + 1))) =
      S₁ ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F e₀) (⊥ : A.M.Sub Unit) := by
    rw [subfield_membership, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_inf_comap]
  have hS := frame_condition.1.det_is_unit q (m (j + 1)) (m' (j + 1)) S n hinv h_patch
  have hK := frame_condition.1.det_is_unit q (m (j + 1)) (m' (j + 1))
      (S ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t) (⊥ : A.M.Sub Unit)) n
    hinv h_patch
  rw [submodule_map_eq] at hK
  rw [← hS, ← hK, himage]
  have hbot : A.B.map_stab q (⊥ : A.M.Sub Unit) = ⊥ := by rw [A.B.uniform_avg_eq, (A.prime_subgroup q).lattice_map_bot_is_bot]
  have h_avg_point_eq : A.B.map_stab q (S₁ ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F e₀) (⊥ : A.M.Sub Unit)) =
      A.B.map_stab q S₁ ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T e₀ ⊥ := by
    rw [A.B.index_map_matrix, hbot]
  have hle : (A.B.map_stab q S₁).map e₀ ≤ A.B.map_stab q (S₁.map (matrix_map_int_to_ring A.F e₀)) := by
    have h := A.B.tate_data q (matrix_map_int_to_ring A.computable_with_exp_bound e₀) S₁
    rwa [A.B.op_matrix_map_eq, ring_hom_map_matrix_id] at h
  have base_result_concludes_main_package : A.B.op q t (A.B.map_stab q S) ≤ (A.B.map_stab q S₁).map e₀ := by
    rw [ht', A.B.op_mul, A.B.op_matrix_map_eq]
    exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (A.B.tate_data q _ S)
  have hrel : (A.prime_subgroup q).T.rel (A.B.map_stab q (S₁.map (matrix_map_int_to_ring A.F e₀))) ((A.B.map_stab q S₁).map e₀) ≤
      A.B.relation_defect q t S := by
    rw [witt_vector_structure_algebraic_number_theory_minkowski.relation_defect, himage]
    exact ultrafilter_limit_completeness.rel_antimono_right _ _ base_result_concludes_main_package
  have log_bound := ring_like_structure_on_relation.map_bound_with_kernel e₀ (A.B.approx_dual_basis q S₁).1 (h_avg_point_eq ▸ (A.B.approx_dual_basis q _).1)
    (A.B.approx_dual_basis q (S₁.map (matrix_map_int_to_ring A.F e₀))).1 hle (ne_top_of_le_ne_top hfin hrel) n.pt.2
  simp only [witt_vector_structure_algebraic_number_theory_minkowski.prime_eval_at_point]
  rw [h_avg_point_eq]
  linarith [ENNReal.toReal_mono hfin hrel]

end algebraic_norm_height_bounds

open algebraic_norm_height_bounds in
theorem sublattice_intersection_inequality_namespace_entry : algebraic_norm_height_bounds := by
  intro homogeneous_component_preserved_under_move A q n s Q j S 𝔓 frame_condition h_patch hQ hc hs h_intro_32 hq t
  obtain ⟨kernel_nonzero, hvol⟩ := frame_condition.2 t S (j * Real.log Q) (insert q 𝔓) h_intro_32
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg Q)) fun _ i => house_log_bound_algebraic_norm_height_bounds_3 hQ hs j i
  rw [Finset.sum_insert hq] at hvol
  have hb := height_submodule_decomposition_bound homogeneous_component_preserved_under_move frame_condition h_patch hc S (kernel_nonzero q)
  have hlg : finite_strict_complete_distance.log_cubed_bound (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t) : A.M.Sub Unit) ≤ 1 := by
    have h := finite_strict_complete_distance.val_strictMono_x.monotone (le_top : (S.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t) : A.M.Sub Unit) ≤ ⊤)
    rwa [finite_strict_complete_distance.val_top_formula, Fintype.card_unit, Nat.cast_one, one_mul, A.top_val] at h
  have h_sq_bound_2 : 0 ≤ log_discr_bound A.F := by unfold log_discr_bound; positivity
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hb hlq
  have h2 := mul_le_of_le_one_left h_sq_bound_2 hlg
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  simp only [local_height_function, bound_expression_main_estimates_and_descent]
  push_cast at hvol ⊢
  nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end
