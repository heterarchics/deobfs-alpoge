import Proofs.degree_bound_filtration
import Proofs.diophantine_approximation
import Proofs.degree_defect_height_bound
import Proofs.degree_bound_assembly
import Proofs.lattice_matrix_height
import Proofs.lattice_height_properties
import Proofs.sylvester_matrix_invertibility
import Proofs.log_absval_padic_sum

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace ell_adic_step_quadratic_bounds
variable {A : masking_structure} {k : ℕ}

theorem ell_adic_ev_ne_top (E : A.B.bounded_matrix_family k) (ℓ : Nat.Primes) (e : ℕ) :
    A.B.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 e) (E.atom_collection e) ≠ ⊤ := by
  have sum := A.dg.summable (padic_matrix_height_bounds.ev 0 e) (E.atom_collection e) (E.unit_set_membership_of_bounds (fun v => (E.fin v).2) e e).2
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem sum_step_bound_relation (frobenius_twist_evaluation : degree_bound_main_theorems.relation_bound_statement) (E : A.B.bounded_matrix_family k) {s u : A.computable_with_exp_bound} {G : ℕ}
    (hk : 2 ≤ k)
    (hs : s ≠ 0) (hu : u ∣ s) (h0 : E.twisted_all_steps_in_complement (0, 1)) (h1 : E.twisted_all_steps_in_complement ((s : A.F), 1)) (ℓ : Nat.Primes)
    (W : Finset ℤ) :
    ∑ a ∈ W, A.B.submodule_rel_value ℓ (u ^ G) ((E.ef (0, 1)).step a)
        ((E.ef ((s : A.F), 1)).step ((a : ℝ) - G * k)) ≤
      degree_bound_main_theorems.sum_to_real A E ℓ := by
  set f : ℤ → ℝ := fun a => A.B.submodule_rel_value ℓ (u ^ G) ((E.ef (0, 1)).step a)
    ((E.ef ((s : A.F), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.ef (0, 1)) E.total_rank_sum := E.step_identity_on_valid_points h0 ▸ E.ratio_bound_at_origin h0.1
  have hI1 : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.ef ((s : A.F), 1)) E.total_rank_sum := E.step_identity_on_valid_points h1 ▸ E.ratio_bound_at_origin h1.1
  have h_g_le_k : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.total_rank_sum)).image (fun j : ℕ => (E.total_rank_sum : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.total_rank_sum : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.total_rank_sum : ℝ) := by exact_mod_cast h
      have e0 : (E.ef (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.ef (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.ef ((s : A.F), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.ef ((s : A.F), 1)).anti (show (a : ℝ) - G * k ≤ -(E.total_rank_sum : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, witt_vector_structure_algebraic_number_theory_minkowski.submodule_rel_value, e0, e1]
      rw [(A.prime_subgroup ℓ).T.rel_eq_zero_of_le_modular_lattice_metric le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.total_rank_sum : ℤ) < a := by
        by_contra h'
        rw [not_lt] at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.total_rank_sum - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.total_rank_sum : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.ef (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.ef (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, witt_vector_structure_algebraic_number_theory_minkowski.submodule_rel_value, e0]
      rw [(A.prime_subgroup ℓ).T.rel_eq_zero_of_le_modular_lattice_metric (((A.B.map_stab ℓ).mono bot_le).trans le_sup_left), ENNReal.toReal_zero]
  have opaque_X_property_from_group_data : ∀ j ∈ Finset.range (2 * E.total_rank_sum),
      f ((E.total_rank_sum : ℤ) - j) ≤ (A.B.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 (j + 1)) (E.atom_collection (j + 1))).toReal := by
    intro j _
    have reduce_polynomial_identity_to_S := frobenius_twist_evaluation A E ℓ s u j G hk hs hu h0 h1
    simp only [hf, witt_vector_structure_algebraic_number_theory_minkowski.submodule_rel_value]
    push_cast
    exact ENNReal.toReal_mono (ell_adic_ev_ne_top E ℓ (j + 1)) reduce_polynomial_identity_to_S
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ =>
            ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.total_rank_sum), f ((E.total_rank_sum : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.total_rank_sum), (A.B.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 (j + 1))
        (E.atom_collection (j + 1))).toReal :=
        Finset.sum_le_sum opaque_X_property_from_group_data
    _ = degree_bound_main_theorems.sum_to_real A E ℓ := rfl

theorem log_inequality_bound_padic_matrix_height_bounds_2 (k R H : ℕ) :
    400 * ((k * R : ℕ) : ℝ) ^ 2 * Real.log (2 * (H : ℝ) * (k * R : ℕ)) ≤
        error_term_bound_sieve_bilinear_intersection_axioms 2000 k R H := by
  have nonvanishing_log_representation : 0 ≤ Real.log (2 * (H : ℝ) * (k * R : ℕ)) := by
    have h := Real.log_natCast_nonneg (2 * H * (k * R))
    push_cast at h ⊢
    exact h
  have hsq : (0 : ℝ) ≤ ((k * R : ℕ) : ℝ) ^ 2 := by positivity
  unfold error_term_bound_sieve_bilinear_intersection_axioms
  push_cast at nonvanishing_log_representation hsq ⊢
  nlinarith [mul_nonneg hsq nonvanishing_log_representation]

end ell_adic_step_quadratic_bounds

open ell_adic_step_quadratic_bounds in
theorem implies_bilinear_form_box_bounds (h_intro_4 : degree_bound_main_theorems.elliptic_integral_height_bounds) (frobenius_twist_evaluation : degree_bound_main_theorems.relation_bound_statement) : existence_integer_interval_bound := by
  intro A k R H N z C q s u G L a₀ hk hs hu hN hsN hL
  have h0 : C.E.twisted_all_steps_in_complement (0, 1) := by
    have h := degree_bound_main_assembly.diophantine_configuration_approximation.sqrt_2 C (s := 0) fun v e => hN v (by exact_mod_cast e.symm)
    simpa using h
  have h1 : C.E.twisted_all_steps_in_complement ((s : A.F), 1) := degree_bound_main_assembly.diophantine_configuration_approximation.sqrt_2 C hsN
  have h_summable_eval : C.ef 0 = C.E.ef (0, 1) := by simp [masking_structure.step_function_structure_matrix_step_filtration_foundations.ef]
  have h_matrix_eq : C.E.total_rank_sum = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, C.range]
  set energy_sum_def : ℝ := ∑ v, A.D (z v) - A.D (C.ef 0) + error_term_bound_sieve_bilinear_intersection_axioms 2000 k R H with h_energy_sum
  set f : ℤ → ℝ := fun a => A.B.prime_sum_log_relation q (u ^ G) ((C.ef 0).step a)
      ((C.ef s).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ energy_sum_def := by
    classical
    set S := (measure_minkowski_constructions.mirror_pair_structure.support_function_set (Algebra.norm ℤ (u ^ G)).natAbs).erase q with hS
    have hT := h_intro_4 A C.E h0 S
    rw [h_matrix_eq, C.H_eq_via_subtype] at hT
    simp only [C.approximation_step_frobenius_approximation_convergence] at hT
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ S, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            A.B.submodule_rel_value ℓ (u ^ G) ((C.E.ef (0, 1)).step a)
            ((C.E.ef ((s : A.F), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, witt_vector_structure_algebraic_number_theory_minkowski.prime_sum_log_relation, Finset.mul_sum, masking_structure.step_function_structure_matrix_step_filtration_foundations.ef, hS]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ S, Real.log ℓ * degree_bound_main_theorems.sum_to_real A C.E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (sum_step_bound_relation frobenius_twist_evaluation C.E hk hs hu h0 h1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ S, degree_bound_main_theorems.sum_to_real A C.E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ energy_sum_def := by
          rw [h_energy_sum, h_summable_eval]
          linarith [log_inequality_bound_padic_matrix_height_bounds_2 k R H]
  have kernel_nonzero : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le kernel_nonzero (f := fun a => (L : ℝ) * f a)
    (g := fun _ => energy_sum_def) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace ev_coeff_nat_abs_bound

theorem ev_coeff_nat_abs_le_one (e : ℕ) (k : Unit) (i : Fin e) : (padic_matrix_height_bounds.ev 0 e k i).natAbs ≤ 1 := by
  rw [padic_matrix_height_bounds.ev_entry_is_power]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · simp [h]
  · simp [zero_pow h.ne']

end ev_coeff_nat_abs_bound

theorem implies_degree_bound_main_theorems_2 : ∀ (_ : bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.degree_subtract_image_bound), degree_subadditivity_under_map := by
  intro h_degree_bound_21 A e S hS
  have h := h_degree_bound_21 A (padic_matrix_height_bounds.ev 0 e) S 1 hS one_ne_zero (ev_coeff_nat_abs_bound.ev_coeff_nat_abs_le_one e)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Fintype.card_unit,
      Fintype.card_fin] at h
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace coprime_pair_iteration_bounds

theorem tower_step_preserves_membership (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (e : ℕ) : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (E.atom_collection e) :=
  (E.unit_set_membership_of_bounds (fun v => (E.fin v).2) e e).2

theorem coprime_pair_max_nat_abs_ge_one {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem natAbs_power_bound (p : ℤ × ℤ) (j : ℕ) (u : Unit) (i : Fin (j + 1)) :
    (pair_to_monomial_matrix p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [pair_to_monomial_matrix, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
      (Nat.pow_le_pow_left (le_max_right _ _) _)

theorem step_evaluation_identity (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) {p : ℤ × ℤ}
    (hp : E.twisted_all_steps_in_complement ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) : (E.atom_collection (j + 1)).map (matrix_map_int_to_ring A.F (pair_to_monomial_matrix p (j + 1))) =
      (E.ef ((p.1 : A.F), (p.2 : A.F))).step ((E.total_rank_sum : ℝ) - j) := by
  have hidx : E.top_index ((E.total_rank_sum : ℝ) - j) = j + 1 := by
    show ((E.total_rank_sum : ℤ) - ⌈(E.total_rank_sum : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.total_rank_sum : ℝ) - j⌉ = (E.total_rank_sum : ℤ) - j := by
      rw [show (E.total_rank_sum : ℝ) - j = (((E.total_rank_sum : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.step_map_divisor_eval hp, hidx]
  exact congrArg (fun t => (E.atom_collection (j + 1)).map t) (pair_fn_commutes_with_map (Int.castRingHom A.F) p (j + 1))

end coprime_pair_iteration_bounds

open coprime_pair_iteration_bounds in
theorem implies_degree_bound_main_theorems_3 : ∀ (_ : bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.degree_subtract_image_bound), stepwise_defect_bound := by
  intro h_degree_bound_21 A k E p j hcop hp hj
  have pos := coprime_pair_max_nat_abs_ge_one hcop
  have K := h_degree_bound_21 A (pair_to_monomial_matrix p (j + 1)) (E.atom_collection (j + 1)) (max p.1.natAbs p.2.natAbs ^ j)
    (tower_step_preserves_membership A E (j + 1)) (pow_ne_zero j (by omega)) (natAbs_power_bound p j)
  rw [step_evaluation_identity A E hp j, Fintype.card_fin, Fintype.card_unit, Nat.cast_pow, Real.log_pow] at K
  have hm : entropy_bound_m (j + 1 + 1) ≤ entropy_bound_m (4 * E.total_rank_sum + 1) := scaled_c0_times_lambda_sq_is_monotone (by omega)
  have h₀ := nonneg_something (4 * E.total_rank_sum + 1)
  have hK : defect_of_submodule A (E.atom_collection (j + 1)) (pair_to_monomial_matrix p (j + 1)) ≤
      finite_strict_complete_distance.log_cubed_bound ((E.ef ((p.1 : A.F), (p.2 : A.F))).step ((E.total_rank_sum : ℝ) - j)) * (j * ht p) + 2 * entropy_bound_m
          (j + 1 + 1) := by
    unfold defect_of_submodule
    rw [ht, step_evaluation_identity A E hp j]
    exact K
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace padic_valuation_coefficient_bounds
open bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds

theorem natAbs_pow_mul_le_pow {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (a b : ℕ) :
    ((-β) ^ a * α ^ b).natAbs ≤ M ^ (a + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_neg, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hβ a) (Nat.pow_le_pow_left hα b)

theorem natAbs_bound_padic_valuation_coefficient_bounds_2 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ)
    (j : Fin e)
    (m : Fin (e + 1)) : (matrix_step_filtration_foundations.sylvester_upper_matrix α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold matrix_step_filtration_foundations.sylvester_upper_matrix
  split_ifs with h
  · have hm := m.2
    have hj := j.2
    calc _ ≤ M ^ ((m - j - 1 : ℕ) + (e - (m - j) : ℕ)) := natAbs_pow_mul_le_pow hα hβ _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

theorem natAbs_bound_padic_valuation_coefficient_bounds_3 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ)
    (j : Fin e)
    (m : Fin (e + 1)) : (matrix_step_filtration_foundations.sylvester_lower_matrix α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold matrix_step_filtration_foundations.sylvester_lower_matrix
  split_ifs with h
  · have hj := j.2
    calc _ ≤ M ^ ((j - m : ℕ) + (e - 1 - (j - m) : ℕ)) := natAbs_pow_mul_le_pow hβ hα _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

variable (A : masking_structure) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem map_mul_multiplicative_matrix_product_submodule_identities (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : matrix_map_int_to_ring A.F (s * t) =
    matrix_map_int_to_ring A.F s * matrix_map_int_to_ring A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

omit [Fintype ι] [Fintype κ] in
theorem comap_smul_one_eq_scalar [DecidableEq ι] (q : ℤ) : matrix_map_int_to_ring A.F (q • (1 : Matrix ι ι ℤ)) =
    (q : A.F) • 1 := by
  ext i j
  simp only [matrix_map_int_to_ring, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem map_l_map_r_eq_id [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) : (S.map (matrix_map_int_to_ring A.F l)).map (matrix_map_int_to_ring A.F t) = S := by
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, ← map_mul_multiplicative_matrix_product_submodule_identities, h, comap_smul_one_eq_scalar,
    matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_map_smul_matrix_eq (Int.cast_ne_zero.2 hq).isUnit, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]

theorem map_l_intersect_kernel_r_trivial [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) :
    S.map (matrix_map_int_to_ring A.F l) ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F t) (⊥ : A.M.Sub ι) = ⊥ := by
  rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_inf_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, ← map_mul_multiplicative_matrix_product_submodule_identities, h, comap_smul_one_eq_scalar,
    matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_comap_smul_matrix_eq (Int.cast_ne_zero.2 hq).isUnit, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_one, inf_bot_eq,
        matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_3]

theorem mapped_submodule_le_bottom_bound [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (h : t * l = q • 1) (hs : s * l = 1) (S : A.M.Sub ι) :
    S.map (matrix_map_int_to_ring A.F l) ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F t - matrix_map_int_to_ring A.F (q • s)) (⊥ : A.M.Sub ι) := by
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_map_le_comap_iff, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap, ← height_congruence.matrix_map_sub, ← map_mul_multiplicative_matrix_product_submodule_identities,
      Matrix.sub_mul, h,
    Matrix.smul_mul, hs, sub_self, show matrix_map_int_to_ring A.F (0 : Matrix ι ι ℤ) =
        0 from Matrix.map_zero _ Int.cast_zero,
    matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_zero]
  exact le_top

theorem padic_val_weighted_bound [DecidableEq ι] (ℓ : Nat.Primes) {l : Matrix κ ι ℤ}
    {t s : Matrix ι κ ℤ} {q : ℤ}
    (hq : q ≠ 0) (h : t * l = q • 1) (hs : s * l = 1) {S : A.M.Sub ι}
    (hX : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (S.map (matrix_map_int_to_ring A.F l))) :
    padicValInt ℓ q * finite_strict_complete_distance.log_cubed_bound S ≤ (A.B.local_relation_at_prime ℓ t (S.map (matrix_map_int_to_ring A.F l))).toReal := by
  have kernel_nonzero : A.B.local_relation_at_prime ℓ t (S.map (matrix_map_int_to_ring A.F l)) ≠ ∞ := by
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top (A.dg.summable t _ hX) ℓ (by
      rw [htop, ENNReal.mul_top hℓ])
  have group_action_jet_smoothness : (S.map (matrix_map_int_to_ring A.F l)).map (matrix_map_int_to_ring A.F s) = S := by
    simpa using map_l_map_r_eq_id A one_ne_zero (by rw [hs, one_smul]) S
  have e := bilinear_form_congruence_invariance_result height_map_properties_holds A ℓ t (q • s) (S.map (matrix_map_int_to_ring A.F l)) (mapped_submodule_le_bottom_bound A h hs S)
  rw [e, submodular_transfer height_map_properties_holds A ℓ q s _ hq, group_action_jet_smoothness] at kernel_nonzero ⊢
  rw [ENNReal.toReal_add (fun h' => kernel_nonzero (by rw [h', top_add])) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _))]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem log_abs_weighted_bound [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1)
    (hs : s * l = 1) {S : A.M.Sub ι} (hX : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (S.map (matrix_map_int_to_ring A.F l))) :
    finite_strict_complete_distance.log_cubed_bound S * Real.log |(q : ℝ)| ≤ A.B.galois_action_hom t (S.map (matrix_map_int_to_ring A.F l)) := by
  have hsum : Summable fun ℓ : Nat.Primes =>
      Real.log ℓ * (A.B.local_relation_at_prime ℓ t (S.map (matrix_map_int_to_ring A.F l))).toReal := by
    refine (ENNReal.summable_toReal (A.dg.summable t _ hX)).congr fun ℓ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
  refine hasSum_le (fun ℓ => ?_) ((log_absval_as_sum_padic_valuations q).mul_left (finite_strict_complete_distance.log_cubed_bound S)) hsum.hasSum
  have := mul_le_mul_of_nonneg_left (padic_val_weighted_bound A ℓ hq h hs hX) (Real.log_natCast_nonneg ℓ)
  linarith

theorem real_mul_ineq (e : ℕ) {L m : ℝ} (hL : e = 0 → L = 0) :
    L * m ≤ L * (e * m) - L * (((e - 1 : ℕ) : ℝ) * m) := by
  rcases e with _ | e
  · simp [hL rfl]
  · rw [Nat.add_sub_cancel]
    push_cast
    linarith

theorem degree_reduction_bound (h_degree_bound_21 : bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.degree_subtract_image_bound) {e : ℕ}
    {l : Matrix (Fin (e + 1)) (Fin e) ℤ}
    {s t : Matrix (Fin e) (Fin (e + 1)) ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * l = 1)
    (h : t * l = c ^ e • 1)
    (hb : ∀ k i, (t k i).natAbs ≤ c.natAbs ^ (e - 1)) {S : A.M.Sub (Fin e)}
    (hS : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S) :
    A.dg.deg (S.map (matrix_map_int_to_ring A.F l)) ≤ A.dg.deg S - finite_strict_complete_distance.log_cubed_bound S * Real.log (c.natAbs : ℝ) + 2 * entropy_bound_m
        (2 * e + 1) := by
  have hX : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (S.map (matrix_map_int_to_ring A.F l)) := matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.map _ hS
  have hq : c ^ e ≠ 0 := pow_ne_zero e hc
  have K := h_degree_bound_21 A t (S.map (matrix_map_int_to_ring A.F l)) (c.natAbs ^ (e - 1)) hX
      (pow_ne_zero _ (Int.natAbs_ne_zero.2 hc)) hb
  rw [map_l_intersect_kernel_r_trivial A hq h, map_l_map_r_eq_id A hq h, (degree_bot_top_vanishing_height_correction_bilinear_congruence_3 A).1, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow] at K
  have T := log_abs_weighted_bound A hq h hs hX
  rw [Int.cast_pow, abs_pow, Real.log_pow, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast] at T
  have hm := real_mul_ineq e (L := finite_strict_complete_distance.log_cubed_bound S) (m := Real.log (c.natAbs : ℝ)) fun he => by
    subst he
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_eq_of_isEmpty S ⊥, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation]
  have card : e + 1 + e = 2 * e + 1 := by omega
  rw [card] at K
  nlinarith

end padic_valuation_coefficient_bounds

open padic_valuation_coefficient_bounds in
theorem degree_drop_under_map_trivial : ∀ (_ : bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.degree_subtract_image_bound), degree_drop_under_map_degree_bound_main_theorems_3 := by
  intro h_degree_bound_21 A p e S hcop hS
  obtain ⟨s, hs⟩ := matrix_step_filtration_foundations.coprime_sylvester_invertible hcop.symm.neg_right e
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have hc : p.2 ≠ 0 := fun h₀ => by
      have : p.1 = 0 := by rw [h₀] at h; omega
      rw [this, h₀] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := degree_reduction_bound A h_degree_bound_21 hc hs (matrix_step_filtration_foundations.upper_sylvester_times_sylvester_eq_alpha_pow _ _ e)
      (natAbs_bound_padic_valuation_coefficient_bounds_2 le_rfl (by rw [Int.natAbs_neg]; exact h) e) hS
    rw [ht, max_eq_right h]
    exact K
  · have hc : -p.1 ≠ 0 := fun h₀ => by
      have h₁ : p.1 = 0 := neg_eq_zero.1 h₀
      have : p.2 = 0 := by rw [h₁] at h; omega
      rw [h₁, this] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := degree_reduction_bound A h_degree_bound_21 hc hs (matrix_step_filtration_foundations.lower_sylvester_times_sylvester_eq_beta_pow _ _ e)
      (natAbs_bound_padic_valuation_coefficient_bounds_3 (M := (-p.1).natAbs) (by rw [Int.natAbs_neg]; exact h) le_rfl e) hS
    rw [ht, max_eq_left h]
    rwa [Int.natAbs_neg] at K

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

end

end
