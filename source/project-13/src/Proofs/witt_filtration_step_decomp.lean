import Proofs.degree_bound_filtration
import Proofs.step_function_copair_integral
import Proofs.step_function_boundedness
import Proofs.diophantine_approximation
import Proofs.scaled_distance_bound_chain
import Proofs.stepped_point_degree_decomposition
import Proofs.orthogonal_pair_projection

section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace padic_val_inequality_variant

variable (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k)

theorem b_trivial_submodule_zero (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.prime_eval_at_point ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [witt_vector_structure_algebraic_number_theory_minkowski.prime_eval_at_point, A.B.uniform_avg_eq, (A.prime_subgroup ℓ).lattice_map_bot_is_bot, ring_like_structure_on_relation.limit_of_bottom_is_zero n.pt.2]

theorem b_top_submodule_zero_on_kernel (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.prime_subgroup ℓ).atom_2 n = 0) :
    A.B.prime_eval_at_point ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := ring_like_structure_on_relation.limit_of_full_space (ι := Unit) n.pt.2
  rw [ring_like_structure_on_relation.sub_pow_unit_eq_id] at top
  rw [witt_vector_structure_algebraic_number_theory_minkowski.prime_eval_at_point, A.B.uniform_avg_eq, (A.prime_subgroup ℓ).matrix_sub_top_eq_pow, top]
  exact mul_eq_zero_of_right _ hn

theorem b_as_sum_of_steps (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y R) {n : A.X ℓ}
    (hn : (A.prime_subgroup ℓ).atom_2 n = 0) :
    (A.prime_subgroup ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.prime_eval_at_point ℓ (y.step i) n := by
  rw [(A.prime_subgroup ℓ).bilinear_form_integral_representation y ((bounded_iff.2 hy).delta_bounded_finite_range one_pos) n hn]
  simp only [← A.B.uniform_avg_eq]
  exact hy.integral_discretization (fun S => A.B.prime_eval_at_point ℓ S n) (b_trivial_submodule_zero A ℓ n) (b_top_submodule_zero_on_kernel A ℓ hn)

theorem ev_pairing_matrix_identity (u : ℤ) (e : ℕ) : matrix_map_int_to_ring A.F (padic_matrix_height_bounds.ev u e) = pair_to_monomial_matrix ((u : A.F), 1) e := by
  ext r i
  simp [pair_to_monomial_matrix]

theorem sum_reindex_interval_to_range (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.total_rank_sum : ℤ)) E.total_rank_sum, f (E.top_index i) =
    ∑ e ∈ Finset.range (2 * E.total_rank_sum), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.total_rank_sum - i).toNat) (fun e => E.total_rank_sum - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, matrix_step_function_data_structure.top_index, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem sum_range_decomposition : ∑ e ∈ Finset.range (2 * E.total_rank_sum), E.density_x (e + 1) = E.total_rank_sum + ∑ v, (E.z v).step_mean := by
  have cubic_growth_dominance := E.norm_divisor_shifted_formula_public 0
  have zero : finite_strict_complete_distance.log_cubed_bound (E.atom_collection 0) = 0 := by rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_eq_of_isEmpty (E.atom_collection 0) ⊥, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation]
  rw [zero_add (2 * E.total_rank_sum)] at cubic_growth_dominance
  refine (Finset.sum_range_sub (fun e => finite_strict_complete_distance.log_cubed_bound (E.atom_collection e)) _).trans ?_
  rw [zero, cubic_growth_dominance, A.top_val, Finset.sum_add_distrib]
  simp [matrix_step_function_data_structure.total_rank_sum, add_comm]

theorem at_zero_vanishes_operator_sum_step_decomposition_3 (z : A.M.F) (R : ℕ) : (E.make_bound_element 0).local_energy_density 1 z R = 0 := by
  have e : E.make_bound_element 0 = integral_element_structure.const ⊥ := integral_element_structure.ext
      (funext fun e' => (E.chain_zero_is_bot e').trans (integral_element_structure.const_bot_eval e').symm)
  rw [e, integral_element_structure.local_energy_density, integral_element_structure.const_theta_identity _ (by simp), integral_element_structure.const_growth_rate, map_bot_family_eq_bot, bot_inf_eq, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation,
      finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation,
    mul_zero, sub_zero]

theorem high_index_equals_constant {z : A.M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) {e : ℕ} (he : 2 * E.total_rank_sum < e) :
    (E.make_bound_element e).local_energy_density 1 z R = z.step_mean := by
  have top : E.make_bound_element e = integral_element_structure.const ⊤ := integral_element_structure.ext
      (funext fun e' => (E.chain_large_is_top he e').trans (integral_element_structure.const_top_eval e').symm)
  rw [top, integral_element_structure.local_energy_density, integral_element_structure.const_theta_identity _ (by simp), integral_element_structure.const_growth_rate, pi_submodule_top_eq_top, top_inf_eq, reverse_window_sequence, rank_iSup_family,
    Fin.sum_univ_eq_sum_range fun i => finite_strict_complete_distance.log_cubed_bound (z.step (R - i)), ← hz.F_image_has_zero_mean, finite_strict_complete_distance.top_val,
        add_sub_cancel_right]

theorem h_sum_formula {z : A.M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) : (E.h A.top_val).local_energy_density 1 z R =
    ∑ e ∈ Finset.range (2 * E.total_rank_sum), (E.make_bound_element (e + 1)).local_energy_density 1 z R - E.total_rank_sum * z.step_mean := by
  have ae : (fun a : ℝ => (E.make_bound_element (E.top_index a)).local_energy_density 1 z R - if a < 0 then z.step_mean else 0) =ᵐ[volume]
      fun a => (E.make_bound_element (E.top_index a)).local_energy_density 1 z R - if a ≤ 0 then z.step_mean else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.total_rank_sum : ℤ)) E.total_rank_sum, (if (i : ℝ) ≤ 0 then z.step_mean else 0) =
      E.total_rank_sum * z.step_mean := by
    have : (Finset.Ioc (-(E.total_rank_sum : ℤ)) E.total_rank_sum).filter (fun i : ℤ => (i : ℝ) ≤ 0) =
        Finset.Ioc (-(E.total_rank_sum : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [integral_step_function_as_sum_entropy_decomposition_determinant one_pos (r := E.total_rank_sum) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, sum_reindex_interval_to_range A E fun e => (E.make_bound_element e).local_energy_density 1 z R]
  · simp only [div_one, one_mul, matrix_step_function_data_structure.top_index, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.total_rank_sum : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [high_index_equals_constant A E hz (by rw [matrix_step_function_data_structure.top_index]; omega), ite_eq_left (ha.trans (by simp)),
        sub_self]
  · have : (E.total_rank_sum : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.top_index a = 0 by rw [matrix_step_function_data_structure.top_index]; omega, at_zero_vanishes_operator_sum_step_decomposition_3,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

end padic_val_inequality_variant

open padic_val_inequality_variant in
theorem holds_degree_bound_main_theorems (h : matrix_submodule_truncation_bounds) : padic_val_inequality_variant := by
  intro A k E ℓ u z R h₀ hu hoff fin hz
  have approximation_step_frobenius_approximation_convergence := E.ratio_bound_at_origin hoff.1
  rw [E.step_identity_on_valid_points hoff] at approximation_step_frobenius_approximation_convergence
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.total_rank_sum)) =>
    h A E ℓ h₀ hu hoff fin hz (e + 1)
  rw [b_as_sum_of_steps A ℓ approximation_step_frobenius_approximation_convergence ((A.prime_subgroup ℓ).norm_map_lipschitz_and_bilinear_bounds _ 0).2.1]
  simp only [E.step_map_divisor_eval hoff, ← ev_pairing_matrix_identity]
  rw [sum_reindex_interval_to_range A E fun e => A.B.prime_eval_at_point ℓ ((E.atom_collection e).map (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.ev u e))) _,
      h_sum_formula A E hz, sum_to_real]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum,
    sum_range_decomposition A E]
  ring

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations normed_smul_metric_space entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_2.Sub bounded_height_framework.algebraic_number_theory_minkowski

theorem step_bound_property_degree_bound_main_theorems_3 : step_bound_property_degree_bound_main_theorems_2 := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) A.F := !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, Matrix.det_fin_two]
  have pt : matrix_to_pair g = (s, 1) := by simp [hg, matrix_to_pair]
  have idx : E.top_index ((E.total_rank_sum : ℝ) - j) = j + 1 := by
    rw [matrix_step_function_data_structure.top_index, show ((E.total_rank_sum : ℝ) - j : ℝ) =
        ((E.total_rank_sum - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have truncation_submodule := pair_valuation_existence.step_height_bound_general E.tomatrix_step_function_data_structure hk det (pt ▸ hs) ((E.total_rank_sum : ℝ) - j) (j + 1)
  rw [pt, E.step_identity_on_valid_points hs, show E.mk_step_function_data.step ((E.total_rank_sum : ℝ) - j) =
      E.make_bound_element (j + 1) from congrArg E.make_bound_element idx] at truncation_submodule
  have one : trunc A.F (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.atom_collection (j + 1)).reindex_T (matrix_to_companion_matrix g (j + 1)) ≤ (E.make_bound_element (j + 1)).truncation_submodule g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]; exact sub_comap_mono _ (E.single_lower_le_upper_bound le_rfl))
  have unit := (charpoly_det_nonzero det (j + 1)).isUnit
  have back : E.atom_collection (j + 1) = ((E.atom_collection (j + 1)).reindex_T (matrix_to_companion_matrix g (j + 1))).map
      (matrix_to_companion_matrix g (j + 1)) := by
    rw [sub_map_eq_comap_of_inverse_submodule_lattice_operations_2 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), sub_comap_comap,
      Matrix.mul_nonsing_inv _ unit, sub_comap_one]
  refine back.le.trans (sub_map_mono _ ((low.trans truncation_submodule).trans (pi_submodule_mono fun i => step_function_structure_entropy_decomposition_determinant.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace relation_bound_statement

theorem unit_matrix_scalar_mul_main_estimates_and_descent {R : Type} [CommRing R] {ι : Type} [Fintype ι] (a : R)
    (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => a) * t = a • t := by
  ext x i
  simp [Matrix.mul_apply]

theorem matrix_of_mul_unit {R : Type} [CommRing R] (a b : R) :
    (Matrix.of fun _ _ : Unit => a * b) = (Matrix.of fun _ _ : Unit => a) * Matrix.of fun _ _ :
        Unit => b := by
  ext x y
  simp [Matrix.mul_apply]

theorem binomial_expansion_of_power {R : Type} [CommRing R] (a : R) (e : ℕ) :
    matrix_step_filtration_foundations.pair_to_monomial_matrix (a, 1) e = ∑ i : Fin e, a ^ (i : ℕ) • matrix_step_filtration_foundations.single_entry_row R e i := by
  ext x c
  simp [matrix_step_filtration_foundations.pair_to_monomial_matrix, matrix_step_filtration_foundations.single_entry_row, Matrix.sum_apply, Fin.val_inj]

theorem lattice_map_le_original {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit)
    (i : Fin e) :
    (matrix_step_filtration_foundations.singletons_iInf V).map (matrix_step_filtration_foundations.single_entry_row K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (matrix_step_filtration_foundations.pi_sub_mem_iff V x).1 hx i
  convert hx' using 1
  funext k
  simp [mulVec_apply_x, matrix_step_filtration_foundations.single_entry_row, Fin.val_inj]

variable (A : masking_structure) (ℓ : Nat.Primes)

theorem op_monotone_x {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.computable_with_exp_bound) {S S' : (A.prime_subgroup ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

theorem op_image_le_total {ι : Type} [Fintype ι] (t : Matrix Unit ι A.computable_with_exp_bound) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.map_stab ℓ S) ≤ (A.prime_subgroup ℓ).T.o := by
  refine (A.B.tate_data ℓ t S).trans ?_
  rw [← (A.prime_subgroup ℓ).matrix_sub_top_eq_pow, ← A.B.uniform_avg_eq]
  exact (A.B.map_stab ℓ).mono le_top

theorem scalar_matrix_map_le (a : A.computable_with_exp_bound) (V : A.M.Sub Unit) :
    V.map (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (Matrix.of fun _ _ : Unit => a)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : base_tag_true A.M.W (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (Matrix.of fun _ _ : Unit => a)) x = (a : A.F) • x := by
    funext k
    simp [mulVec_apply_x]
  rw [e]
  exact V.1.smul_mem _ hx

end relation_bound_statement

open relation_bound_statement in
theorem step_bound_implies_relation_bound : ∀ (h : step_bound_property_degree_bound_main_theorems_2), relation_bound_statement := by
  intro h A k E ℓ s u j G hk hs hus h₀ hs'
  set V : Fin (j + 1) → A.M.Sub Unit := fun i =>
      (E.ef ((s : A.F), 1)).step ((E.total_rank_sum : ℝ) - j - (i : ℕ) * k)
  set Y := A.B.map_stab ℓ ((E.ef ((s : A.F), 1)).step ((E.total_rank_sum : ℝ) - j - G * k)) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.prime_subgroup ℓ).T.o
  set g : Matrix (Fin 2) (Fin 2) A.computable_with_exp_bound := !![1, s; 0, 1]
  set C : Fin (j + 1) → Matrix Unit (Fin (j + 1)) A.computable_with_exp_bound :=
      fun i => matrix_step_filtration_foundations.single_entry_row A.computable_with_exp_bound (j + 1) i * matrix_step_filtration_foundations.matrix_to_companion_matrix g (j + 1)
  have hΓ := h A E (s : A.F) j hk hs'
  have coef : ∀ i, A.B.op ℓ (C i) (A.B.map_stab ℓ (E.atom_collection (j + 1))) ≤ A.B.map_stab ℓ (V i) := by
    intro i
    refine (A.B.tate_data ℓ _ _).trans ((A.B.map_stab ℓ).mono ((matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ hΓ).trans ?_))
    have hg : (!![1, -(s : A.F); 0, 1] : Matrix (Fin 2) (Fin 2) A.F) * g.map
        (algebraMap A.computable_with_exp_bound A.F) = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (matrix_step_filtration_foundations.single_entry_row A.computable_with_exp_bound (j + 1) i).map (algebraMap A.computable_with_exp_bound A.F) = matrix_step_filtration_foundations.single_entry_row A.F (j + 1) i := by
      ext x c
      simp [matrix_step_filtration_foundations.single_entry_row, apply_ite (algebraMap A.computable_with_exp_bound A.F)]
    have ht : matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (C i) * matrix_step_filtration_foundations.matrix_to_companion_matrix !![1, -(s : A.F); 0, 1] (j + 1) =
        matrix_step_filtration_foundations.single_entry_row A.F (j + 1) i := by
      rw [matrix_map_algebra_map_algebraic_number_theory_minkowski_3, Matrix.map_mul, hc, matrix_step_filtration_foundations.charpoly_map_commute, Matrix.mul_assoc, ← matrix_step_filtration_foundations.charpoly_mul_reversal, hg,
          matrix_step_filtration_foundations.charpoly_one_x,
        Matrix.mul_one]
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, ht]
    exact lattice_map_le_original _ i
  have homogeneous_form_eval_diophantine_approximation_main_2 : matrix_map_int_to_ring A.computable_with_exp_bound (padic_matrix_height_bounds.ev 0 (j + 1)) =
      ∑ i : Fin (j + 1), (Matrix.of fun _ _ : Unit => (-s) ^ (i : ℕ)) * C i := by
    have h1 : matrix_step_filtration_foundations.matrix_to_companion_matrix !![1, -s; 0, 1] (j + 1) * matrix_step_filtration_foundations.matrix_to_companion_matrix g (j + 1) = 1 := by
      rw [← matrix_step_filtration_foundations.charpoly_mul_reversal]
      have : g * !![1, -s; 0, 1] = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, matrix_step_filtration_foundations.charpoly_one_x]
    have h0 : matrix_map_int_to_ring A.computable_with_exp_bound (padic_matrix_height_bounds.ev 0 (j + 1)) = matrix_step_filtration_foundations.pair_to_monomial_matrix ((0 : A.computable_with_exp_bound), 1) (j + 1) := by
      simpa [matrix_map_int_to_ring] using matrix_step_filtration_foundations.pair_fn_commutes_with_map (Int.castRingHom A.computable_with_exp_bound) ((0 : ℤ), (1 : ℤ)) (j + 1)
    calc matrix_map_int_to_ring A.computable_with_exp_bound (padic_matrix_height_bounds.ev 0 (j + 1))
        = matrix_step_filtration_foundations.pair_to_monomial_matrix ((0 : A.computable_with_exp_bound), 1) (j + 1) * matrix_step_filtration_foundations.matrix_to_companion_matrix !![1, -s; 0, 1] (j + 1) * matrix_step_filtration_foundations.matrix_to_companion_matrix g
            (j + 1) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one, h0]
      _ = matrix_step_filtration_foundations.pair_to_monomial_matrix (-s, 1) (j + 1) * matrix_step_filtration_foundations.matrix_to_companion_matrix g (j + 1) := by
          rw [matrix_step_filtration_foundations.matrix_map_vec_mul]
          simp
      _ = _ := by
          rw [binomial_expansion_of_power, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, unit_matrix_scalar_mul_main_estimates_and_descent]
  have key : (A.B.map_stab ℓ (E.atom_collection (j + 1))).map (padic_matrix_height_bounds.ev 0 (j + 1)) ≤ Y := by
    rw [← A.B.op_matrix_map_eq, homogeneous_form_eval_diophantine_approximation_main_2]
    refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.map_stab ℓ (E.atom_collection (j + 1))) ≤ Y)
      (fun a b ha hb => (A.B.op_add ℓ a b _).trans (sup_le ha hb)) ?_ fun i _ => ?_
    · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => u ^ G : Matrix Unit Unit A.computable_with_exp_bound))
          (o := Fin (j + 1)),
        A.B.op_mul]
      exact le_sup_of_le_right (op_monotone_x A ℓ _ (op_image_le_total A ℓ _ _))
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · rw [A.B.op_mul]
      refine le_sup_of_le_left ((op_monotone_x A ℓ _ (coef i)).trans ((A.B.tate_data ℓ _ _).trans
        ((A.B.map_stab ℓ).mono ((scalar_matrix_map_le A _ _).trans (step_function_structure_entropy_decomposition_determinant.anti _ ?_)))))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨b, hb⟩ : u ^ G ∣ (-s) ^ (i : ℕ) :=
        (pow_dvd_pow_of_dvd (dvd_neg.2 hus) G).trans (pow_dvd_pow _ hi)
      rw [hb, matrix_of_mul_unit, Matrix.mul_assoc, A.B.op_mul, A.B.op_mul]
      refine le_sup_of_le_right (op_monotone_x A ℓ _ ?_)
      rw [← A.B.op_mul]
      exact op_image_le_total A ℓ _ _
  have e0 : (E.ef (0, 1)).step ((E.total_rank_sum : ℝ) - j) =
      (E.atom_collection (j + 1)).map (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.ev 0 (j + 1))) := by
    rw [matrix_submodule_construction.derivation_step_map_identity E.tomatrix_step_function_data_structure h₀ j]
    congr 1
    simpa [matrix_map_int_to_ring] using (matrix_step_filtration_foundations.pair_fn_commutes_with_map (Int.castRingHom A.F) ((0 : ℤ), (1 : ℤ)) (j + 1)).symm
  calc (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ ((E.ef (0, 1)).step ((E.total_rank_sum : ℝ) - j))) Y
      ≤ (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ ((E.ef (0, 1)).step ((E.total_rank_sum : ℝ) - j)))
          ((A.B.map_stab ℓ (E.atom_collection (j + 1))).map (padic_matrix_height_bounds.ev 0 (j + 1))) +
        (A.prime_subgroup ℓ).T.rel ((A.B.map_stab ℓ (E.atom_collection (j + 1))).map (padic_matrix_height_bounds.ev 0 (j + 1))) Y :=
        distance_structure_entropy_decomposition_determinant.rel_triangle_inequality_modular_lattice_metric_3 _ _ _ _
    _ = A.B.local_relation_at_prime ℓ (padic_matrix_height_bounds.ev 0 (j + 1)) (E.atom_collection (j + 1)) := by
        rw [(A.prime_subgroup ℓ).T.rel_eq_zero_of_le_modular_lattice_metric key, add_zero, e0]
        rfl

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace edge_weight_invariant_properties

theorem quadratic_identity_for_f (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) {p : A.F × A.F} (hp : E.twisted_all_steps_in_complement p) :
    norm_from_origin (E.ef p).shift_by_neg_mean ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * E.total_rank_sum), finite_strict_complete_distance.log_cubed_bound (E.atom_collection (e + 1)) -
        (2 * E.total_rank_sum + 1) * ∑ v, (E.z v).step_mean - E.total_rank_sum *
            (E.total_rank_sum + 1) * A.M.top_val - (∑ v, (E.z v).step_mean) ^ 2 := by
  have a := matrix_step_filtration_foundations.matrix_step_function_data_structure.quadratic_sum_formula E.tomatrix_step_function_data_structure hp.1
  have b := matrix_step_filtration_foundations.matrix_step_function_data_structure.euclidean_sequence_length_sum E.tomatrix_step_function_data_structure hp.1
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_identity_on_valid_points E.tomatrix_step_function_data_structure hp] at a b
  have hm : top_val (A.M.Sub Unit) = 1 := A.top_val
  rw [step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomposition hm, b]
  linarith

theorem edge_weight_independent_of_endpoint (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) {p p' : A.F × A.F} (hp : E.twisted_all_steps_in_complement p)
    (hp' : E.twisted_all_steps_in_complement p') :
    norm_from_origin (E.ef p).shift_by_neg_mean = norm_from_origin (E.ef p').shift_by_neg_mean := by
  rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 (E.ef p).shift_by_neg_mean), ← Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 (E.ef p').shift_by_neg_mean),
    quadratic_identity_for_f A E hp, quadratic_identity_for_f A E hp']

end edge_weight_invariant_properties

open edge_weight_invariant_properties in
theorem diophantine_approximation_bound_bilinear_form_box_bounds_3 (h_intro_4 : degree_bound_main_theorems.elliptic_integral_height_bounds) (operator_sum_decomp : degree_bound_main_theorems.padic_val_inequality_variant) : diophantine_approximation_bound_bilinear_form_box_bounds_2 := by
  intro A k R H N z C hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_matrix_eq : C.E.total_rank_sum = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, C.range]
  have hs0 : ∀ v, (0 : A.computable_with_exp_bound) ≠ N v := fun v h => by
    have e : (0 : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have h_twisted_steps : C.E.twisted_all_steps_in_complement (0, 1) := by simpa using degree_bound_main_assembly.diophantine_configuration_approximation.sqrt_2 C hs0
  have integral_closure_span_bound : A.finite_step_range_condition (C.E.ef (0, 1)) := by
    simpa [masking_structure.step_function_structure_matrix_step_filtration_foundations.ef] using degree_bound_main_assembly.diophantine_configuration_approximation.fin C hs0
  have ideal_equals_truncation_under_degree_bound : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (C.E.ef (0, 1)) (k * R) := by
    simpa [masking_structure.step_function_structure_matrix_step_filtration_foundations.ef] using degree_bound_main_assembly.diophantine_configuration_approximation.evaluation_divisibility C hs0
  refine ⟨degree_bound_main_theorems.sum_to_real A C.E, ⟨fun ℓ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg,
      fun s => ?_⟩,
    fun q m => ?_⟩
  · refine (h_intro_4 A C.E h_twisted_steps s).trans ?_
    have hD := A.depth_nonnegative integral_closure_span_bound
    have nonvanishing_log_representation : 0 ≤ Real.log (2 * H * (k * R : ℝ)) := by
      have h := Real.log_natCast_nonneg (2 * H * (k * R))
      push_cast at h
      exact h
    simp only [error_term_bound_sieve_bilinear_intersection_axioms, C.approximation_step_frobenius_approximation_convergence, h_matrix_eq, C.H_eq_via_subtype]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) * R)) nonvanishing_log_representation]
  have := Fact.mk q.2
  set u : ℤ := (((q : ℕ) ^ m : ℕ) : ℤ) with hu
  have eigenspace_decomposition_ad_eigenspace_trichotomy : (0 : ℤ) < u := by rw [hu]; exact_mod_cast pow_pos q.2.pos m
  have hvu : padicValInt q u = m := by rw [hu, padicValInt.of_nat, padicValNat.prime_pow]
  have transcendence_basis_implies_intermediate_field_generation : ∀ v, (((q : ℕ) ^ m : ℕ) : A.computable_with_exp_bound) ≠ N v := fun v h => by
    have e : (((q : ℕ) ^ m : ℕ) : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have h_twisted_all_steps : C.E.twisted_all_steps_in_complement ((u : A.F), 1) := by simpa [hu] using degree_bound_main_assembly.diophantine_configuration_approximation.sqrt_2 C transcendence_basis_implies_intermediate_field_generation
  have e0 : C.ef 0 = C.E.ef (0, 1) := by simp [masking_structure.step_function_structure_matrix_step_filtration_foundations.ef]
  have e1 : C.ef ((q : ℕ) ^ m) = C.E.ef ((u : A.F), 1) := by simp [masking_structure.step_function_structure_matrix_step_filtration_foundations.ef, hu]
  obtain ⟨z', cubic_polynomial_log_height_main_inequality, pair_to_vector_embedding, -, decode_integer_from_nat⟩ := A.approximation_by_bounded_element integral_closure_span_bound (matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.exists_bounded ideal_equals_truncation_under_degree_bound) ((k : ℝ≥0)⁻¹)
  have h_step_filtration_2 : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z' (R + 1) := by
    have e : ⌈(((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ)⌉₊ = R := by
      rw [show (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ) = R by push_cast; field_simp]
      exact Nat.ceil_natCast R
    rwa [e] at pair_to_vector_embedding
  have G := operator_sum_decomp A C.E q h_twisted_steps eigenspace_decomposition_ad_eigenspace_trichotomy.ne' h_twisted_all_steps cubic_polynomial_log_height_main_inequality h_step_filtration_2
  rw [hvu] at G
  push_cast at G
  have norm_ratio_bound_special := matrix_step_filtration_foundations.norm_ratio_bound_special A.top_val C.E.tomatrix_step_function_data_structure hk 1 (by simp) (by simpa using h_twisted_steps) k (by simp)
    (by exact_mod_cast (show k ≠ 0 by omega)) z' (R + 1) h_step_filtration_2
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      neg_zero,
    NNReal.coe_natCast] at norm_ratio_bound_special
  have hm : top_val (A.M.Sub Unit) = 1 := A.top_val
  have short := step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance hm z' ((k : ℝ≥0)⁻¹ • C.E.ef (0, 1))
  rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps] at short
  have covering_property_fast_growing_bounds_algebraic : 0 ≤ norm_from_origin (C.E.ef (0, 1)).shift_by_neg_mean := norm_nonneg_normed_cone_structure_2 _
  have hQ : norm_from_origin (C.E.ef (0, 1)).shift_by_neg_mean ^ 2 / k - 2 * norm_from_origin (C.E.ef (0, 1)).shift_by_neg_mean ≤
      (C.E.h A.top_val).local_energy_density 1 z' (R + 1) - z'.step_mean * ∑ v, (C.E.z v).step_mean := by
    nlinarith [norm_ratio_bound_special, mul_le_mul_of_nonneg_right (short.trans decode_integer_from_nat) covering_property_fast_growing_bounds_algebraic]
  have hb : ((m : ℝ≥0) : ℝ) * ((norm_from_origin (C.E.ef (0, 1)).shift_by_neg_mean / k) ^ 2 - 2 *
      (norm_from_origin (C.E.ef (0, 1)).shift_by_neg_mean / k)) -
      2 * ((R : ℝ) + 1) * degree_bound_main_theorems.sum_to_real A C.E q / k ≤
      (A.prime_subgroup q).b ((k : ℝ≥0)⁻¹ • C.E.ef ((u : A.F), 1)) ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • z')) := by
    have h := (A.prime_subgroup q).b_scalar_linearity (k : ℝ≥0)⁻¹ 0 (C.E.ef ((u : A.F), 1)) ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • z'))
    rw [step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, NNReal.coe_natCast]
    have hm1 := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) m)
    have hG := (sub_le_sub_right hm1 (2 * ((R : ℝ) + 1) * degree_bound_main_theorems.sum_to_real A C.E q)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have h_log_height_nonneg_3 : norm_from_origin ((k : ℝ≥0)⁻¹ • C.E.ef (0, 1)).shift_by_neg_mean = norm_from_origin (C.E.ef (0, 1)).shift_by_neg_mean / k := by
    rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_normed_cone_structure, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : norm_from_origin ((k : ℝ≥0)⁻¹ • C.E.ef ((u : A.F), 1)).shift_by_neg_mean = norm_from_origin (C.E.ef (0, 1)).shift_by_neg_mean / k := by
    rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.norm_smul_normed_cone_structure, edge_weight_independent_of_endpoint A C.E h_twisted_all_steps h_twisted_steps, NNReal.coe_inv,
        NNReal.coe_natCast,
      inv_mul_eq_div]
  have hX : norm_from_origin (C.E.ef (0, 1)).shift_by_neg_mean / k ≤ R := by
    rw [div_le_iff₀ kpos]
    have h := partition_degree_bounds.bounded_norm_le_radius hm (Nat.cast_nonneg _) (bounded_iff.2 ideal_equals_truncation_under_degree_bound)
    push_cast at h
    linarith
  have step := bounded_height_framework.E.implication_chain_framework.approximation_transfer_3.scaled_distance_bounds.is_isometric_embedding_convex_comb (A.prime_subgroup q) _ _ z' (m : ℝ≥0) _ _ h_log_height_nonneg_3 hX1 decode_integer_from_nat hb
  rw [NNReal.coe_natCast] at step
  rw [e0, e1]
  refine step.trans ?_
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have opaque_X_property_from_group_data : (m : ℝ) ^ 2 * (8 * (norm_from_origin (C.E.ef (0, 1)).shift_by_neg_mean / k) + 4) +
      2 * m * (2 * ((R : ℝ) + 1) * degree_bound_main_theorems.sum_to_real A C.E q / k) ≤
      (m : ℝ) ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * degree_bound_main_theorems.sum_to_real A C.E q / k := by
    have h1 : (m : ℝ) ^ 2 * (8 * (norm_from_origin (C.E.ef (0, 1)).shift_by_neg_mean / k) + 4) ≤
        (m : ℝ) ^ 2 * (8 * R + 4) := by gcongr
    have h2 : 2 * (m : ℝ) * (2 * ((R : ℝ) + 1) * degree_bound_main_theorems.sum_to_real A C.E q / k) =
        4 * m * (R + 1) * degree_bound_main_theorems.sum_to_real A C.E q / k := by ring
    linarith
  linarith [Real.sqrt_le_sqrt opaque_X_property_from_group_data]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility

end

end
