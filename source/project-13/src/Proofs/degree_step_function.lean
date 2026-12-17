import Proofs.degree_bound_assembly
import Proofs.valuation_reduction_bound
import Proofs.frobenius_twist_limit
import Proofs.stepped_point_degree_decomposition

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_2.Sub

namespace degree_additivity_properties
variable (A : masking_structure) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem degree_preserved_by_transfer (e : ι ≃ κ) {S : A.M.Sub ι} (hS : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) : A.dg.deg T = A.dg.deg S := by
  rw [← A.dg.reindex e S hS]
  have act : ∀ x : ι → A.M.W, base_tag_true A.M.W (equivalence_permutation_matrix A.F e) x = fun k => x (e.symm k) :=
    matrix_vecMul_of_selection_matrix e.symm _ (fun k => by simp [equivalence_permutation_matrix]) fun k i hi => by
      simp only [equivalence_permutation_matrix, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  refine congrArg _ (sub_ext_iff_mem fun x => (h x).trans ?_)
  constructor
  · exact fun hx => ⟨_, hx, by simp [act]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [act] using hy

theorem degree_of_empty_index_is_zero [IsEmpty ι] (S : A.M.Sub ι) : A.dg.deg S = 0 := by
  have eq : ∀ S' : A.M.Sub ι, S' = ⊥ := fun S' => sub_ext_iff_mem fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S'.1.zero_mem⟩
  have hS : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S := eq S ▸ matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot ι
  have h := A.dg.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.Sub_sum hS hS)
  rw [eq (matroid_structure_entropy_decomposition_determinant_2.Sub.map _ _), ← eq S, A.dg.Sub_sum S S hS hS] at h
  linarith

theorem degree_subprod_eq_sum (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (S j)) →
    A.dg.deg (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι,
    (∀ j, A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (S j)) → A.dg.deg (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod S : A.M.Sub (ι × J)) = ∑ j,
        A.dg.deg (S j))
    ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine degree_preserved_by_transfer A ((Equiv.refl ι).prodCongr e) (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.Sub_prod fun j => hS (e j)) fun x => ?_
    rw [mem_sub_iSup, mem_sub_iSup]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (degree_of_empty_index_is_zero A _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← A.dg.Sub_sum _ _ (hS none) (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.Sub_prod hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine degree_preserved_by_transfer A e (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.Sub_sum (hS none) (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.Sub_prod hS')) fun x => ?_
    rw [mem_sub_iSup, mem_sub_sup, mem_sub_iSup, Option.forall]
    rfl

theorem degree_prod_eq_sum {U : ι → A.M.Sub Unit} (h : ∀ j, A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (U j)) :
    A.dg.deg (matrix_step_filtration_foundations.singletons_iInf U) = ∑ j, A.dg.deg (U j) := by
  rw [← degree_subprod_eq_sum A ι U h]
  refine degree_preserved_by_transfer A (Equiv.uniqueProd ι Unit) (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.Sub_prod h) fun x => ?_
  rw [mem_sub_iSup, matrix_step_filtration_foundations.pi_sub_mem_iff]
  rfl

theorem derivative_as_step_sum (y : A.M.F) {R : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y R) :
    A.D y = -∑ j ∈ Finset.range (2 * R), A.degree_2 (y.step ((R : ℝ) - j)) := by
  rw [masking_structure.D, hy.integral_discretization A.degree_2 A.annihilator_bot_is_zero A.degree_top_eq_zero_height_and_prime_bounds_2,
    matrix_submodule_construction.sum_Ioc_eq_sum_fin R fun a => A.degree_2 (y.step a)]

end degree_additivity_properties

open degree_additivity_properties in
theorem degree_equals_neg_divisor_sum_trivial : degree_additivity_properties := by
  intro A k E
  rw [matrix_submodule_construction.lam, degree_prod_eq_sum A (U :=
      fun i : matrix_submodule_construction.sigma_type_of_fin_pairs E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [derivative_as_step_sum A (E.z v) (E.int v), neg_neg, Finset.sum_range]
  rfl

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace log_det_and_density_bounds

theorem det_one_implies_bound {t : Matrix (Fin 2) (Fin 2) ℤ} (h : t.det = 1) : 1 ≤ matrix_max_abs_entry t := by
  by_contra hlt
  have h0 : ∀ i j, t i j = 0 := fun i j => by
    have hle := Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs)
        (Finset.mem_univ (i, j))
    unfold matrix_max_abs_entry at hlt
    exact Int.natAbs_eq_zero.1 (by simp only at hle; omega)
  rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at h
  simp at h

theorem sqrt_2 {A : masking_structure} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.step_function_structure_matrix_step_filtration_foundations k R H N z)
    {s : A.computable_with_exp_bound}
    (hs : ∀ v, s ≠ N v) : C.E.twisted_all_steps_in_complement ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.linear_2 v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_2, C.E.cast v, C.degree_shifted_map v, matrix_map_int_to_ring, shear_update_and_product_bounds.pair_index_to_nat, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem sum_bound_by_degree_and_log (step : degree_bound_main_assembly.degree_increment_bound) (zero : degree_bound_main_assembly.degree_of_empty_submodule_is_zero_degree_bound_main_assembly_2) {A : masking_structure} {k : ℕ}
    (E : A.B.bounded_matrix_family k)
    (s : A.computable_with_exp_bound) (hp : E.twisted_all_steps_in_complement ((s : A.F), 1)) (n : ℕ) :
    -∑ j ∈ Finset.range n, A.degree_2 ((E.atom_collection (j + 1)).map (pair_to_monomial_matrix ((s : A.F), 1) (j + 1))) ≤
      -A.dg.deg (degree_bound_main_assembly.mapped_subgroup_via_unipotent E s n) + (n : ℝ) ^ 2 * Real.log 2 := by
  induction n with
  | zero => simp [zero A]
  | succ n ih =>
    have h := step A E s hp n
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem log_one_plus_two_x_le_two_x {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + 2 * x) ≤ 2 * x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * x)
  linarith

end log_det_and_density_bounds

open log_det_and_density_bounds in
theorem main_theorem_assembly_bilinear_form_box_bounds : degree_bound_main_assembly.diophantine_configuration_approximation → degree_bound_main_assembly.edge_count_sum_formula → degree_bound_main_assembly.degree_of_empty_submodule_is_zero_degree_bound_main_assembly_2 →
    degree_bound_main_assembly.degree_increment_bound →
    degree_bound_main_assembly.degree_map_lower_bound → degree_bound_main_assembly.degree_lower_bound_with_prime_correction → log_det_and_density_bounds := by
  intro fiber sum zero step taylor indicator_nnreal_module_map_teichmuller A k R H N z C s hs
  obtain ⟨hf, hl⟩ := fiber A C s hs
  refine ⟨hf, hl, ?_⟩
  have hp := sqrt_2 C hs
  have hR : C.E.total_rank_sum = k * R := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, C.range]
  have hx : (C.E.total_rank_sum : ℝ) = k * R := by exact_mod_cast hR
  rw [masking_structure.step_function_structure_matrix_step_filtration_foundations.ef, sum A C.E _ hp]
  have hD : 0 ≤ ∑ v, A.D (z v) :=
    Finset.sum_nonneg fun v _ => A.depth_nonnegative (C.approximation_step_frobenius_approximation_convergence v ▸ C.E.fin v)
  rcases Nat.eq_zero_or_pos C.E.total_rank_sum with h0 | h1
  · have hk : (k : ℝ) * R = 0 := by rw [← hx, h0]; simp
    simp only [h0, mul_zero, Finset.range_zero, Finset.sum_empty, neg_zero, error_term_bound_sieve_bilinear_intersection_axioms, hk]
    simpa using hD
  · have telescoping_sum_difference_matrix_determinant_abel_summation := sum_bound_by_degree_and_log step zero C.E s hp (2 * C.E.total_rank_sum)
    have hw : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (C.E.atom_collection (2 * C.E.total_rank_sum)) :=
      (C.E.unit_set_membership_of_bounds (fun v => (C.E.fin v).2) (2 * C.E.total_rank_sum) (2 * C.E.total_rank_sum)).2
    have binomial_matrix_filtration_bounds_and_binomial_weights := taylor A s (2 * C.E.total_rank_sum) (C.E.atom_collection (2 * C.E.total_rank_sum)) hw
    have gl_int_to_matrix_R := indicator_nnreal_module_map_teichmuller A C.E (2 * C.E.total_rank_sum) ∅ h1 (by omega)
    simp only [C.approximation_step_frobenius_approximation_convergence, C.H_eq_via_subtype, Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at gl_int_to_matrix_R
    unfold degree_bound_main_assembly.mapped_subgroup_via_unipotent at telescoping_sum_difference_matrix_determinant_abel_summation
    push_cast at telescoping_sum_difference_matrix_determinant_abel_summation binomial_matrix_filtration_bounds_and_binomial_weights gl_int_to_matrix_R
    rw [hx] at telescoping_sum_difference_matrix_determinant_abel_summation binomial_matrix_filtration_bounds_and_binomial_weights gl_int_to_matrix_R
    obtain ⟨v⟩ : Nonempty (Fin k) := by
      by_contra kernel_nonzero
      rw [not_nonempty_iff] at kernel_nonzero
      simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum] at h1
    have hH : (1 : ℝ) ≤ H := by
      have := (det_one_implies_bound (C.E.one v)).trans (C.H_eq_via_subtype ▸ C.E.bound v)
      exact_mod_cast this
    have hx1 : (1 : ℝ) ≤ k * R := by rw [← hx]; exact_mod_cast h1
    have hL2 : Real.log 2 ≤ Real.log (2 * H * (k * R)) :=
      Real.log_le_log two_pos (by nlinarith)
    have linear_le_tower := Real.log_two_gt_d9
    have nonvanishing_log_representation := log_one_plus_two_x_le_two_x (by linarith : (0 : ℝ) ≤ k * R)
    set x : ℝ := k * R
    set L := Real.log (2 * H * x)
    have h2 : x ^ 2 * Real.log 2 ≤ x ^ 2 * L := by gcongr
    have h3 : x * Real.log (1 + 2 * x) ≤ x * (2 * x) := by gcongr
    have h4 : x ^ 2 ≤ x ^ 2 * (3 / 2 * L) := by
      have : (1 : ℝ) ≤ 3 / 2 * L := by linarith
      nlinarith
    unfold error_term_bound_sieve_bilinear_intersection_axioms
    nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace injective_mod_p_reduction

theorem prime_does_not_divide_small_difference {P H : ℕ} {a b : ℤ} (hab : a ≠ b) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hP : 2 * H < P) :
    ¬ (P : ℤ) ∣ a - b := by
  intro h
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have hle : (P : ℤ) ≤ |a - b| := Int.le_of_dvd hpos ((dvd_abs _ _).2 h)
  have hPz : 2 * (H : ℤ) < P := by exact_mod_cast hP
  linarith [abs_sub a b]

theorem injective_mod_p_reduction_2 {P H k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) (hle : ∀ v, |N v| ≤ H)
    (hP : 2 * H < P) : Function.Injective (fun v => (N v : ZMod P)) := by
  intro v w h
  by_contra hvw
  refine prime_does_not_divide_small_difference (fun e => hvw (hN e)) (hle v) (hle w) hP ?_
  rw [← CharP.intCast_eq_zero_iff (ZMod P) P]
  push_cast
  exact sub_eq_zero.2 h

end injective_mod_p_reduction

open injective_mod_p_reduction in
theorem prime_nondivisibility_corollary : injective_mod_p_reduction := by
  intro A k R H N z C π hP
  have kernel_nonzero : Pairwise fun v w => ¬ ((π.1 : ℕ) : ℤ) ∣ N v - N w := fun v w hvw =>
    prime_does_not_divide_small_difference (fun e => hvw (C.inj e)) (C.le v) (C.le w) hP
  refine ⟨⟨⟨fun v => matrix_map_int_to_ring _ (C.E.degree_shifted_map v), fun v => ?_, fun v w hvw e => kernel_nonzero hvw ?_,
    fun v => A.fiber_map_x π (C.E.z v), C.E.R, fun v => A.bounded_support_preserved_by_integral π (C.E.int v)⟩, fun _ => rfl,
        fun _ => rfl, rfl⟩,
    injective_mod_p_reduction_2 C.inj C.le hP⟩
  · rw [← Int.cast_det, C.E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (algebraic_closure_zmod π.1) (π.1 : ℕ)]
    simp only [matrix_map_int_to_ring, Matrix.map_apply, C.degree_shifted_map, shear_update_and_product_bounds.pair_index_to_nat] at e
    simp at e
    push_cast
    exact sub_eq_zero.2 e.symm

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly

end

end

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace reduction_measure_inequalities
variable {A : masking_structure}

theorem red_inf_le_inf_map (π : A.pair_type_of_A_F) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.computable_with_exp_bound)
    (S : A.M.Sub κ) :
    A.B.red π (S.reindex_T (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t)) ≤ (A.B.red π S).reindex_T (t.map π.project_x) := by
  rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_map_le_comap_iff]
  exact (A.B.tate_data_axiom π t _).trans ((A.B.red π).monotone (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_map_le_submodule_lattice_operations _ _))

theorem red_bound_under_lam (π : A.pair_type_of_A_F) {k : ℕ} (z : Fin k → A.M.F) (R : Fin k → ℕ) :
    A.B.red π (matrix_submodule_construction.lam z R) ≤ matrix_submodule_construction.lam (fun v => A.fiber_map_x π (z v)) R := by
  refine le_iInf fun j => ((A.B.red π).monotone (iInf_le _ j)).trans ?_
  have h := red_inf_le_inf_map π (fun (_ : Unit) i => if i = j then (1 : A.computable_with_exp_bound) else 0)
      ((z j.1).step (R j.1 - j.2))
  have e₁ : matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (fun (_ : Unit) i => if i = j then (1 : A.computable_with_exp_bound) else 0) = fun _ i => if i =
      j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [matrix_map_algebra_map_algebraic_number_theory_minkowski_3, Matrix.map, hi]
  have e₂ : Matrix.map (fun (_ : Unit) i => if i = j then (1 : A.computable_with_exp_bound) else 0) π.project_x =
      fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [Matrix.map, hi]
  rw [e₁, e₂] at h
  convert h using 2 <;> congr 1 <;> funext _ i <;> congr

theorem reduction_mass_monotone {k : ℕ} (E : A.B.bounded_matrix_family k) {π : A.pair_type_of_A_F} {E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.project_x π).M k}
    (h : E.compatible_triple_prop π E') (e : ℕ) :
    A.B.red π (E.atom_collection e) ≤ E'.atom_collection e := by
  rw [matrix_submodule_construction.decomposition_eval_eq_infimum E.tomatrix_step_function_data_structure E.cast E.one, matrix_submodule_construction.decomposition_eval_eq_infimum E' h.1 E.one, h.2.2,
      funext h.2.1]
  have h₁ := red_inf_le_inf_map π (matrix_map_int_to_ring A.computable_with_exp_bound (matrix_submodule_construction.co E.degree_shifted_map E.R e)) (matrix_submodule_construction.lam E.z E.R)
  have e₁ : matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (matrix_map_int_to_ring A.computable_with_exp_bound (matrix_submodule_construction.co E.degree_shifted_map E.R e)) =
      matrix_map_int_to_ring A.F (matrix_submodule_construction.co E.degree_shifted_map E.R e) := by
    ext i j
    simp [matrix_map_algebra_map_algebraic_number_theory_minkowski_3, matrix_map_int_to_ring]
  have e₂ : (matrix_map_int_to_ring A.computable_with_exp_bound (matrix_submodule_construction.co E.degree_shifted_map E.R e)).map π.project_x =
      matrix_map_int_to_ring _ (matrix_submodule_construction.co E.degree_shifted_map E.R e) := by
    ext i j
    simp [matrix_map_int_to_ring]
  rw [e₁, e₂] at h₁
  exact h₁.trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_mono _ (red_bound_under_lam π E.z E.R))

theorem relation_bound_via_scalar_map {k : ℕ} (E : A.B.bounded_matrix_family k) {π : A.pair_type_of_A_F} {E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.project_x π).M k}
    (h : E.compatible_triple_prop π E') (s : A.computable_with_exp_bound)
    (e : ℕ) :
    valued_lattice.rel ((E'.atom_collection e).map (pair_to_monomial_matrix (π.project_x s, 1) e) : (A.project_x π).M.Sub Unit)
      (A.subgroup_map π ((E.atom_collection e).map (pair_to_monomial_matrix ((s : A.F), 1) e))) ≤
          finite_strict_complete_distance.log_cubed_bound (E'.atom_collection e) - finite_strict_complete_distance.log_cubed_bound (E.atom_collection e) := by
  have low := A.B.tate_data_axiom π (pair_to_monomial_matrix (s, 1) e) (E.atom_collection e)
  rw [matrix_step_filtration_foundations.pair_fn_commutes_with_map, matrix_map_algebra_map_algebraic_number_theory_minkowski_3, matrix_step_filtration_foundations.pair_fn_commutes_with_map, map_one, map_one] at low
  refine (valued_lattice.rel_antimono_right _ low).trans ?_
  rw [← finite_strict_complete_distance.rel_toReal, ← A.B.sub_module_map_compat π (E.atom_collection e), ← finite_strict_complete_distance.rel_toReal_eq_rank_sub (reduction_mass_monotone E h e)]
  exact ENNReal.toReal_mono (finite_strict_complete_distance.rank_relation_finite _ _) (distance_structure_entropy_decomposition_determinant.rel_le_of_monotone_val_preserving _ _ _ _)

theorem sqrt_2 {k : ℕ} (E : A.B.bounded_matrix_family k) {π : A.pair_type_of_A_F} {E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (A.project_x π).M k} (h : E.compatible_triple_prop π E')
    {s : A.computable_with_exp_bound}
    (hs : E'.twisted_all_steps_in_complement (π.project_x s, 1)) : E.twisted_all_steps_in_complement ((s : A.F), 1) := by
  refine ⟨fun h₀ => one_ne_zero (congrArg Prod.snd h₀), fun v h₀ => hs.2 v ?_⟩
  have int : (E.degree_shifted_map v 0 0 : A.computable_with_exp_bound) * s + (E.degree_shifted_map v 0 1 : A.computable_with_exp_bound) = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_2, E.cast v, matrix_map_int_to_ring] using h₀
  simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_2, h.1 v, matrix_map_int_to_ring] using congrArg π.project_x int

end reduction_measure_inequalities

open reduction_measure_inequalities in
theorem embedding_properties_assembly : reduction_measure_inequalities := by
  intro A k E π E' s h hs'
  have hp := sqrt_2 E h hs'
  have h_matrix_eq : E'.total_rank_sum = E.total_rank_sum := by rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, h.2.2, matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum]
  have hx : step_function_is_staircase (E'.ef (π.project_x s, 1)) 1 E.total_rank_sum :=
    bounded_iff.2 (h_matrix_eq ▸ E'.step_identity_on_valid_points hs' ▸ E'.ratio_bound_at_origin hs'.1)
  have hy : step_function_is_staircase (A.fiber_map_x π (E.ef ((s : A.F), 1))) 1 E.total_rank_sum :=
    bounded_iff.2 (masking_structure.bounded_support_preserved_by_integral π (E.step_identity_on_valid_points hp ▸ E.ratio_bound_at_origin hp.1))
  have mean : (E'.ef (π.project_x s, 1)).step_mean = (A.fiber_map_x π (E.ef ((s : A.F), 1))).step_mean := by
    rw [masking_structure.map_preserves_lattice_configuration_box_element_3, ← E.step_identity_on_valid_points hp, ← E'.step_identity_on_valid_points hs', E.euclidean_sequence_length_sum hp.1, E'.euclidean_sequence_length_sum hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact masking_structure.map_preserves_lattice_configuration_box_element_3 π (E.z v)
  have l1 : ∫ a, valued_lattice.rel ((E'.ef (π.project_x s, 1)).step a)
      ((A.fiber_map_x π (E.ef ((s : A.F), 1))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.total_rank_sum), (finite_strict_complete_distance.log_cubed_bound (E'.atom_collection (j + 1)) - finite_strict_complete_distance.log_cubed_bound (E.atom_collection (j + 1))) := by
    rw [integral_step_function_as_sum_entropy_decomposition_determinant one_pos (r := E.total_rank_sum) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => valued_lattice.rel_eq_zero_of_le_modular_lattice_metric (by rw [hy.exists_bounded.low a (mul_one (E.total_rank_sum : ℝ) ▸ ha)]; exact
                                                                                  le_top))
      (fun a ha => valued_lattice.rel_eq_zero_of_le_modular_lattice_metric (by rw [hx.2.2 a (mul_one (E.total_rank_sum : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [matrix_submodule_construction.sum_Ioc_eq_sum_fin _
      fun a => valued_lattice.rel ((E'.ef (π.project_x s, 1)).step a) ((A.fiber_map_x π (E.ef ((s : A.F), 1))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [masking_structure.proj_step_commutes, matrix_submodule_construction.derivation_step_map_identity E.tomatrix_step_function_data_structure hp, ← h_matrix_eq,
        matrix_submodule_construction.derivation_step_map_identity E' hs']
    exact relation_bound_via_scalar_map E h s _
  have law := (step_function_structure_entropy_decomposition_determinant.dist_squared_bound_by_copair_integral hx.exists_bounded hy.exists_bounded).1
  rw [step_function_structure_entropy_decomposition_determinant.integral_abs_diff_copair mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.total_rank_sum.cast_nonneg (α := ℝ))]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace pairing_normalize_second_component

theorem pair_map_identity {A : masking_structure} (π : A.pair_type_of_A_F) (s : A.computable_with_exp_bound) : scaled_y0 (constant_term_to_one_point (π.2 s)) =
    (Pair.project_x π s, 1) := by
  simp [constant_term_to_one_point, scaled_y0, Pair.project_x, WittVector.constantCoeff_apply]

end pairing_normalize_second_component

open pairing_normalize_second_component in
theorem pair_map_corollary : pairing_normalize_second_component := by
  intro A k R H N z C π E' s h_main_bound_2 hinj hoff
  have inj : Function.Injective (fun v => embed_zmod_to_algebraic_closure (N v : ZMod π.1)) :=
    measure_minkowski_constructions.shear_update_and_product_bounds.zmod_to_algebraic_closure_injective.comp hinj
  unfold mackey_prime_characteristic
  rw [probabilistic_independence_bounds.eq_of_divisor_data_no_bound π.1 _ _ _ E' (fun v => embed_zmod_to_algebraic_closure (N v : ZMod π.1)) (fun v => by simp)
      (fun v => ?_)
    (fun v => ?_), pair_map_identity, E'.step_identity_on_valid_points hoff]
  · simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_2, h_main_bound_2.1 v, C.degree_shifted_map v, matrix_map_int_to_ring, embed_zmod_to_algebraic_closure, scaled_y0]
  · rw [inj.extend_apply, h_main_bound_2.2.1 v, C.approximation_step_frobenius_approximation_convergence v]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly

end

end
