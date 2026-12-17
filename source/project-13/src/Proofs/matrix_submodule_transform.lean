import Proofs.degree_bound_filtration
import Proofs.degree_defect_height_bound

section

open scoped NNReal ENNReal BigOperators
open Polynomial
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace matrix_submodule_truncation_bounds
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub ring_like_structure_on_relation matrix_step_filtration_foundations padic_matrix_height_bounds

variable (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem op_commutes_with_map (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.map_stab ℓ S).map t ≤ A.B.map_stab ℓ (S.map (matrix_map_int_to_ring A.F t)) := by
  have h := A.B.tate_data ℓ (matrix_map_int_to_ring (𝓞 A.F) t) S
  rwa [A.B.op_matrix_map_eq, show matrix_map_algebra_map_algebraic_number_theory_minkowski_3 (matrix_map_int_to_ring (𝓞 A.F) t) =
      matrix_map_int_to_ring A.F t by ext k i; simp [matrix_map_algebra_map_algebraic_number_theory_minkowski_3, matrix_map_int_to_ring]] at h

theorem matrix_sub_top_eq_pow : A.B.map_stab ℓ (⊤ : A.M.Sub ι) = (A.prime_subgroup ℓ).T.o.pow ι :=
  shifted_submodule_shift.eq_of_le_same_volume (A.B.approx_dual_basis ℓ ⊤).1 shifted_submodule_shift.top_submodule_is_full_rank (A.B.approx_dual_basis ℓ ⊤).1.2.1 (by
    rw [(A.B.approx_dual_basis ℓ ⊤).2, shifted_submodule_shift.top_submodule_card_eq_fintype_card, finite_strict_complete_distance.val_top_formula, A.top_val, mul_one])

theorem lattice_map_finset_inf {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.B.map_stab ℓ (s.inf fun j => (S j).reindex_T (matrix_map_int_to_ring A.F (t j))) =
      (A.prime_subgroup ℓ).T.o.pow ι ⊓ s.inf fun j => (A.B.map_stab ℓ (S j)).reindex_T (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using matrix_sub_top_eq_pow A ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.B.index_map_matrix, ih, inf_assoc,
        inf_comm (s.inf _)]

open Classical in
theorem lattice_map_diag (U : ι → A.M.Sub Unit) : A.B.map_stab ℓ (matrix_step_filtration_foundations.singletons_iInf U) =
    Finset.univ.inf fun j => (A.B.map_stab ℓ (U j)).reindex_T fun (_ : Unit) i => if i =
        j then 1 else 0 := by
  have h := lattice_map_finset_inf A ℓ Finset.univ (fun j : ι => indicator_matrix_entropy_decomposition_determinant_2 ℤ fun _ : Unit => j) U
  simp only [show ∀ j : ι, matrix_map_int_to_ring A.F (indicator_matrix_entropy_decomposition_determinant_2 ℤ fun _ : Unit => j) = indicator_matrix_entropy_decomposition_determinant_2 A.F fun _ : Unit => j from
    fun j => indicator_matrix_map (Int.castRingHom A.F) _] at h
  rw [show matrix_step_filtration_foundations.singletons_iInf U = Finset.univ.inf fun j => (U j).reindex_T (indicator_matrix_entropy_decomposition_determinant_2 A.F fun _ : Unit => j) from
    (Finset.inf_univ_eq_iInf _).symm, h]
  refine inf_eq_right.2 fun x hx => mem_sub_pow.2 fun j => ?_
  have := (A.B.approx_dual_basis ℓ (U j)).1.2.1 (sub_comap_pi_mem_iff.1
      (submodule_inf_mem_iff_submodule_lattice_operations_3.1 hx j (Finset.mem_univ j)))
  rwa [sub_pow_unit_eq_id] at this

theorem bilinear_pairing_finite {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.log_weighted_sum_ennreal t S ≠ ∞) :
    A.B.local_relation_at_prime ℓ t S ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem ev_map_to_rat (u : ℤ) (e : ℕ) : matrix_map_int_to_ring A.F (ev u e) = pair_to_monomial_matrix ((u : A.F), 1) e := by
  ext k i
  simp [pair_to_monomial_matrix]

theorem shift_map_to_rat (n : ℕ) : matrix_map_int_to_ring A.F (shift n) = poly_shift_matrix X n n := by
  ext r i
  simp [shift_matrix_entry_padic_matrix_height_bounds]

theorem trunc_map_to_rat (n e : ℕ) : matrix_map_int_to_ring A.F (trunc ℤ n e) = trunc A.F n e := by
  ext r i
  simp [trunc]

variable {A ℓ} {u : ℤ} (hu : u ≠ 0) {e n : ℕ}
include hu

theorem relation_bound_via_scalar_map (Γ : A.M.Sub (Fin e))
    (hlg : finite_strict_complete_distance.log_cubed_bound (Γ.map (matrix_map_int_to_ring A.F (ev u e))) = finite_strict_complete_distance.log_cubed_bound (Γ.map (matrix_map_int_to_ring A.F (ev 0 e)))) (n : ℕ) :
    (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ (Γ.map (matrix_map_int_to_ring A.F (ev u e)))) ((A.B.map_stab ℓ Γ).map (ev u e) ⊔
      (A.prime_subgroup ℓ).T.power_2 (n * padicValInt ℓ u) (A.B.map_stab ℓ (Γ.map (matrix_map_int_to_ring A.F (ev u e))))) ≤
      n * A.B.local_relation_at_prime ℓ (ev 0 e) Γ := by
  have hΓ := (A.B.approx_dual_basis ℓ Γ).1
  refine (rel_scaled_n_le_n_times (A.B.approx_dual_basis ℓ _).1.1 ((A.prime_subgroup ℓ).T.map_preserves _ _ hΓ.1)
      (Nat.cast_nonneg _) n).trans
    (mul_le_mul_right ?_ _)
  rw [rel_independent_of_ambient (A.B.approx_dual_basis ℓ _).1 (A.B.approx_dual_basis ℓ (Γ.map (matrix_map_int_to_ring A.F (ev 0 e)))).1
    (by rw [(A.B.approx_dual_basis ℓ _).2, (A.B.approx_dual_basis ℓ _).2, hlg]) (op_commutes_with_map A ℓ _ Γ) (op_commutes_with_map A ℓ _ Γ)
    (Nat.cast_nonneg _)
    (le_antisymm (sup_le (sub_module_map_congruence_bound_padic_matrix_height_bounds_2 (A.B.cross_rel ℓ) hu (ev_diff_divisible_by_u u) hΓ.2.1) le_sup_right)
      (sup_le (sub_module_map_congruence_bound_padic_matrix_height_bounds_2 (A.B.cross_rel ℓ) hu
          (fun k i => dvd_sub_comm.1 (ev_diff_divisible_by_u u k i)) hΓ.2.1)
        le_sup_right))]
  exact (A.prime_subgroup ℓ).T.rel_antimono_right _ le_sup_left

theorem evaluation_lattice_inclusion {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)}
    (left_kernel_of_one_minus_eps : Γ.map (matrix_map_int_to_ring A.F (trunc ℤ n e)) ≤ H) :
    (A.B.map_stab ℓ Γ).map (ev u e) ≤ (A.B.map_stab ℓ H).map (ev u n) ⊔
      (A.prime_subgroup ℓ).T.power_2 (n * padicValInt ℓ u) ((A.prime_subgroup ℓ).T.o.pow Unit) := by
  rw [← padic_val_of_power]
  refine (sub_module_map_congruence_bound_padic_matrix_height_bounds_2 (A.B.cross_rel ℓ) (pow_ne_zero n hu) (ev_minus_trunc_product_divisible u n)
    (A.B.approx_dual_basis ℓ Γ).1.2.1).trans (sup_le_sup_right ?_ _)
  rw [← Sub.sub_map_map]
  exact sub_map_mono _ ((op_commutes_with_map A ℓ _ Γ).trans ((A.B.map_stab ℓ).mono left_kernel_of_one_minus_eps))

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.prime_subgroup ℓ).T.Sub Unit}
  (eval_le : ∀ i : ℕ, (A.prime_subgroup ℓ).T.power_2 (i * padicValInt ℓ u) (A.B.map_stab ℓ (U i)) ≤ 𝔫)
include mono top eval_le

theorem valuation_shift_inequality {H : A.M.Sub (Fin n)} (hN : H.map (matrix_map_int_to_ring A.F (shift n)) ≤ H) :
    (A.prime_subgroup ℓ).T.rel ((A.B.map_stab ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * finite_strict_complete_distance.log_cubed_bound (M := A.M) (H ⊓ singletons_iInf fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * finite_strict_complete_distance.log_cubed_bound H) := by
  set F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ singletons_iInf fun j : Fin n => U (j + i) with hF
  have last : F n = H := by
    have : (fun j : Fin n => U (j + n)) = fun _ => ⊤ :=
      funext fun j => top_unique (top ▸ mono (Nat.le_add_left n j))
    simp only [hF, this, pi_submodule_top_eq_top, inf_top_eq]
  have low : (A.prime_subgroup ℓ).T.power_2 (padicValInt ℓ (u ^ n)) ((A.prime_subgroup ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [padic_val_of_power, ← matrix_sub_top_eq_pow A ℓ, ← top]
    exact eval_le n
  have h := rel_chain_telescoping_bound (H := fun i => A.B.map_stab ℓ (F i)) (Z := 𝔫.reindex_T (ev u n))
      (q := padicValInt ℓ u)
    (fun i => (A.B.approx_dual_basis ℓ _).1)
    (fun i => (A.B.map_stab ℓ).mono (inf_le_inf_left H (pi_submodule_mono fun j => mono (by omega)))) ?_
        (Nat.cast_nonneg _)
    (fun i => ?_) n
  · rwa [(A.B.approx_dual_basis ℓ _).2, (A.B.approx_dual_basis ℓ _).2, last, ← distance_structure_entropy_decomposition_determinant.rel_map_adjunction] at h
  · refine ((A.B.map_stab ℓ).mono inf_le_right).trans (sub_map_le_iff_le_comap.1 ?_)
    rw [lattice_map_diag]
    refine submodule_inf_map_le _ _ fun j => ?_
    rw [ev_entry_is_power, A.B.cross_rel ℓ _ (A.B.approx_dual_basis ℓ _).1.1 _ (pow_ne_zero _ hu), padic_val_of_power]
    exact eval_le j
  · have pure := (A.B.approx_dual_basis ℓ (F (i + 1))).1
    rw [← A.B.cross_rel ℓ _ pure.1 u hu, ← add_sub_cancel (shift n) (u • 1)]
    refine (submodule_map_add_subadditive _ _ _).trans (sup_le_sup ((op_commutes_with_map A ℓ _ _).trans ((A.B.map_stab ℓ).mono ?_))
        (sub_map_le_iff_le_comap.1 ?_))
    · refine (sub_map_inf_le _ _ _).trans (inf_le_inf hN ?_)
      rw [shift_map_to_rat]
      exact shift_submodule_shift_inequality U n i
    · rw [Sub.sub_map_map]
      refine (sub_module_map_congruence_bound_padic_matrix_height_bounds_2 (A.B.cross_rel ℓ) (pow_ne_zero n hu) (shift_identity_divisibility u) pure.2.1).trans ?_
      rwa [sub_map_zero, bot_sup_eq]

theorem combined_inequality_truncation_shift {Γ : A.M.Sub (Fin e)}
    (hlg : finite_strict_complete_distance.log_cubed_bound (Γ.map (matrix_map_int_to_ring A.F (ev u e))) = finite_strict_complete_distance.log_cubed_bound (Γ.map (matrix_map_int_to_ring A.F (ev 0 e))))
    {H : A.M.Sub (Fin n)} (left_kernel_of_one_minus_eps : Γ.map (matrix_map_int_to_ring A.F (trunc ℤ n e)) ≤ H)
    (hN : H.map (matrix_map_int_to_ring A.F (shift n)) ≤ H) :
    (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ (Γ.map (matrix_map_int_to_ring A.F (ev u e)))) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * finite_strict_complete_distance.log_cubed_bound (M := A.M) (H ⊓ singletons_iInf fun j : Fin n => U j)) ≤
      n * A.B.local_relation_at_prime ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * finite_strict_complete_distance.log_cubed_bound H) := by
  have low : (A.prime_subgroup ℓ).T.power_2 (n * padicValInt ℓ u) ((A.prime_subgroup ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [← matrix_sub_top_eq_pow A ℓ, ← top]
    exact eval_le n
  have pure := (A.B.approx_dual_basis ℓ (Γ.map (matrix_map_int_to_ring A.F (ev u e)))).1
  have mid : (A.B.map_stab ℓ Γ).map (ev u e) ⊔
      (A.prime_subgroup ℓ).T.power_2 (n * padicValInt ℓ u) (A.B.map_stab ℓ (Γ.map (matrix_map_int_to_ring A.F (ev u e)))) ≤
      (A.prime_subgroup ℓ).T.power_2 (n * padicValInt ℓ u) ((A.prime_subgroup ℓ).T.o.pow Unit) ⊔ (A.B.map_stab ℓ H).map (ev u n) :=
    sup_le ((evaluation_lattice_inclusion hu left_kernel_of_one_minus_eps).trans_eq (sup_comm _ _))
      (((shift_le_iff _ pure.1 pow_in_class).2 pure.2.1).trans le_sup_left)
  have h₂ := (A.prime_subgroup ℓ).T.rel_mono_left_modular_lattice_metric_2 mid 𝔫
  rw [distance_structure_entropy_decomposition_determinant.rel_sup_left_simplify _ low] at h₂
  refine (add_le_add (((A.prime_subgroup ℓ).T.rel_triangle_inequality_modular_lattice_metric_3 _ _ 𝔫).trans
    (add_le_add (relation_bound_via_scalar_map hu Γ hlg n) h₂)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (valuation_shift_inequality hu mono top eval_le hN)

omit hu mono top eval_le

variable {k : ℕ} (E : A.B.bounded_matrix_family k)

theorem to_property_of_E (e : ℕ) : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (E.atom_collection e) :=
  (E.unit_set_membership_of_bounds (fun v => (E.fin v).2) e e).2

theorem E_map_trunc_le (e n : ℕ) : (E.atom_collection e).map (matrix_map_int_to_ring A.F (trunc ℤ n e)) ≤ (E.make_bound_element e).truncation_submodule 1 n := by
  refine le_iSup_of_le e ?_
  rw [charpoly_one_x, sub_comap_one, trunc_map_to_rat]
  exact sub_map_mono _ (E.single_lower_le_upper_bound le_rfl)

theorem norm_map_divisor_eq {u : ℤ} (h : E.twisted_all_steps_in_complement ((u : A.F), 1)) (e : ℕ) :
    finite_strict_complete_distance.log_cubed_bound ((E.atom_collection e).map (matrix_map_int_to_ring A.F (ev u e))) = E.density_x e := by
  rw [ev_map_to_rat]
  exact E.norm_map_divisor_eq h e

end matrix_submodule_truncation_bounds

open matrix_submodule_truncation_bounds padic_matrix_height_bounds matrix_step_filtration_foundations in
theorem padic_val_inequality_statement_degree_bound_main_theorems_2 : matrix_submodule_truncation_bounds := by
  intro A k E ℓ u z R h₀ hu hoff fin hz e
  have det : (1 : Matrix (Fin 2) (Fin 2) A.F).det ≠ 0 := by simp
  have key := matrix_submodule_truncation_bounds.combined_inequality_truncation_shift (ℓ := ℓ) hu (n := 2 * R) (U := fun i => z.step (R - i))
    (fun i j h => z.anti (sub_le_sub_left (Nat.cast_le.2 h) _))
    (by rw [← hz.2.1]; congr 1; push_cast; ring)
    (𝔫 := (A.prime_subgroup ℓ).T.power_2 (R * (padicValInt ℓ u : ℝ≥0))
        ((A.prime_subgroup ℓ).step_function_map ((padicValInt ℓ u : ℝ≥0) • z)).pt.1)
    (fun i => by rw [A.B.uniform_avg_eq]; exact finite_range_step_bound_padic_matrix_height_bounds (A.prime_subgroup ℓ) fin.1 (padicValInt ℓ u) R i)
    (Γ := E.atom_collection e) (by rw [matrix_submodule_truncation_bounds.norm_map_divisor_eq E hoff,
                                     matrix_submodule_truncation_bounds.norm_map_divisor_eq E (by exact_mod_cast h₀)])
    (matrix_submodule_truncation_bounds.E_map_trunc_le E e _)
    (by rw [matrix_submodule_truncation_bounds.shift_map_to_rat]; exact (E.make_bound_element e).map_le_self_filtration_winding_number_lattice_2 det _ _)
  have h_smith_invariant_finite := matrix_submodule_truncation_bounds.bilinear_pairing_finite A ℓ (A.dg.summable (ev 0 e) _ (matrix_submodule_truncation_bounds.to_property_of_E E e))
  have pos : ∀ {n : ℕ} (S : A.M.Sub (Fin n)), 0 ≤ padicValInt ℓ u * finite_strict_complete_distance.log_cubed_bound S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule S)
  have fintype_ring := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) h_smith_invariant_finite,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * finite_strict_complete_distance.log_cubed_bound ((E.make_bound_element e).truncation_submodule 1 (2 * R)))⟩
  have F_a_relation := ENNReal.toReal_mono fintype_ring key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top fintype_ring (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 fintype_ring).1 ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (pos _),
    ENNReal.toReal_ofReal (pos _), ENNReal.toReal_mul, ENNReal.toReal_natCast, integral_element_structure.basis_map_formula _ det,
    E.bound_element_second_component] at F_a_relation
  have low := sub_step_difference_bound (A.prime_subgroup ℓ) (A.B.approx_dual_basis ℓ ((E.atom_collection e).map (matrix_map_int_to_ring A.F (ev u e)))).1 z
      (padicValInt ℓ u) R
  rw [(A.B.approx_dual_basis ℓ _).2, matrix_submodule_truncation_bounds.norm_map_divisor_eq E hoff] at low
  rw [integral_element_structure.local_energy_density, reverse_window_sequence, E.bound_element_second_component, witt_vector_structure_algebraic_number_theory_minkowski.prime_eval_at_point]
  push_cast at F_a_relation low
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace telescoping_defect_inequality

theorem tower_step_preserves_membership (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) (e : ℕ) : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (E.atom_collection e) :=
  (E.unit_set_membership_of_bounds (fun v => (E.fin v).2) e e).2

theorem scalar_map_pair_commutes (F : Type) [Field F] (p : ℤ × ℤ) (e : ℕ) :
    matrix_map_int_to_ring F (pair_to_monomial_matrix p e) = pair_to_monomial_matrix ((p.1 : F), (p.2 : F)) e := by
  ext k i
  simp [pair_to_monomial_matrix, matrix_map_int_to_ring]

theorem scalar_map_linear_combination_commutes (F : Type) [Field F] (α β : ℤ) (e : ℕ) :
    matrix_map_int_to_ring F (bidiagonal_matrix α β e) = bidiagonal_matrix (α : F) (β : F) e := by
  ext i j
  simp [bidiagonal_matrix, matrix_map_int_to_ring]

theorem filtration_step_meets_translation (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) {p : ℤ × ℤ}
    (hp : E.twisted_all_steps_in_complement ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    E.atom_collection (j + 1) ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring A.F (pair_to_monomial_matrix p (j + 1))) (⊥ : A.M.Sub Unit) =
      (E.atom_collection j).map (matrix_map_int_to_ring A.F (bidiagonal_matrix p.2 (-p.1) j)) := by
  have off : E.twisted_all_steps_in_complement (-(p.1 : A.F), -(p.2 : A.F)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => ?_⟩
    · simpa [Prod.ext_iff] using h
    · have boolean_component_weight := hp.2 v
      simp only [matrix_step_function_data_structure.linear_2] at h boolean_component_weight
      exact boolean_component_weight (by linear_combination -h)
  rw [scalar_map_pair_commutes, pair_kernel_is_line hp.1, scalar_map_linear_combination_commutes, Int.cast_neg, ← E.succ_valuation_identity off j,
    matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_comap, inf_comm]

theorem step_evaluation_identity (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k) {p : ℤ × ℤ}
    (hp : E.twisted_all_steps_in_complement ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    (E.atom_collection (j + 1)).map (matrix_map_int_to_ring A.F (pair_to_monomial_matrix p (j + 1))) =
      (E.ef ((p.1 : A.F), (p.2 : A.F))).step ((E.total_rank_sum : ℝ) - j) := by
  have hidx : E.top_index ((E.total_rank_sum : ℝ) - j) = j + 1 := by
    show ((E.total_rank_sum : ℤ) - ⌈(E.total_rank_sum : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.total_rank_sum : ℝ) - j⌉ = (E.total_rank_sum : ℤ) - j := by
      rw [show (E.total_rank_sum : ℝ) - j = (((E.total_rank_sum : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.step_map_divisor_eval hp, hidx, scalar_map_pair_commutes]

theorem log_prime_sum_bounded_by_height (A : masking_structure) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    {S : A.M.Sub ι}
    (hS : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive S) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * (A.B.local_relation_at_prime ℓ t S).toReal ≤ A.B.galois_action_hom t S := by
  have sum := ENNReal.summable_toReal (A.dg.summable t _ hS)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
  exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

end telescoping_defect_inequality

open telescoping_defect_inequality in
theorem main_result_degree_bound_main_theorems : ∀ (_ : degree_drop_under_map_degree_bound_main_theorems_3) (_ : step_map_height_bounds), telescoping_defect_inequality := by
  intro hDiv h_second_component_9 A k E p 𝔓 j hc hp hd
  classical
  have div := hDiv A p (E.atom_collection j) hc (tower_step_preserves_membership A E j)
  have tau := log_prime_sum_bounded_by_height A (pair_to_monomial_matrix p (j + 1)) (tower_step_preserves_membership A E (j + 1)) (Finset.univ.biUnion 𝔓)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h] at tau
  have tor := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (h_second_component_9 A E ℓ p v (j + 1) hp) (Real.log_natCast_nonneg (ℓ : ℕ))
  simp only [step_evaluation_identity A E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tor
  have main : (∑ v, (E.R v - (E.z v).step_mean) * ∑ ℓ ∈ 𝔓 v,
      padicValInt ℓ (linear_form_eval_degree_bound_main_theorems E v p) * Real.log ℓ) *
      finite_strict_complete_distance.log_cubed_bound ((E.ef ((p.1 : A.F), (p.2 : A.F))).step ((E.total_rank_sum : ℝ) - j)) =
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * ((E.R v - (E.z v).step_mean) * padicValInt ℓ (linear_form_eval_degree_bound_main_theorems E v p) *
        finite_strict_complete_distance.log_cubed_bound ((E.ef ((p.1 : A.F), (p.2 : A.F))).step ((E.total_rank_sum : ℝ) - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  unfold defect_of_submodule masking_structure.degree_2
  rw [filtration_step_meets_translation A E hp, step_evaluation_identity A E hp]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems

end

end
