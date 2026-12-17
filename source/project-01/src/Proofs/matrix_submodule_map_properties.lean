import Proofs.padic_valuation_height_bound

open scoped NNReal ENNReal BigOperators
open Polynomial
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace padic_valuation_bound_per_level
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub ring_like_structure_on_relation matrix_step_filtration_foundations padic_matrix_height_bounds

variable (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem op_commutes_with (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.d_minus ℓ S).map t ≤ A.B.d_minus ℓ (S.map (matrix_map_int_to_ring A.F t)) := by
  have h := A.B.tate_data ℓ (matrix_map_int_to_ring (𝓞 A.F) t) S
  rwa [A.B.op_matrix_map_eq, show quotient_alg_hom_cyclotomic_quotient_ring_construction (matrix_map_int_to_ring (𝓞 A.F) t) = matrix_map_int_to_ring A.F t by ext k i; simp [quotient_alg_hom_cyclotomic_quotient_ring_construction, matrix_map_int_to_ring]] at h

theorem colon_top_eq_top : A.B.d_minus ℓ (⊤ : A.M.Sub ι) = (A.prime_subgroup ℓ).T.o.pow ι :=
  shifted_submodule_shift.eq_of_le_same_volume (A.B.approx_dual_basis ℓ ⊤).1 shifted_submodule_shift.top_submodule_is_full_rank (A.B.approx_dual_basis ℓ ⊤).1.2.1 (by
    rw [(A.B.approx_dual_basis ℓ ⊤).2, shifted_submodule_shift.top_submodule_card_eq_fintype_card, finite_strict_complete_distance.val_top_formula, A.top_val, mul_one])

theorem lattice_map_finset_inf {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.B.d_minus ℓ (s.inf fun j => (S j).reindex_T (matrix_map_int_to_ring A.F (t j))) =
      (A.prime_subgroup ℓ).T.o.pow ι ⊓ s.inf fun j => (A.B.d_minus ℓ (S j)).reindex_T (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using colon_top_eq_top A ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.B.index_map_matrix, ih, inf_assoc, inf_comm (s.inf _)]

open Classical in
theorem lattice_map_diag (U : ι → A.M.Sub Unit) : A.B.d_minus ℓ (matrix_step_filtration_foundations.singletons_iInf U) =
    Finset.univ.inf fun j => (A.B.d_minus ℓ (U j)).reindex_T fun (_ : Unit) i => if i = j then 1 else 0 := by
  have h := lattice_map_finset_inf A ℓ Finset.univ (fun j : ι => indicator_matrix_entropy_decomposition_determinant_2 ℤ fun _ : Unit => j) U
  simp only [show ∀ j : ι, matrix_map_int_to_ring A.F (indicator_matrix_entropy_decomposition_determinant_2 ℤ fun _ : Unit => j) = indicator_matrix_entropy_decomposition_determinant_2 A.F fun _ : Unit => j from
    fun j => indicator_matrix_map (Int.castRingHom A.F) _] at h
  rw [show matrix_step_filtration_foundations.singletons_iInf U = Finset.univ.inf fun j => (U j).reindex_T (indicator_matrix_entropy_decomposition_determinant_2 A.F fun _ : Unit => j) from
    (Finset.inf_univ_eq_iInf _).symm, h]
  refine inf_eq_right.2 fun x hx => mem_sub_pow.2 fun j => ?_
  have := (A.B.approx_dual_basis ℓ (U j)).1.2.1 (sub_comap_pi_mem_iff.1 (submodule_inf_mem_iff_submodule_lattice_operations_3.1 hx j (Finset.mem_univ j)))
  rwa [sub_pow_unit_eq_id] at this

theorem bilinear_pairing_finite {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.global_relation_ennreal t S ≠ ∞) : A.B.local_relation_at_prime ℓ t S ≠ ∞ := by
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

theorem rank_drop_bound (Γ : A.M.Sub (Fin e))
    (hlg : finite_strict_complete_distance.r_log_bound (Γ.map (matrix_map_int_to_ring A.F (ev u e))) = finite_strict_complete_distance.r_log_bound (Γ.map (matrix_map_int_to_ring A.F (ev 0 e)))) (n : ℕ) :
    (A.prime_subgroup ℓ).T.rel (A.B.d_minus ℓ (Γ.map (matrix_map_int_to_ring A.F (ev u e)))) ((A.B.d_minus ℓ Γ).map (ev u e) ⊔
      (A.prime_subgroup ℓ).T.power_sum_product_bound (n * padicValInt ℓ u) (A.B.d_minus ℓ (Γ.map (matrix_map_int_to_ring A.F (ev u e))))) ≤
      n * A.B.local_relation_at_prime ℓ (ev 0 e) Γ := by
  have hΓ := (A.B.approx_dual_basis ℓ Γ).1
  refine (rel_scaled_n_le_n_times (A.B.approx_dual_basis ℓ _).1.1 ((A.prime_subgroup ℓ).T.map_preserves _ _ hΓ.1) (Nat.cast_nonneg _) n).trans
    (mul_le_mul_right ?_ _)
  rw [rel_independent_of_ambient (A.B.approx_dual_basis ℓ _).1 (A.B.approx_dual_basis ℓ (Γ.map (matrix_map_int_to_ring A.F (ev 0 e)))).1
    (by rw [(A.B.approx_dual_basis ℓ _).2, (A.B.approx_dual_basis ℓ _).2, hlg]) (op_commutes_with A ℓ _ Γ) (op_commutes_with A ℓ _ Γ)
    (Nat.cast_nonneg _)
    (le_antisymm (sup_le (sub_module_map_congruence_bound_padic_matrix_height_bounds_2 (A.B.cross_rel ℓ) hu (ev_diff_divisible_by_u u) hΓ.2.1) le_sup_right)
      (sup_le (sub_module_map_congruence_bound_padic_matrix_height_bounds_2 (A.B.cross_rel ℓ) hu (fun k i => dvd_sub_comm.1 (ev_diff_divisible_by_u u k i)) hΓ.2.1)
        le_sup_right))]
  exact (A.prime_subgroup ℓ).T.rel_antimono_right _ le_sup_left

theorem evaluation_lattice_inclusion {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)} (left_kernel_of_one_minus_eps : Γ.map (matrix_map_int_to_ring A.F (trunc ℤ n e)) ≤ H) :
    (A.B.d_minus ℓ Γ).map (ev u e) ≤ (A.B.d_minus ℓ H).map (ev u n) ⊔
      (A.prime_subgroup ℓ).T.power_sum_product_bound (n * padicValInt ℓ u) ((A.prime_subgroup ℓ).T.o.pow Unit) := by
  rw [← padic_val_of_power]
  refine (sub_module_map_congruence_bound_padic_matrix_height_bounds_2 (A.B.cross_rel ℓ) (pow_ne_zero n hu) (ev_minus_trunc_product_divisible u n)
    (A.B.approx_dual_basis ℓ Γ).1.2.1).trans (sup_le_sup_right ?_ _)
  rw [← Sub.sub_map_map]
  exact sub_map_mono _ ((op_commutes_with A ℓ _ Γ).trans ((A.B.d_minus ℓ).mono left_kernel_of_one_minus_eps))

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.prime_subgroup ℓ).T.Sub Unit}
  (eval_le : ∀ i : ℕ, (A.prime_subgroup ℓ).T.power_sum_product_bound (i * padicValInt ℓ u) (A.B.d_minus ℓ (U i)) ≤ 𝔫)
include mono top eval_le

theorem valuation_shift_inequality {H : A.M.Sub (Fin n)} (hN : H.map (matrix_map_int_to_ring A.F (shift n)) ≤ H) :
    (A.prime_subgroup ℓ).T.rel ((A.B.d_minus ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * finite_strict_complete_distance.r_log_bound (M := A.M) (H ⊓ singletons_iInf fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * finite_strict_complete_distance.r_log_bound H) := by
  set F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ singletons_iInf fun j : Fin n => U (j + i) with hF
  have last : F n = H := by
    have : (fun j : Fin n => U (j + n)) = fun _ => ⊤ :=
      funext fun j => top_unique (top ▸ mono (Nat.le_add_left n j))
    simp only [hF, this, pi_submodule_top_eq_top, inf_top_eq]
  have low : (A.prime_subgroup ℓ).T.power_sum_product_bound (padicValInt ℓ (u ^ n)) ((A.prime_subgroup ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [padic_val_of_power, ← colon_top_eq_top A ℓ, ← top]
    exact eval_le n
  have h := rel_chain_telescoping_bound (H := fun i => A.B.d_minus ℓ (F i)) (Z := 𝔫.reindex_T (ev u n)) (q := padicValInt ℓ u)
    (fun i => (A.B.approx_dual_basis ℓ _).1)
    (fun i => (A.B.d_minus ℓ).mono (inf_le_inf_left H (pi_submodule_mono fun j => mono (by omega)))) ?_ (Nat.cast_nonneg _)
    (fun i => ?_) n
  · rwa [(A.B.approx_dual_basis ℓ _).2, (A.B.approx_dual_basis ℓ _).2, last, ← distance_structure_entropy_decomposition_determinant.rel_map_adjunction] at h
  · refine ((A.B.d_minus ℓ).mono inf_le_right).trans (sub_map_le_iff_le_comap.1 ?_)
    rw [lattice_map_diag]
    refine submodule_inf_map_le _ _ fun j => ?_
    rw [ev_proj_commutes, A.B.cross_rel ℓ _ (A.B.approx_dual_basis ℓ _).1.1 _ (pow_ne_zero _ hu), padic_val_of_power]
    exact eval_le j
  · have pure := (A.B.approx_dual_basis ℓ (F (i + 1))).1
    rw [← A.B.cross_rel ℓ _ pure.1 u hu, ← add_sub_cancel (shift n) (u • 1)]
    refine (submodule_map_add_subadditive _ _ _).trans (sup_le_sup ((op_commutes_with A ℓ _ _).trans ((A.B.d_minus ℓ).mono ?_)) (sub_map_le_iff_le_comap.1 ?_))
    · refine (sub_map_inf_le _ _ _).trans (inf_le_inf hN ?_)
      rw [shift_map_to_rat]
      exact shift_submodule_shift_inequality U n i
    · rw [Sub.sub_map_map]
      refine (sub_module_map_congruence_bound_padic_matrix_height_bounds_2 (A.B.cross_rel ℓ) (pow_ne_zero n hu) (shift_identity_divisibility u) pure.2.1).trans ?_
      rwa [sub_map_zero, bot_sup_eq]

theorem combined_relation_bound {Γ : A.M.Sub (Fin e)}
    (hlg : finite_strict_complete_distance.r_log_bound (Γ.map (matrix_map_int_to_ring A.F (ev u e))) = finite_strict_complete_distance.r_log_bound (Γ.map (matrix_map_int_to_ring A.F (ev 0 e))))
    {H : A.M.Sub (Fin n)} (left_kernel_of_one_minus_eps : Γ.map (matrix_map_int_to_ring A.F (trunc ℤ n e)) ≤ H) (hN : H.map (matrix_map_int_to_ring A.F (shift n)) ≤ H) :
    (A.prime_subgroup ℓ).T.rel (A.B.d_minus ℓ (Γ.map (matrix_map_int_to_ring A.F (ev u e)))) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * finite_strict_complete_distance.r_log_bound (M := A.M) (H ⊓ singletons_iInf fun j : Fin n => U j)) ≤
      n * A.B.local_relation_at_prime ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * finite_strict_complete_distance.r_log_bound H) := by
  have low : (A.prime_subgroup ℓ).T.power_sum_product_bound (n * padicValInt ℓ u) ((A.prime_subgroup ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [← colon_top_eq_top A ℓ, ← top]
    exact eval_le n
  have pure := (A.B.approx_dual_basis ℓ (Γ.map (matrix_map_int_to_ring A.F (ev u e)))).1
  have mid : (A.B.d_minus ℓ Γ).map (ev u e) ⊔
      (A.prime_subgroup ℓ).T.power_sum_product_bound (n * padicValInt ℓ u) (A.B.d_minus ℓ (Γ.map (matrix_map_int_to_ring A.F (ev u e)))) ≤
      (A.prime_subgroup ℓ).T.power_sum_product_bound (n * padicValInt ℓ u) ((A.prime_subgroup ℓ).T.o.pow Unit) ⊔ (A.B.d_minus ℓ H).map (ev u n) :=
    sup_le ((evaluation_lattice_inclusion hu left_kernel_of_one_minus_eps).trans_eq (sup_comm _ _))
      (((shift_le_iff _ pure.1 pow_in_class).2 pure.2.1).trans le_sup_left)
  have h₂ := (A.prime_subgroup ℓ).T.rel_mono_left_modular_lattice_metric_2 mid 𝔫
  rw [distance_structure_entropy_decomposition_determinant.rel_sup_left_simplify _ low] at h₂
  refine (add_le_add (((A.prime_subgroup ℓ).T.rel_triangle_inequality_modular_lattice_metric_3 _ _ 𝔫).trans
    (add_le_add (rank_drop_bound hu Γ hlg n) h₂)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (valuation_shift_inequality hu mono top eval_le hN)

omit hu mono top eval_le

variable {k : ℕ} (E : A.B.bounded_matrix_family k)

theorem to_property_of_E (e : ℕ) : A.B.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (E.atom_collection e) :=
  (E.unit_set_membership_of_bounds (fun v => (E.fin v).2) e e).2

theorem E_map_trunc_le (e n : ℕ) : (E.atom_collection e).map (matrix_map_int_to_ring A.F (trunc ℤ n e)) ≤ (E.make_bound_element e).cons_derivations 1 n := by
  refine le_iSup_of_le e ?_
  rw [charpoly_one_x, sub_comap_one, trunc_map_to_rat]
  exact sub_map_mono _ (E.single_lower_le_upper_bound le_rfl)

theorem norm_map_divisor_eq {u : ℤ} (h : E.exists_nonvanishing_homogeneous ((u : A.F), 1)) (e : ℕ) :
    finite_strict_complete_distance.r_log_bound ((E.atom_collection e).map (matrix_map_int_to_ring A.F (ev u e))) = E.sq_2 e := by
  rw [ev_map_to_rat]
  exact E.norm_map_divisor_eq h e

end padic_valuation_bound_per_level

open padic_valuation_bound_per_level padic_matrix_height_bounds matrix_step_filtration_foundations in
theorem main_theorem_degree_bound_main_theorems : padic_valuation_bound_per_level := by
  intro A k E ℓ u z R h₀ hu hoff fin hz e
  have det : (1 : Matrix (Fin 2) (Fin 2) A.F).det ≠ 0 := by simp
  have key := padic_valuation_bound_per_level.combined_relation_bound (ℓ := ℓ) hu (n := 2 * R) (U := fun i => z.step (R - i))
    (fun i j h => z.anti (sub_le_sub_left (Nat.cast_le.2 h) _))
    (by rw [← hz.2.1]; congr 1; push_cast; ring)
    (𝔫 := (A.prime_subgroup ℓ).T.power_sum_product_bound (R * (padicValInt ℓ u : ℝ≥0)) ((A.prime_subgroup ℓ).step_function_map ((padicValInt ℓ u : ℝ≥0) • z)).pt.1)
    (fun i => by rw [A.B.uniform_avg_eq_2]; exact finite_range_step_bound_padic_matrix_height_bounds (A.prime_subgroup ℓ) fin.1 (padicValInt ℓ u) R i)
    (Γ := E.atom_collection e) (by rw [padic_valuation_bound_per_level.norm_map_divisor_eq E hoff, padic_valuation_bound_per_level.norm_map_divisor_eq E (by exact_mod_cast h₀)])
    (padic_valuation_bound_per_level.E_map_trunc_le E e _)
    (by rw [padic_valuation_bound_per_level.shift_map_to_rat]; exact (E.make_bound_element e).map_le_self_filtration_winding_number_lattice_2 det _ _)
  have h_smith_invariant_finite := padic_valuation_bound_per_level.bilinear_pairing_finite A ℓ (A.dg.summable (ev 0 e) _ (padic_valuation_bound_per_level.to_property_of_E E e))
  have pos : ∀ {n : ℕ} (S : A.M.Sub (Fin n)), 0 ≤ padicValInt ℓ u * finite_strict_complete_distance.r_log_bound S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule S)
  have fintype_ring := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) h_smith_invariant_finite,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * finite_strict_complete_distance.r_log_bound ((E.make_bound_element e).cons_derivations 1 (2 * R)))⟩
  have F_a_relation := ENNReal.toReal_mono fintype_ring key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top fintype_ring (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 fintype_ring).1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (pos _),
    ENNReal.toReal_ofReal (pos _), ENNReal.toReal_mul, ENNReal.toReal_natCast, integral_element_structure.basis_map_formula _ det,
    E.bound_element_second_component] at F_a_relation
  have low := sub_step_difference_bound (A.prime_subgroup ℓ) (A.B.approx_dual_basis ℓ ((E.atom_collection e).map (matrix_map_int_to_ring A.F (ev u e)))).1 z (padicValInt ℓ u) R
  rw [(A.B.approx_dual_basis ℓ _).2, padic_valuation_bound_per_level.norm_map_divisor_eq E hoff] at low
  rw [integral_element_structure.local_energy_density, reverse_window_sequence, E.bound_element_second_component, structure_tate_data.prime_eval_at_point]
  push_cast at F_a_relation low
  linarith

end bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
