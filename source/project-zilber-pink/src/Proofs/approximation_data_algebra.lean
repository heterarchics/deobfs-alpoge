import Proofs.approximation_data_main
import Proofs.ackermann_iterate_monotone
import Proofs.transcendence_degree_bound_3

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.approximation_data_main
open Matrix MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic analytic_diophantine_approximation
section
variable {s a b : ℕ} {ζ : V s} {σ τ : Type} {P Q : MvPolynomial σ ℂ}
theorem approx_le_mono_zeta (h : is_algebraic_relation ζ a P) (l : a ≤ b) : is_algebraic_relation ζ b P :=
  let ⟨p, u, e⟩ := h; ⟨p, ⟨u.1.trans l, fun m => (u.2 m).trans (Nat.cast_le.2 l)⟩, e⟩
theorem pow_eq_one_implies_eq_one : is_algebraic_relation ζ 1 (1 : MvPolynomial σ ℂ) := ⟨1, ⟨totalDegree_one.le.trans zero_le_one, fun m => by
  classical
  rw [coeff_one]; split_ifs <;> simp⟩, (map_one _).symm⟩
theorem approx_add_approximation_data_main (h : is_algebraic_relation ζ a P) (k : is_algebraic_relation ζ b Q) : is_algebraic_relation ζ (a + b) (P - Q) :=
  let ⟨p, u, e⟩ := h; let ⟨q, v, f⟩ := k
  ⟨p - q, ⟨(totalDegree_sub _ _).trans (max_le (u.1.trans le_self_add) (v.1.trans le_add_self)), fun m => by
    rw [coeff_sub, Nat.cast_add]; exact (abs_sub _ _).trans (add_le_add (u.2 m) (v.2 m))⟩, by rw [map_sub, e, f]⟩
theorem approx_mul_X (i : σ) (h : is_algebraic_relation ζ a P) : is_algebraic_relation ζ (a + 1) (X i * P) := by
  classical
  obtain ⟨p, u, rfl⟩ := h
  refine ⟨X (.inr i) * p, ⟨(totalDegree_mul _ _).trans ?_, fun m => ?_⟩, by rw [map_mul, aeval_X]; rfl⟩
  · rw [totalDegree_X, add_comm]; exact Nat.succ_le_succ u.1
  · rw [coeff_X_mul']
    split_ifs
    exacts [(u.2 _).trans (Nat.cast_le.2 a.le_succ), Nat.cast_nonneg _]
theorem approx_rename {f : σ → τ} (i : Function.Injective f) (h : is_algebraic_relation ζ a P) : is_algebraic_relation ζ a (rename f P) := by
  obtain ⟨p, u, rfl⟩ := h
  refine ⟨rename (Sum.map id f) p, ⟨(totalDegree_rename_le _ _).trans u.1, fun m => ?_⟩, ?_⟩
  · by_cases k : ∃ d, Finsupp.mapDomain (Sum.map id f) d = m
    · obtain ⟨d, rfl⟩ := k
      rw [coeff_rename_mapDomain _ (Function.injective_id.sumMap i)]; exact u.2 d
    · rw [coeff_rename_eq_zero _ _ _ fun d e => absurd ⟨d, e⟩ k]; exact Nat.cast_nonneg _
  · clear u
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q x y => simp only [map_add, x, y]
    | mul_X p j x => simp only [map_mul, x]; rcases j with j | j <;> simp
theorem approx_product_X (T : Finset σ) : is_algebraic_relation ζ (T.card + 1) (∏ i ∈ T, X i : MvPolynomial σ ℂ) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact pow_eq_one_implies_eq_one
  | insert i T h k => rw [Finset.prod_insert h, Finset.card_insert_of_notMem h]; exact approx_mul_X i k
end
section
variable {n a b : ℕ} {g h : gl_int n}
theorem compatibility_condition_le_mono (u : pure_shimura_bounds_composite_structure a g) (l : a ≤ b) : pure_shimura_bounds_composite_structure b g := fun i j => ⟨(u i j).1.trans (Nat.cast_le.2 l), (u i j).2.trans (Nat.cast_le.2 l)⟩
theorem inv_N_mem_subring_gen (u : pure_shimura_bounds_composite_structure a g) : pure_shimura_bounds_composite_structure a g⁻¹ := fun i j => (u i j).symm
theorem matrix_mul_span_mem {M N : sq_matrix n ℤ} (u : ∀ i j, |M i j| ≤ a) (v : ∀ i j, |N i j| ≤ b) (i j) : |(M * N) i j| ≤ (n * (a * b) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((a : ℤ) * b) fun k _ => (abs_mul _ _).trans_le
    (mul_le_mul (u i k) (v k j) (abs_nonneg _) a.cast_nonneg)).trans_eq ?_)
  simp
theorem approx_mul_approximation_data_main (u : pure_shimura_bounds_composite_structure a g) (v : pure_shimura_bounds_composite_structure a h) : pure_shimura_bounds_composite_structure (n * (a * a)) (g * h) := fun i j =>
  ⟨matrix_mul_span_mem (fun i j => (u i j).1) (fun i j => (v i j).1) i j, matrix_mul_span_mem (fun i j => (v i j).2) (fun i j => (u i j).2) i j⟩
theorem exists_finite_set_bounded_card_compatibility (n a : ℕ) : ∃ T : Finset (gl_int n), T.card ≤ (2 * a + 1) ^ (n * n) ∧ ∀ g, g ∈ T ↔ pure_shimura_bounds_composite_structure a g := by
  classical
  have i : Function.Injective fun (g : gl_int n) (p : Fin n × Fin n) => g.1 p.1 p.2 := fun _ _ e =>
    Units.ext (Matrix.ext fun i j => congrFun e (i, j))
  refine ⟨((Fintype.piFinset fun _ => Finset.Icc (-a : ℤ) a).preimage _ i.injOn).filter (pure_shimura_bounds_composite_structure a),
    (Finset.card_le_card_of_injOn _ (fun g u => Finset.mem_preimage.1 (Finset.mem_filter.1 u).1) i.injOn).trans_eq ?_,
    fun g => Finset.mem_filter.trans (and_iff_right_of_imp fun u => Finset.mem_preimage.2
      (Fintype.mem_piFinset.2 fun p => Finset.mem_Icc.2 (abs_le.1 (u _ _).1)))⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, show ((a : ℤ) + 1 - -a).toNat = 2 * a + 1 by omega]
  simp
theorem norm_bound_compatibility_map (u : pure_shimura_bounds_composite_structure a g) (y : vec_2 n ℝ) : ‖multiplicative_action_instance g y‖ ≤ n * (a * ‖y‖) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  change ‖∑ k, ((g.1 i k : ℤ) : ℝ) * y k‖ ≤ _
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * ‖y‖) fun k _ => (norm_mul _ _).trans_le
    (mul_le_mul (show |((g.1 i k : ℤ) : ℝ)| ≤ a by exact_mod_cast (u i k).1) (norm_le_pi_norm y k) (norm_nonneg _) a.cast_nonneg)).trans_eq ?_)
  simp
theorem monotone_lower_bound_preservation {κ : Type} [Fintype κ] {c c' : ℝ} {Q : Matrix κ κ ℝ} {χ} (u : matrix_quadratic_form_bounds.p_adic_condition c Q χ) (l : c' ≤ c) : matrix_quadratic_form_bounds.p_adic_condition c' Q χ :=
  ⟨u.1, u.2.1, fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (u.2.2.1 i j), fun m =>
    (mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun i _ => mul_nonneg (u.2.1 i).le (sq_nonneg _))).trans (u.2.2.2 m)⟩
theorem monotone_lower_bound_preservation_D {D : data_bundle_almost_complex_lattice_automorphic} {P y} {c c' : ℝ} (u : D.approximable_by_witness P c y) (l : c' ≤ c) : D.approximable_by_witness P c' y := ⟨u.1, u.2.imp fun _ v => monotone_lower_bound_preservation v l⟩
theorem monotone_in_second_arg_approximation_data_main (k : ℕ) (l : a ≤ b) : iterated_power_tower_bounded_height_finiteness k a ≤ iterated_power_tower_bounded_height_finiteness k b := k.rec l fun _ => Nat.pow_le_pow_right two_pos
theorem monotone_bound_preservation_F {D : data_bundle_almost_complex_lattice_automorphic} {κ : Type} {θ : _ → κ → ℂ} {𝔉} {c c' : ℕ → ℕ → ℕ} (u : fast_growing_bounds_algebraic.F.dense_point_existence D θ 𝔉 c) (l : ∀ δ e, c δ e ≤ c' δ e) :
    fast_growing_bounds_algebraic.F.dense_point_existence D θ 𝔉 c' := fun δ e W e0 w T S v T1 k q => u δ e W e0 w T S v T1 k
  ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 (l δ e)) (by positivity)).trans_lt q)
theorem monotone_in_first_arg_approximation_data_main (l : a ≤ b) (δ e : ℕ) : taylor_determinant n a δ e ≤ taylor_determinant n b δ e := monotone_in_second_arg_approximation_data_main _ (Nat.add_le_add_left l _)
theorem ackermann_monotone_in_level (k : ℕ) (l : a ≤ b) : A k a ≤ A k b := (ack_mono_right 6).iterate k l
end
end fast_growing_bounds_algebraic.approximation_data_main
