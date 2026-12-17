import Proofs.fibonacci_growth_bounds
import Proofs.integral_closure_basis
import Proofs.idempotent_bounded_entries
import Proofs.adjoint_invariant_subspace

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M.polynomial_growth_bound_2
open almost_complex_lattice_automorphic Matrix
open matrix_degree_bounded (map_int_to_rat le_pow_base_bound)
theorem term_soudpy {F : ℕ → ℕ} (e2 : galois_descent_framework.central_idempotent_axioms) (g : fast_growing_structure F) (lin : basis_existence_decomposition.bounded_coefficient_growth F) : schwarz_vanishing_approximation (iterate_99 F) := fun D R e s i_e_anticommutation => by
  classical
  have := g.prod_pow_units s.1
  have n := s.2.1.1
  obtain ⟨sq, idempotent_commutes_with_a, -⟩ := e2 D e i_e_anticommutation
  have cm := fun x => (idempotent_commutes_with_a x).1.trans (idempotent_commutes_with_a x).2.symm
  have property_embedding_monotone_in_R : ∀ i j, vanishing_ideal_cone_geometry (F R) (e.map Complex.ofReal i j) := fun i j => (irreducible_triple_structure.algebraic_integrality_bounds.idempotent_entries_bounded s (p := e.map Complex.ofReal)
    ((Matrix.map_mul (f := Complex.ofRealHom)).symm.trans (congrArg (Matrix.map · Complex.ofReal) sq)) (fun x => (cm x).symm) i j).up g.A_j_le_F
  refine ⟨fun i j => (property_embedding_monotone_in_R i j).up, ?_⟩
  generalize e.map Complex.ofReal = E at cm property_embedding_monotone_in_R
  have c : Fintype.card (Fin D.n × Fin D.n) ≤ F R := by simpa using g.mul R n n
  let M : Matrix (Fin D.n × Fin D.n × Fin D.n) (Fin D.n × Fin D.n) ℂ := of fun q p =>
    (if p.1 = q.2.1 then (D.L.c q.1 p.2 q.2.2 : ℂ) else 0) - (if p.2 = q.2.2 then (D.L.c q.1 q.2.1 p.1 : ℂ) else 0)
  have hM : ∀ x, M *ᵥ x = 0 ↔ ∀ l, of x.curry * (D.L.c l).map Int.cast = (D.L.c l).map Int.cast * of x.curry := fun x => by
    simp [M, funext_iff, ← Matrix.ext_iff, mulVec, dotProduct, Fintype.sum_prod_type, sub_mul, mul_apply, sub_eq_zero, mul_comm (x _)]
  have z : ∀ (p : Prop) [Decidable p] i j k, vanishing_ideal_cone_geometry R (if p then (D.L.c i j k : ℂ) else 0) ∧ (if p then (D.L.c i j k : ℂ) else 0) ∈ (⊥ : Top.filtration_structure_filtration_weight_decomposition) :=
    fun p _ i j k => by
      split_ifs
      exacts [⟨tower_exp_and_integral_bounds.alpha_k_is_integer (s.2.1.2 i j k) (by omega), intCast_mem _ _⟩, ⟨tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (by omega), zero_mem _⟩]
  have h := ((lin (F R) _ _ M 0 ⊥ (show 65536 ≤ F R by omega) c (fun _ _ => g.bounded_sub_F (z ..).1 (z ..).1) fun _ => tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (by omega)).1
    fun _ => ⟨zero_mem _, fun _ => sub_mem (z ..).2 (z ..).2⟩).1 (Function.uncurry E) ((hM _).2 fun l => show E * _ = _ * E by
      simpa [ad, Pi.single_apply] using cm (Pi.single l 1))
  obtain ⟨y, one_le_y_x, y2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ {y | M *ᵥ y = 0 ∧ basis_existence_decomposition.vector_weight_support (F (F R)) y ∧ ∀ j, y j ∈ (⊥ : Top.filtration_structure_filtration_weight_decomposition)}
  have k := ((Submodule.finrank_le (Submodule.span ℂ {y | M *ᵥ y = 0 ∧ basis_existence_decomposition.vector_weight_support (F (F R)) y ∧ ∀ j, y j ∈ (⊥ : Top.filtration_structure_filtration_weight_decomposition)})).trans_eq
    (Module.finrank_fintype_fun_eq_card ℂ)).trans c
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (y2 ▸ h)
  have mv : ∀ a, (of y)ᵀ *ᵥ a = ∑ i, a i • y i := fun a => funext fun p => by simp [mulVec, dotProduct, mul_comm]
  obtain ⟨a, ha, property_B_monotone_in_R, -⟩ := ((lin (F (F R)) _ _ (of y)ᵀ (Function.uncurry E) ⊤ (show 65536 ≤ F (F R) by omega)
    ((Fintype.card_fin _).trans_le (by omega)) (fun p i => (one_le_y_x i).2.1 p) fun p => (property_embedding_monotone_in_R p.1 p.2).up).1
      fun _ => ⟨trivial, fun _ => trivial⟩).2 a ((mv a).trans ha)
  choose q hq using fun i p => IntermediateField.mem_bot.1 ((one_le_y_x i).2.2 p)
  have triangular_action_conditions : ((F (F R)).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hY : ∀ i p, (((((F (F R)).factorial : ℚ) * q i p).num : ℤ) : ℂ) = (F (F R)).factorial * y i p := fun i p => by
    rw [← Rat.cast_intCast, Rat.coe_int_num_of_den_eq_one (factorial_times_rational_is_integer (K.P.height_of_map_injective (algebraMap ℚ ℂ) (hq i p ▸ (one_le_y_x i).2.1 p))), ← hq]
    simp
  have l := g.bounded_factorial_instance (F (F R)) le_rfl
  refine ⟨_, fun i => a i / (F (F R)).factorial, fun i => of fun s t => (((F (F R)).factorial : ℚ) * q i (s, t)).num, fun i =>
    (g.bounded_div_F (property_B_monotone_in_R i) (by simpa using tower_exp_and_integral_bounds.alpha_k_is_integer (K := ℂ) (c := (F (F R)).factorial) (by simpa using l) (by omega))).up, fun i x => ?_,
    Matrix.ext fun s t => ?_⟩
  · rw [ad, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    refine congrArg _ (Matrix.ext fun s t => Int.cast_injective (α := ℂ) ?_)
    have := congrArg (((F (F R)).factorial : ℂ) * ·) (congrFun₂ ((hM _).1 (one_le_y_x i).1 j) s t)
    simpa [mul_apply, hY, Finset.mul_sum, mul_assoc, mul_left_comm] using this
  · refine (congrFun ha (s, t)).symm.trans ?_
    rw [mv, Finset.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ = _ / _ * ((((((F (F R)).factorial : ℚ) * q i (s, t)).num : ℤ) : ℚ) : ℂ)
    rw [Rat.cast_intCast, hY, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ triangular_action_conditions]
    rfl
end fast_growing_bounds_algebraic.M.polynomial_growth_bound_2
