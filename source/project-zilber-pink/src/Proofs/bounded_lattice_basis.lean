import Proofs.rational_span_subset

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
open Matrix MvPolynomial almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence
variable {D : data_bundle_almost_complex_lattice_automorphic} {V : nat_le_mul_class D.n} {y : vec_2 D.n ℝ}

theorem bounded_lattice_predicate (o : D.compatible_tau_lie V y) {N B : ℕ} (triangular_action_conditions : 0 < N) {v : sq_matrix D.n ℤ} (b : ∀ i j, |v i j| ≤ B)
    (h : ∀ a, cast_vec_int_to_rat (v *ᵥ a) ∈ V ∧ ∀ x ∈ V, ((N : ℚ) • cast_vec_int_to_rat a - cast_vec_int_to_rat (v *ᵥ a)) ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = 0) : bounded_rational_submodule V B := fun a ha => by
  have e1 : (N : ℚ) • a = ∑ j, a j • (N : ℚ) • cast_vec_int_to_rat (Pi.single j 1) :=
    ((congrArg ((N : ℚ) • ·) (pi_eq_sum_univ' a)).trans Finset.smul_sum).trans
      (Finset.sum_congr rfl fun j _ => by rw [single_map_id, smul_comm])
  have z := bounded_lattice_approximation.lie_module_property o (sub_mem (V.smul_mem (N : ℚ) ha) (sum_mem fun j (_ : j ∈ Finset.univ) =>
    V.smul_mem (a j) (h (Pi.single j 1)).1)) fun x hx => by
      rw [e1, ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [← smul_sub, smul_dotProduct, (h _).2 x hx, smul_zero]
  rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 triangular_action_conditions.ne' : (N : ℚ) ≠ 0) a, sub_eq_zero.1 z]
  exact Submodule.smul_mem _ _ (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(h _).1, _, rfl, fun i => by
    rw [mulVec_single_one]; exact b i j⟩))

theorem basis_decomposition_with_bounds (adjoin_computation_bound_from_galois : main_claim_30) : ∃ c₁ c₂ : ℕ, ∀ (V : nat_le_mul_class D.n) y (B : ℕ), D.compatible_tau_lie V y → bounded_rational_submodule V B → ∃ (m : ℕ) (a : Fin m → vec_2 D.n ℤ), m ≤ D.n ∧
    (∀ l, cast_vec_int_to_rat (a l) ∈ V ∧ (∀ i, |a l i| ≤ ((B + 3) ^ c₁ : ℕ)) ∧ ∃ G q μ, adjoin_element_structure D (a l) (((B + 3) ^ c₁ + 2) ^ c₂) G q μ) ∧
    LinearIndependent ℚ (fun l => cast_vec_int_to_rat (a l)) ∧ V ≤ Submodule.span ℚ (Set.range fun l => cast_vec_int_to_rat (a l)) := by
  obtain ⟨c₁, h1⟩ := exists_integer_vector_sequence D
  obtain ⟨c₂, h2⟩ := adjoin_computation_bound_from_galois D
  refine ⟨c₁, c₂, fun V y B o sp => ext_galois_basis (fun t => cast_vec_int_to_rat t ∈ V ∧ (∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ)) ∧
    ∃ G q μ, adjoin_element_structure D t (((B + 3) ^ c₁ + 2) ^ c₂) G q μ) fun x hx => by_contra fun n => ?_⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  have e : ∀ w, eval w (affine_substitution (0 : Unit → ℚ) (fun i _ => f fun j => if i = j then 1 else 0) (X ())) = f w := fun w => by
    rw [affine_substitution_eval_identity, eval_X, zero_add, Finset.sum_apply]
    exact (f.pi_apply_eq_sum_univ w).symm
  obtain ⟨t, p, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := h1 V y B 1 _ o sp ((affine_substitution_degree_bound _ _ _).trans (totalDegree_X _).le) ⟨x, hx, (e x).trans_ne f1⟩
  have s : ∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ) := fun i => (pow_four_le_two_pow i).trans_eq (by push_cast; ring)
  exact two_pow_le_ack_three ((e _).trans (f2.le (Submodule.mem_map_of_mem (Submodule.subset_span
    ⟨t, ⟨p2.1, s, (h2 p p1.1 t _ (p2.2 _ p2.1 (ad_self_zero _))).1 s⟩, rfl⟩))))

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
