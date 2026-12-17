import Proofs.modular_forms_vanishing
import Proofs.affine_substitution_degree
import Proofs.bounded_integer_combination
import Proofs.symplectic_bilinear_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result

theorem ext_galois_basis {n : ℕ} {V : nat_le_mul_class n} (p : vec_2 n ℤ → Prop) (h : V ≤ Submodule.span ℚ (cast_vec_int_to_rat '' {a | p a})) : ∃ (m : ℕ) (g : Fin m → vec_2 n ℤ),
    m ≤ n ∧ (∀ l, p (g l)) ∧ LinearIndependent ℚ (fun l => cast_vec_int_to_rat (g l)) ∧ V ≤ Submodule.span ℚ (Set.range fun l => cast_vec_int_to_rat (g l)) := by
  obtain ⟨f, f1, f2, l_fixes_vector_c⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (cast_vec_int_to_rat '' {a | p a})
  choose g g1 g2 using f1
  obtain rfl : (fun l => cast_vec_int_to_rat (g l)) = f := funext g2
  exact ⟨_, g, (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℚ), g1, l_fixes_vector_c, h.trans f2.ge⟩

open Polynomial in
theorem exists_integer_vector_sequence : nonvanishing_integer_point := fun D => by
  obtain ⟨t₀, h0⟩ := adjoint_kernel_and_exponential_coordinate_bounds.space_nonempty D
  obtain ⟨c₁, pj⟩ := existence_of_commuting_projection t₀
  obtain ⟨A, -, hA⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.bilinear_deriv_lift (toBilin' (transpose_relation D.L ℝ))
  obtain ⟨K, hK⟩ := exists_nat_ge A
  obtain ⟨c, H⟩ := polynomial_nat_bounded_by_power ((C K * (C D.n * (X * X)) + 1) * (X + 2) ^ c₁ + C D.n * (X * X))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at H
  refine ⟨c, fun V y B κ P h sp weight_condition_commute_frobenius ⟨a, a1, a2⟩ => ?_⟩
  replace sp := mono sp (Nat.le_add_right B κ)
  replace weight_condition_commute_frobenius := weight_condition_commute_frobenius.trans (Nat.le_add_left κ B)
  rw [← Nat.cast_add]
  generalize B + κ = Y at sp weight_condition_commute_frobenius ⊢
  obtain ⟨l, w, p_adic_prime_nonzero, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := pj V y Y h sp
  obtain ⟨m, g, basis_product, g1, -, g2⟩ := ext_galois_basis (fun a => cast_vec_int_to_rat a ∈ V ∧ ∀ i, |a i| ≤ Y) (lift_equiv sp fun a u v => Submodule.subset_span ⟨a, ⟨u, v⟩, rfl⟩)
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z, Z = D.n * (Y * Y) := ⟨_, rfl⟩
  replace H := H Y
  rw [← one_point_weighted_sum_probabilistic_independence_bounds] at H
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (g2 (sub_mem a1 (V.smul_mem ((K * Z + 1 : ℕ) : ℚ) w_of_EE_identity)))
  obtain ⟨ν, n1, shift_two⟩ : ∃ ν : Fin m → ℕ, (∀ l, ν l ≤ Y) ∧
      MvPolynomial.eval (((K * Z + 1 : ℕ) : ℚ) • cast_vec_int_to_rat w + ∑ l, (ν l : ℚ) • cast_vec_int_to_rat (g l)) P ≠ 0 := by
    by_contra! z
    have := vanishing_set_decay_bound _ _ weight_condition_commute_frobenius z r
    rw [hr, add_sub_cancel] at this
    exact a2 this
  obtain ⟨s, s1, s2⟩ : ∃ s : vec_2 D.n ℤ, ∑ l, (ν l : ℚ) • cast_vec_int_to_rat (g l) = cast_vec_int_to_rat s ∧ ∀ i, |s i| ≤ Z :=
    ⟨fun i => ∑ l, (ν l : ℤ) * g l i, funext fun i => by simp [cast_vec_int_to_rat, Finset.sum_apply], fun i =>
      (extract_witness_from_existential_bounded_field_degree_framework (fun l => (Nat.abs_cast _).trans_le (Int.ofNat_le.2 (n1 l))) fun l => (g1 l).2 i).trans
        (Int.ofNat_le.2 (one_point_weighted_sum_probabilistic_independence_bounds ▸ Nat.mul_le_mul_right _ basis_product))⟩
  have cancellation_mod_three : cast_vec_int_to_rat s ∈ V := s1 ▸ sum_mem fun l _ => V.smul_mem _ (g1 l).1
  rw [s1] at shift_two
  have e : ∀ (k : ℤ) (u : vec_2 D.n ℤ), cast_vec_int_to_rat (k • u + s) = (k : ℚ) • cast_vec_int_to_rat u + cast_vec_int_to_rat s := fun k u => funext fun i => by simp [cast_vec_int_to_rat]
  have pr : ∀ x ∈ D.X, ‖x‖ ≤ -fixed_subfield_def D (int_to_rat_coe (cast_vec_int_to_rat (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s))) x := fun x hx => by
    have e' : int_to_rat_coe (cast_vec_int_to_rat (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s)) = ((K * Z + 1) * l : ℝ) • int_to_rat_coe (cast_vec_int_to_rat t₀) + int_to_rat_coe (cast_vec_int_to_rat s) :=
      funext fun i => by simp [int_to_rat_coe, cast_vec_int_to_rat]
    have bound_iterated := hA (int_to_rat_coe (cast_vec_int_to_rat s)) x
    have k_leq_R_bound : ‖int_to_rat_coe (cast_vec_int_to_rat s)‖ ≤ Z := (pi_norm_le_iff_of_nonneg Z.cast_nonneg).2 fun i => by
      rw [Real.norm_eq_abs, int_to_rat_coe, cast_vec_int_to_rat, Rat.cast_intCast]; exact_mod_cast s2 i
    have card_le_two_pow_T := mul_le_mul_of_nonneg_right (mul_le_mul hK k_leq_R_bound (norm_nonneg _) K.cast_nonneg) (norm_nonneg x)
    have block_matrix_assembly := h0 x hx
    have le_two_pow_T := mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast p_adic_prime_nonzero : (1 : ℝ) ≤ l) block_matrix_assembly (norm_nonneg x) (by positivity))
      (by positivity : (0 : ℝ) ≤ K * Z + 1)
    rw [toBilin'_apply', Real.norm_eq_abs] at bound_iterated
    rw [fixed_subfield_def] at le_two_pow_T
    rw [e', fixed_subfield_def, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith [le_abs_self (int_to_rat_coe (cast_vec_int_to_rat s) ⬝ᵥ transpose_relation D.L ℝ *ᵥ x)]
  obtain ⟨x, x1, c0_prime_bound⟩ := existence_bounded_trace_element (t := ((K * Z + 1 : ℕ) : ℤ) • w + s) pr h
    (by rw [e]; exact add_mem (V.smul_mem _ w_of_EE_identity) cancellation_mod_three) fun x hx => by
      rw [e, e, add_sub_add_right_eq_sub, Int.cast_mul, mul_smul, ← smul_sub, smul_dotProduct, w_of_WEx_identity x hx, smul_zero]
  · refine ⟨_, x, x1, c0_prime_bound, by rwa [e, Int.cast_natCast], fun i => (abs_add_le _ _).trans (le_trans (add_le_add ?_ (s2 i))
      (by exact_mod_cast H : (((K * Z + 1) * (Y + 2) ^ c₁ : ℕ) : ℤ) + Z ≤ _))⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul (K * Z + 1)]
    exact mul_le_mul_of_nonneg_left (W_cubed_zero i) (Int.natCast_nonneg _)

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
