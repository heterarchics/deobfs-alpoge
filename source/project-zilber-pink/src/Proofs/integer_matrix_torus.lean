import Proofs.shimura_linearized_condition
import Proofs.lie_algebra_approximation
import Proofs.axiom_bundle_chains

set_option autoImplicit false
noncomputable section
namespace good_triples_height.ideal_saturation_main_theorems
open Matrix Complex MvPolynomial Filter Topology
open matrix_quadratic_form_bounds theta_series_lie_algebra matrix_quadratic_form_bounds.gaussian_sum_period_domain.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def is_integer_matrix_shimura_heights_and_zariski_topology {m n : Type} (A : Matrix m n ℝ) : Prop := ∃ B : Matrix m n ℤ, B.map (Int.cast : ℤ → ℝ) = A
section
variable {m n o : Type} {A B : Matrix m n ℝ}
theorem is_integer_matrix_shimura_heights_and_zariski_topology.add (h : is_integer_matrix_shimura_heights_and_zariski_topology A) (h' : is_integer_matrix_shimura_heights_and_zariski_topology B) : is_integer_matrix_shimura_heights_and_zariski_topology (A + B) :=
  let ⟨a, e⟩ := h; let ⟨b, e'⟩ := h'; ⟨a + b, by rw [← e, ← e']; ext; simp⟩
theorem is_integer_matrix_shimura_heights_and_zariski_topology.smul (h : is_integer_matrix_shimura_heights_and_zariski_topology A) (k : ℤ) : is_integer_matrix_shimura_heights_and_zariski_topology ((k : ℝ) • A) := let ⟨a, e⟩ := h; ⟨k • a, by rw [← e]; ext; simp⟩
theorem is_integer_matrix_shimura_heights_and_zariski_topology.mul [Fintype n] {C : Matrix n o ℝ} (h : is_integer_matrix_shimura_heights_and_zariski_topology A) (h' : is_integer_matrix_shimura_heights_and_zariski_topology C) : is_integer_matrix_shimura_heights_and_zariski_topology (A * C) :=
  let ⟨a, e⟩ := h; let ⟨b, e'⟩ := h'; ⟨a * b, by rw [← e, ← e']; exact Matrix.map_mul (f := Int.castRingHom ℝ)⟩
theorem is_integer_matrix_shimura_heights_and_zariski_topology.transpose_2 (h : is_integer_matrix_shimura_heights_and_zariski_topology A) : is_integer_matrix_shimura_heights_and_zariski_topology Aᵀ := let ⟨a, e⟩ := h; ⟨aᵀ, e ▸ rfl⟩
theorem is_integer_matrix_shimura_heights_and_zariski_topology.height_sum_le_bounded_arithmetic_instances_3 {ι : Type} [Fintype ι] (k : ι → ℤ) (C : ι → Matrix m n ℤ) :
    is_integer_matrix_shimura_heights_and_zariski_topology (∑ i, (k i : ℝ) • (C i).map (Int.cast : ℤ → ℝ)) := ⟨∑ i, k i • C i, by ext; simp [Matrix.sum_apply]⟩
theorem is_integer_matrix_shimura_heights_and_zariski_topology.make_tuple {a b : is_product_function g r ℝ} (h : is_integer_matrix_shimura_heights_and_zariski_topology a) (h' : is_integer_matrix_shimura_heights_and_zariski_topology b) : is_integer_matrix_shimura_heights_and_zariski_topology (make_tuple a b) := by
  have j : is_integer_matrix_shimura_heights_and_zariski_topology (J (Fin g) ℝ) := ⟨_, Matrix.map_J _ (Int.castRingHom ℝ)⟩
  simpa [theta_series_lie_algebra.make_tuple, sub_eq_add_neg] using ((h'.transpose_2.mul j).mul h).add (((h.transpose_2.mul j).mul h').smul (-1))
end

def good_torus_condition (q Y : ℕ) (T : triplet_structure (g + r)) : Prop := T ∈ extended_siegel_domain g r ∧ (∃ t : matrix_over g ℤ, anti_commutes_with_J t ∧ gaussian_sum_period_domain.root_data_structure ⊤ t (delta_i T) ∧
  |(t * t).trace| ≤ Y) ∧ is_integer_matrix_shimura_heights_and_zariski_topology ((q : ℝ) • abs_ev T) ∧ ∃ s, at_5 T = real_cast_bound_at_level s ∧ is_integer_matrix_shimura_heights_and_zariski_topology ((q : ℝ) • s)

theorem exp_root_of_unity {N : ℕ} {z : ℂ} (n : ℤ) (h : N * z = n) : ex z ^ N = 1 := by
  rw [ex, ← exp_nat_mul, mul_left_comm, h, mul_comm, exp_int_mul_two_pi_mul_I]

theorem eq_complex_dot (τ : triplet_structure g) : theta_series_lie_algebra.theta_series_sum_theta_series_lie_algebra τ = gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ := funext fun y => by unfold theta_series_lie_algebra.theta_series_sum_theta_series_lie_algebra gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra; rfl

variable (f : gaussian_sum_period_domain.Frame)
include f

theorem good_torus_condition.multiplicative_action_instance (choice_q_H_pi_bound : symplectic_embedding_axioms) (m_divisible_by_three : orbit_decomposition_axioms) {q Y : ℕ} {T : triplet_structure (g + r)} (h : good_torus_condition q Y T) {γ : multiplicative_submultiplicative (g + r)} (i : fixes_low_vectors γ) :
    good_torus_condition (2 * q) Y (multiplicative_action_instance γ.1 T) := by
  obtain ⟨hT, ⟨t, t1, t2, sum_bounded_by_next_growth⟩, boolean_component_weight, s, s1, s2⟩ := h
  obtain ⟨-, γ₀, b, c, -, e⟩ := (choice_q_H_pi_bound g r).2.2.1 γ i
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := action_preserves_structure f m_divisible_by_three (decomposition_implies_symmetry choice_q_H_pi_bound i e) e hT
  have map_to_V : is_integer_matrix_shimura_heights_and_zariski_topology (map_to_real_x (b.map Int.cast)) := ⟨b, by ext; simp [map_to_real_x]⟩
  have evaluate_over_D := (show is_integer_matrix_shimura_heights_and_zariski_topology (int_matrix_to_real_matrix_quadratic_form_bounds γ₀.1) from ⟨_, rfl⟩).mul boolean_component_weight
  refine ⟨a1, ⟨γ₀.1 * t * γ₀⁻¹.1, coprime_iff_coprime_of_map.1 (by rw [determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds]; exact conjugation_preserves_predicate γ₀ (coprime_iff_coprime_of_map.2 t1)),
    a2 ▸ conjugation_preserves_property_lie_lattice_entry_bounds f.hL2 (γ := γ₀) (coset_elem := ⊤) (fun _ => Iff.rfl) hT.2 t2, ?_⟩, ?_,
    s + (map_to_real_x ((2 : ℚ)⁻¹ • c.map Int.cast) + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x (b.map Int.cast)) (int_matrix_to_real_matrix_quadratic_form_bounds γ₀.1 * abs_ev T)),
    a_le_t_minus_invR_times_J_with_Q.trans (by rw [s1]; exact (Matrix.map_add _ ofReal_add _ _).symm), ?_⟩
  · rwa [mul_assoc, ← mul_assoc γ₀⁻¹.1, ← mul_assoc γ₀⁻¹.1, approx_mul_inv, one_mul, ← mul_assoc, trace_mul_comm,
      ← mul_assoc, ← mul_assoc, approx_mul_inv, one_mul]
  · convert (evaluate_over_D.add (map_to_V.smul q)).smul 2 using 1
    rw [a3, Matrix.mul_smul]
    push_cast
    module
  · convert (s2.smul 2).add (((show is_integer_matrix_shimura_heights_and_zariski_topology _ from ⟨c, rfl⟩).smul q).add (map_to_V.make_tuple evaluate_over_D)) using 1
    generalize map_to_real_x (b.map Int.cast) = y
    ext
    simp [map_to_real_x, make_tuple]
    ring

theorem good_torus_condition.ratio_of_values_A1 (bound_iterated : germ_valuation_axioms) {M q R : ℕ} (G : approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds g (M * q) R) (H : approximation_growth_bounds.alternative_bound_or_subalgebra g (M * q) R) {T : triplet_structure (g + r)}
    (h : good_torus_condition q R T) : ∃ (k : gaussian_sum_period_domain.vector_field_and_frame_conditions) (s : ℂ), (FiniteDimensional ℚ k ∧ Module.finrank ℚ k ≤ approximation_growth_bounds.E 9 R) ∧ s ≠ 0 ∧
      ∀ i, s * theta_series_lie_algebra.co M T i ∈ k ∧ IsIntegral ℤ (s * theta_series_lie_algebra.co M T i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * theta_series_lie_algebra.co M T i)‖ ≤ Real.exp (approximation_growth_bounds.E 17 R) := by
  obtain ⟨hT, ⟨t, t1, t2, sum_bounded_by_next_growth⟩, ⟨v, boolean_component_weight⟩, S, s1, S', s2⟩ := h
  obtain ⟨k, i_two_ge_one, inv_gamma_mul_eq_one, -, s, s0, hs⟩ := existence_of_bounded_module f G H hT.2 t1 t2 sum_bounded_by_next_growth
  refine ⟨k, s, ⟨i_two_ge_one.2.1, inv_gamma_mul_eq_one⟩, s0, fun i => ?_⟩
  have hM := G.compatible_structure_canonical_family.1
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero_iff.1 hM.ne').1
  have q0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero_iff.1 hM.ne').2
  have d1 := gaussian_sum_period_domain.recursive_finset.standard_rational_eval f.complexification_tensor_lift_2 f.base_exists_all_c (gaussian_sum_period_domain.recursive_finset.hD1 f.complexification_tensor_lift_2)
  obtain ⟨m, hm⟩ : ∃ m : Fin r → ℤ, ∀ j, theta_series_lie_algebra.fin_enum_to_poly_ring i.1 j = m j :=
    ⟨fun j => i.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0, fun j => by cases i.1 <;> simp [theta_series_lie_algebra.fin_enum_to_poly_ring]⟩
  obtain ⟨c, ζ, integer_matrix_one, total_scale⟩ := shift d1 hM hT.2 fun a => (i.2 a : ℕ) * q + M * (v *ᵥ m) a
  have e1 : (abs_ev T *ᵥ fun j => (theta_series_lie_algebra.fin_enum_to_poly_ring i.1 j : ℝ)) = fun a => ((v *ᵥ m) a : ℝ) / q := funext fun a => by
    have : ∀ j, (v a j : ℝ) = q * abs_ev T a j := fun j => congrFun (congrFun boolean_component_weight a) j
    rw [eq_div_iff q0]
    simp only [mulVec, dotProduct, hm, Int.cast_sum, Int.cast_mul, this, Finset.sum_mul, Rat.cast_intCast]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : theta_series_lie_algebra.theta_series_sum_theta_series_lie_algebra (delta_i T) ((fun a => ((i.2 a : ℕ) : ℝ) / M) + fun a => ((v *ᵥ m) a : ℝ) / q) =
      ζ * rational_theta_series (M * q) (delta_i T) c := by
    refine Eq.trans ?_ ((((d1 g).2 _ hT.2).2 _).trans total_scale)
    rw [eq_complex_dot]
    refine congrArg (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra (delta_i T)) (funext fun a => ?_)
    rw [Pi.add_apply]
    generalize (v *ᵥ m) a = y
    push_cast
    field_simp
  obtain ⟨ξ, x1, c0_prime_bound⟩ : ∃ ξ : ℂ, ξ ^ (8 * (M * q) ^ 2) = 1 ∧ theta_series_lie_algebra.co M T i = ξ * rational_theta_series (M * q) (delta_i T) c := by
    rw [(((bound_iterated g r).1 T hT).2.2.2 M i).1, e1, box_sum_over_finite_set, theta_series_lie_algebra.lower_tail_sup, e2]
    refine ⟨_, ?_, (mul_right_comm _ _ _).trans (mul_assoc _ _ _).symm⟩
    rw [mul_pow, mul_pow, integer_matrix_one, exp_root_of_unity (-(4 * (M * q) * ((fun a => ((i.2 a : ℕ) : ℤ)) ⬝ᵥ J (Fin g) ℤ *ᵥ v *ᵥ m))),
      exp_root_of_unity (4 * M ^ 2 * q * (m ⬝ᵥ S' *ᵥ m)), one_mul, one_mul]
    · have : ∀ a b, (S' a b : ℂ) = q * at_5 T a b := fun a b => by
        have h : (S' a b : ℝ) = q * S a b := congrFun (congrFun s2 a) b
        rw [s1]
        exact (show (S' a b : ℂ) = q * (S a b : ℝ) by exact_mod_cast h)
      have g_inverse_lipschitz : ((m ⬝ᵥ S' *ᵥ m : ℤ) : ℂ) = q * ((fun j => (theta_series_lie_algebra.fin_enum_to_poly_ring i.1 j : ℂ)) ⬝ᵥ at_5 T *ᵥ fun j => (theta_series_lie_algebra.fin_enum_to_poly_ring i.1 j : ℂ)) := by
        simp only [mulVec, dotProduct, hm, Int.cast_sum, Int.cast_mul, this, Finset.mul_sum, Rat.cast_intCast]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [Int.cast_mul, g_inverse_lipschitz]
      push_cast
      ring
    · generalize v *ᵥ m = y
      rw [show ((fun a => ((i.2 a : ℕ) : ℝ) / M) ⬝ᵥ J (Fin g) ℝ *ᵥ fun a => (y a : ℝ) / q) =
        ((fun a => ((i.2 a : ℕ) : ℤ)) ⬝ᵥ J (Fin g) ℤ *ᵥ y : ℤ) / (M * q) by
        rw [← Matrix.map_J _ (Int.castRingHom ℝ)]
        simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp; ring]
      have good_point_struct : (M : ℂ) ≠ 0 := by exact_mod_cast M0
      have q_bracket_bound : (q : ℂ) ≠ 0 := by exact_mod_cast q0
      generalize ((fun a => ((i.2 a : ℕ) : ℤ)) ⬝ᵥ J (Fin g) ℤ *ᵥ y) = Z
      push_cast
      field_simp
      try ring
  have p : 0 < 8 * (M * q) ^ 2 := by positivity
  rw [c0_prime_bound, mul_left_comm]
  refine ⟨mul_mem (gaussian_sum_period_domain.root_of_unity_in_k hM i_two_ge_one.2.2.1 x1) (hs c).1, (IsIntegral.of_pow p (x1 ▸ isIntegral_one)).mul (hs c).2.1,
    fun σ => ?_⟩
  rw [map_mul, norm_mul, norm_eq_one_of_pow_eq_one (show σ ξ ^ _ = 1 by rw [← map_pow, x1, map_one]) p.ne', one_mul]
  exact (hs c).2.2 σ

theorem true_case_iff_decomposition (l : symplectic_orbit_axioms_bundle) {𝔩 coset_elem : Lie (g + r)} {b : is_product_function g r ℚ} {c : neighborhood_structure r ℚ} (hc : c.IsSymm) (matrix_conjugate : compatible_data (six_zero_instance 1 b c) coset_elem 𝔩)
    (w : central_element g r ∈ coset_elem) {T₀} (h : theta_series_lie_algebra.good_sequence_properties 𝔩 T₀) : (∀ S ∈ p_ne_two_jet_integral_uniqueness coset_elem, S.IsSymm) ∧ (∀ T, theta_series_lie_algebra.good_sequence_properties 𝔩 T → ∃ τ v s, s.IsSymm ∧
      (matrix_quadratic_form_bounds.good_sequence_properties (zeta_eval_pair coset_elem) τ ∧ v ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ (poly_q_is coset_elem) ∧ s ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ (p_ne_two_jet_integral_uniqueness coset_elem)) ∧
      T = scaled_y0 τ (v + map_to_real_x b) (s + real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) v))) ∧ ∀ τ v s, s.IsSymm →
      matrix_quadratic_form_bounds.good_sequence_properties (zeta_eval_pair coset_elem) τ ∧ v ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ (poly_q_is coset_elem) ∧ s ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ (p_ne_two_jet_integral_uniqueness coset_elem) →
      theta_series_lie_algebra.good_sequence_properties 𝔩 (scaled_y0 τ (v + map_to_real_x b) (s + real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) v))) := by
  have of_symm_c : stabilizes_low_vectors (six_zero_instance 1 b c) := (((l.symplectic_embedding_axioms_2 g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
  have u := SymplecticGroup.symplectic_det of_symm_c.1
  have e : ∀ τ ∈ symm_implies g, ∀ v s, s.IsSymm → mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 b c) (scaled_y0 τ v s) =
      scaled_y0 τ (v + map_to_real_x b) (s + real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) v)) := fun τ h v s hs => by
    rw [((l.orbit_decomposition_axioms_2 g r).2.1 τ h v s hs).2.2.2.2 1 (one_mem _) b c hc, ((f.hL2 g).2.2.1 τ).1,
      show toR (1 : matrix_over g ℚ) = 1 from Matrix.map_one _ (by simp) (by simp), Matrix.one_mul]
  generalize six_zero_instance 1 b c = α at *
  have pq' := (l.h_symplectic_axioms g r α of_symm_c).1
  have k := fun T (h : theta_series_lie_algebra.good_sequence_properties 𝔩 T) => (((l.h_symplectic_axioms g r _ pq').2.2.2 𝔩 coset_elem fun A => by
    rw [matrix_conjugate, nonsing_inv_nonsing_inv _ u, ← mul_assoc, mul_nonsing_inv_cancel_left _ _ u,
      mul_nonsing_inv_cancel_right _ _ u]).2.2 T h.1).2.1 h
  obtain ⟨three_way_shifted_sum, -, eq, -⟩ := (l.stabilizer_axioms_2 g r _ h.1).2.2.1 coset_elem (k _ h).2.1 (coset_elem.le_normalizer w)
  have matrix_left_inverse := fun T (h : T ∈ extended_siegel_domain g r) => ((l.stabilizer_axioms_2 g r T h).2.1 _ _ _ three_way_shifted_sum).1
  simp only [← eq w] at matrix_left_inverse
  refine ⟨three_way_shifted_sum.2.1, fun T hT => ?_, fun τ v s hs a => ?_⟩
  · have m := (k T hT).1
    obtain ⟨a1, a2, -⟩ := (l.orbit_decomposition_axioms_2 g r).1 _ m
    refine ⟨_, _, _, a2, (matrix_left_inverse _ m).1 (k T hT), ?_⟩
    rw [← e (delta_i (mobius_transform_matrix_quadratic_form_bounds α⁻¹ T)) m.2 _ _ a2, a1,
      ← ((l.complex_conjugation_axioms_2 g r T hT.1).2.2.2 _ pq').2.2 α of_symm_c, mul_nonsing_inv _ u, ((f.hL2 _).2.2.1 T).1]
  · obtain ⟨m, a1, a2, a3, -⟩ := (l.orbit_decomposition_axioms_2 g r).2.1 τ a.1.1 v s hs
    exact e τ a.1.1 v s hs ▸ (((l.h_symplectic_axioms g r α of_symm_c).2.2.2 _ _ matrix_conjugate).2.2 _ m).2.1 ((matrix_left_inverse _ m).2 (by rwa [a1, a2, a3]))

end good_triples_height.ideal_saturation_main_theorems
