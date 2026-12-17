import Proofs.diophantine_approximation_4
import Proofs.int_to_rat_matrix_map
import Proofs.matrix_det_power_inequality
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H.galois_descent_valuation
open Matrix W

section
variable {A A' κ κ' : Type} {X : Set A} {Y : Set A'} {π : A' → A}
theorem property_preserved_under_pullback [Fintype κ] {B B' : ℝ} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} {a' : A' → ℂ} (h : structure_ambient_group_axioms X B k a b) (l : B ≤ B')
    (m : Set.MapsTo π Y X) (e : ∀ y ∈ Y, a' y = a (π y)) : structure_ambient_group_axioms Y B' k a' fun y => b (π y) :=
  let ⟨P, p, q, r, s⟩ := h
  ⟨P, p, q, fun y u => e y u ▸ r _ (m u), fun σ x t z => (s σ x t z).trans (by gcongr)⟩
theorem property_preserved_under_coefficient_change [Fintype κ] {B B' : ℝ} {k : ℕ} {a a' : A → ℂ} {b : A → κ → ℂ} (h : structure_ambient_group_axioms X B k a b) (l : B ≤ B')
    (e : ∀ y ∈ X, a' y = a y) : structure_ambient_group_axioms X B' k a' b := property_preserved_under_pullback (π := id) h l (Set.mapsTo_id _) e
theorem relation_pullback_along_surjection {a : A → κ → ℂ} {b : A → κ' → ℂ} {ν : ℕ} (h : weight_pair_condition X a b ν) (m : Set.MapsTo π Y X) (s : Set.SurjOn π Y X) :
    weight_pair_condition Y (fun y => a (π y)) (fun y => b (π y)) ν := by
  refine ⟨fun k P u v => Submodule.span_mono (fun Q w => ?_) (h.1 k P u fun x z => ?_), fun y u v => h.2 _ (m u) fun x z => ⟨z, ?_⟩⟩
  · exact ⟨w.1, w.2.1, fun y z => w.2.2 _ (m z)⟩
  · obtain ⟨y, u, rfl⟩ := s z
    exact v y u
  · obtain ⟨x, t, rfl⟩ := s z
    rintro _ ⟨k, P, c, d, rfl⟩
    exact (v t).2 _ ⟨k, P, c, d, rfl⟩
end
theorem inverse_matrix_apply_cancel {m n : ℕ} {α : Matrix (Fin m) (Fin n) ℚ} {α' : Matrix (Fin n) (Fin m) ℚ} (h : α * α' = 1) (y : vec_2 m ℝ) :
    integrality_conditions_main α (integrality_conditions_main α' y) = y := by
  rw [integrality_conditions_main, integrality_conditions_main, mulVec_mulVec, show α.map Rat.cast * α'.map Rat.cast = (α * α').map Rat.cast from
    (Matrix.map_mul (f := Rat.castHom ℝ)).symm, h, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
theorem jacobian_existence_for_domain_map (jac : transfer_data_property) {D D' : data_bundle_almost_complex_lattice_automorphic} {α N β β'} (h : D'.matroid_isomorphism D α) (d : ∀ i k, (α i k).den ∣ N) (triangular_action_conditions : 0 < N) (b : cartan_matrix_condition D β) (b' : cartan_matrix_condition D' β') :
    ∃ J, structure_morphism_data D D' β β' (integrality_conditions_main α) J (N ^ 2 * (transpose_relation D'.L ℤ).det.natAbs) := by
  obtain ⟨s, e, J, delta_x_expansion_sum, delta_eq_difference, h_main_implication, commutator_prop_imp⟩ := jac D D' α N β β' h d triangular_action_conditions b b'
  refine ⟨fun y => (J y).det, ⟨h.2.2.2, s⟩, ⟨delta_x_expansion_sum, delta_eq_difference, fun f u => (h_main_implication f u).1⟩, ⟨e, fun s u y m => ?_⟩, fun M k f u => mul_assoc M _ _ ▸ commutator_prop_imp M k f u⟩
  refine .trans ?_ (matrix_det_cons_factorization e (s (integrality_conditions_main α y)) (fun j i => prime_span_is_prime D (β i) (s · j) (integrality_conditions_main α y)) (J y))
  simp only [taylor_determinant, fun j => (h_main_implication _ (u j)).2 y m]

theorem coprime_val_eq_one {D D' : data_bundle_almost_complex_lattice_automorphic} {β β' π π' J J' L L' r M w Δ} {z' : _ → Fin r → ℂ} (t : structure_morphism_data D D' β β' π J L) (t' : structure_morphism_data D' D β' β π' J' L')
    (i : ∀ y, π' (π y) = y) (e' : embedding_data_automorphic_transfer_framework D' M w z' Δ) (b : cartan_matrix_condition D' β') : ∀ y ∈ D'.X, J y * J' (π y) = 1 := fun y u => by
  obtain ⟨I, n⟩ := e'.derivative_injectivity β' b y u
  obtain ⟨g, w_of_EE_identity⟩ := t.wr
  obtain ⟨g', w_of_WEx_identity⟩ := t'.wr
  have := (w_of_EE_identity _ (fun j => t'.jet_implies.2.2 _ (e'.theta_specialization (I (j.cast (congrArg (· + 1) g')))).1.1) y u).trans (congrArg (J y * ·)
    (w_of_WEx_identity (fun x => z' x ∘ I) (fun j => (e'.theta_specialization (I j)).1.1) _ (t.on.1 u)))
  simp only [i] at this
  exact mul_right_cancel₀ n (by rw [one_mul, mul_assoc]; exact this.symm)
theorem full_rank_square_matrix_invertible {D D' : data_bundle_almost_complex_lattice_automorphic} {α N} (i : D'.matroid_isomorphism D α) (d : ∀ i k, (α i k).den ∣ N) (p : 0 < N ^ 2 * (transpose_relation D'.L ℤ).det.natAbs) :
    ∃ α', D.matroid_isomorphism D' α' ∧ (∀ i k, (α' i k).den ∣ N ^ 2 * (transpose_relation D'.L ℤ).det.natAbs) ∧ α * α' = 1 ∧ α' * α = 1 := by
  obtain ⟨α', ⟨-, hm⟩, ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩, x, x', _, A', -, u, v⟩ := triangular_group_structure.exists_integral_inverse i d
  refine ⟨α', ⟨le_antisymm (rank_le_width _) (by simpa [i_two_ge_one] using rank_mul_le_right α α'), i.2.1.symm, hm⟩,
    fun i k => den_divisibility (congrFun (congrFun u i) k) p ?_, i_two_ge_one, inv_gamma_mul_eq_one⟩
  rw [v]
  exact dvd_mul_left _ _
theorem combined_height_bound_with_jacobian {A κ κ' : Type} [Fintype κ] [Fintype κ'] {Y : Set A} {B B₁ B₂ : ℝ} {w w' : ℕ} {d d' l l' ρ : ℂ} {J J' : A → ℂ}
    {a : A → κ → ℂ} {b : A → κ' → ℂ} (h : ∀ j, structure_ambient_group_axioms Y B₁ w (fun y => d * (l' ^ w / l ^ w' * (J y ^ w * a y j) ^ w')) b)
    (h' : ∀ j, structure_ambient_group_axioms Y B₂ w' (fun y => d' * (l ^ w' / l' ^ w * (J' y ^ w' * b y j) ^ w)) a) (hd : bounded_integral_element_conjecture_hypothesis_coercions B₁ d) (hd' : bounded_integral_element_conjecture_hypothesis_coercions B₂ d')
    (le : B₁ + B₂ ≤ B) (p_adic_prime_nonzero : l ≠ 0) (h_l_exists_4 : l' ≠ 0) (hρ : ρ ^ w' = l' ^ w / l ^ w') (one : ∀ y ∈ Y, J y * J' y = 1) :
    paired_relation_structure Y B (d * d') w' w (fun y => (ρ * J y ^ w) • a y) b := by
  refine ⟨fun j => property_preserved_under_coefficient_change (K.scaling_preserves_vanishing_bound (h j) hd') le fun y _ => ?_,
    fun j => property_preserved_under_coefficient_change ((algebraic_closure_elimination.algebraic_closure_main_theorem _ _ _ Y _ 0 w' 1 _ a b one_pos (K.scaling_preserves_vanishing_bound (h' j) hd)).2.2.2.2 fun y => ρ * J y ^ w)
      ((add_comm B₂ B₁).trans_le le) fun y u => ?_⟩
  · simp only [← hρ, Pi.smul_apply, smul_eq_mul]
    ring
  · have := left_ne_zero_of_mul_eq_one (one y u)
    simp only [mul_pow, hρ, eq_inv_of_mul_eq_one_right (one y u), ← pow_mul, mul_comm w w', inv_pow]
    field_simp
theorem height_mul_le_sum {B B₁ B₂ : ℝ} {d d' : ℂ} (hd : bounded_integral_element_conjecture_hypothesis_coercions B₁ d) (hd' : bounded_integral_element_conjecture_hypothesis_coercions B₂ d') (le : B₁ + B₂ ≤ B) : bounded_integral_element_conjecture_hypothesis_coercions B (d * d') := ⟨hd.1.mul hd'.1, fun σ => by
  rw [map_mul, norm_mul]
  exact (mul_le_mul (hd.2 σ) (hd'.2 σ) (norm_nonneg _) (Real.exp_nonneg _)).trans ((Real.exp_add _ _).ge.trans (Real.exp_le_exp.2 le))⟩
theorem main_inequality_bound_quadratic_form_packing_bounds {Δ N ν k k' : ℕ} (c : ℕ) {B : ℝ} (b : 0 ≤ B) (triangular_action_conditions : 0 < N) (weight_bound_mul : 0 < ν) (kappa_injective : 0 < k) (n_drop_first_var : 0 < k') (q : k ≤ Δ) (q' : k' ≤ Δ) :
    (Δ + B + Real.log ((N ^ 2 * k' : ℕ) * ν) + 2) ^ c + (Δ + B + Real.log (((N ^ 2 * k') ^ 2 * k : ℕ) * ν) + 2) ^ c ≤
      (Δ + B + Real.log (N * ν) + 2) ^ (3 * c + 1) := by
  have n1 := rational_num_bound (c := c) b triangular_action_conditions weight_bound_mul (mul_pos (pow_pos triangular_action_conditions 2) n_drop_first_var) (Nat.mul_le_mul (Nat.pow_le_pow_right triangular_action_conditions (by norm_num))
    (q'.trans (Nat.le_self_pow three_ne_zero _)))
  have shift_two := rational_num_bound (c := c) (Δ := Δ) b triangular_action_conditions weight_bound_mul (mul_pos (pow_pos (mul_pos (pow_pos triangular_action_conditions 2) n_drop_first_var) 2) kappa_injective)
    ((Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ q') 2) q).trans_eq (by ring))
  linarith

theorem min_add_x : main_implication_chain_polynomial_coefficient_bounds_approximation := by
  intro _ jac unit_factor_two n
  obtain ⟨c, H⟩ := unit_factor_two n
  refine ⟨3 * c + 1, fun D D' r r' M M' w w' z z' Δ β β' lam h_poly_witness B N ν l m m' k k' b triangular_action_conditions weight_bound_mul e e' a a' => ?_⟩
  by_cases l' : D'.n ≤ n
  swap
  · refine ⟨1, one_ne_zero, ⟨isIntegral_one, fun σ => ?_⟩, fun α h => (l' (h.2.1.trans_le l)).elim⟩
    rw [map_one, norm_one, ← Nat.cast_mul]
    exact Real.one_le_exp (by have := Real.log_natCast_nonneg (N * ν); positivity)
  have kappa_injective : ∀ D : data_bundle_almost_complex_lattice_automorphic, 0 < (transpose_relation D.L ℤ).det.natAbs := fun D =>
    Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (L.M_nonsingular (R := ℚ) D.mem)))
  have monomial_to_poly : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {r M w} {z : _ → Fin r → ℂ} {β lam}, transfer_structure_linear_algebra_transfer D M w z β lam ((Δ + 2) ^ (3 * c + 1)) B →
      transfer_structure_linear_algebra_transfer D M w z β lam ((Δ + 2) ^ c) B := fun ⟨a, b, S, s, t⟩ =>
    ⟨a, b, S, ⟨s.1, fun k q => s.2 k (q.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩, t⟩
  have L1 := mul_pos (pow_pos triangular_action_conditions 2) (kappa_injective D')
  have le := main_inequality_bound_quadratic_form_packing_bounds c b triangular_action_conditions weight_bound_mul (kappa_injective D) (kappa_injective D') (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k))
    (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k'))
  obtain ⟨d, d0, hd, h⟩ := H D D' r r' M M' w w' z z' Δ β β' lam h_poly_witness B _ ν l l' m m' b L1 weight_bound_mul e e' (monomial_to_poly a) (monomial_to_poly a')
  obtain ⟨d', h_finrank_nonneg_2, hd', h'⟩ := H D' D r' r M' M w' w z' z Δ β' β h_poly_witness lam B _ ν l' l m' m b (mul_pos (pow_pos L1 2) (kappa_injective D)) weight_bound_mul e' e
    (monomial_to_poly a') (monomial_to_poly a)
  refine ⟨d * d', mul_ne_zero d0 h_finrank_nonneg_2, height_mul_le_sum hd hd' le, fun α i bounded_of_succ c1 c2 => ?_⟩
  obtain ⟨α', i', h_single_index, i_two_ge_one, inv_gamma_mul_eq_one⟩ := full_rank_square_matrix_invertible i bounded_of_succ L1
  obtain ⟨J, t⟩ := jacobian_existence_for_domain_map jac i bounded_of_succ triangular_action_conditions a.1 a'.1
  obtain ⟨J', t'⟩ := jacobian_existence_for_domain_map jac i' h_single_index L1 a'.1 a.1
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (h_poly_witness ^ w / lam ^ w') e'.pos.2.2.2.1
  have abs_le_one_cases := relation_pullback_along_surjection c2 t'.on.1 t'.on.2
  simp only [inverse_matrix_apply_cancel i_two_ge_one] at abs_le_one_cases
  obtain ⟨φ, f, g⟩ := t.jet_implies.2.1
  exact ⟨fun y => ρ * J y ^ w, ⟨fun x => ρ * φ x ^ w, (f.pow w).const_mul ρ, fun y u => congrArg (ρ * · ^ w) (g y u)⟩,
    combined_height_bound_with_jacobian (J' := fun y => J' (integrality_conditions_main α y)) (h _ J t c1) (fun j => property_preserved_under_pullback (h' _ J' t' abs_le_one_cases j) le_rfl t.on.1 fun y _ => by rw [inverse_matrix_apply_cancel inv_gamma_mul_eq_one])
      hd hd' le a.2.1 a'.2.1 hρ (coprime_val_eq_one t t' (inverse_matrix_apply_cancel inv_gamma_mul_eq_one) e' a'.1)⟩

end almost_complex_lattice_automorphic.smoothness_elimination_density.H.galois_descent_valuation
