import Proofs.shimura_period_map
import Proofs.symplectic_block_decomposition_2
import Proofs.polynomial_growth_subalgebra_3
import Proofs.automorphic_transfer_hypotheses_3

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.analytic_matrix_symplectic.is_compatible_galois_descent_and_valuation_bounds
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
open almost_complex_lattice_automorphic.L (gl_int_to_matrix_R gl_int_to_matrix_R_mul gl_int_to_matrix_R_inv)
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct multiplicative_submultiplicative anti_commutes_with_J omega_is_good toR)
open matrix_quadratic_form_bounds.poly_q (int_to_rat_mul ring_hom_one_matrix_quadratic_form_bounds_2)
open theta_series_lie_algebra (submodule_of_sub make_tuple six_zero_instance fromBlocks_2 g_inverse_lipschitz is_product_function neighborhood_structure is_block_upper_triangular seminorm_axioms symplectic_embedding_axioms complex_conjugation_axioms low fixes_low_vectors central_element submatrix_top_left_sum_type extended_siegel_domain toC)
variable {n g r : ℕ}

def is_integer_matrix_integer_matrix_properties {ι κ : Type} (A : Matrix ι κ ℚ) : Prop := ∀ i j, A i j ∈ (Int.castRingHom ℚ).range
section
variable {ι κ κ' : Type} {A : Matrix ι κ ℚ} {B : Matrix κ κ' ℚ} {c : ℚ}
theorem is_integer_matrix_integer_matrix_properties.mul [Fintype κ] (a : is_integer_matrix_integer_matrix_properties A) (b : is_integer_matrix_integer_matrix_properties B) : is_integer_matrix_integer_matrix_properties (A * B) := fun i j => Subring.sum_mem _ fun k _ => mul_mem (a i k) (b k j)
theorem is_integer_matrix_integer_matrix_properties.smul (a : is_integer_matrix_integer_matrix_properties A) (h : c ∈ (Int.castRingHom ℚ).range) : is_integer_matrix_integer_matrix_properties (c • A) := fun i j => mul_mem h (a i j)
theorem is_integer_matrix_integer_matrix_properties.neg_2 (a : is_integer_matrix_integer_matrix_properties A) : is_integer_matrix_integer_matrix_properties (-A) := fun i j => neg_mem (a i j)
theorem is_integer_matrix_integer_matrix_properties.transpose_2 (a : is_integer_matrix_integer_matrix_properties A) : is_integer_matrix_integer_matrix_properties Aᵀ := fun i j => a j i
theorem ev_z_eval_one : is_integer_matrix_integer_matrix_properties (0 : Matrix ι κ ℚ) := fun _ _ => zero_mem _
theorem integer_matrix_one [DecidableEq ι] : is_integer_matrix_integer_matrix_properties (1 : Matrix ι ι ℚ) := fun i j => by
  rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
end
theorem integer_matrix_iff_coe {A : matrix_over g ℚ} : is_integer_matrix_integer_matrix_properties A ↔ ∃ B, A = omega_is_good B := ⟨fun h => by
  choose B e using fun i j => RingHom.mem_range.1 (h i j)
  exact ⟨of B, Matrix.ext fun i j => (e i j).symm⟩, fun ⟨B, e⟩ i j => ⟨B i j, by rw [e]; rfl⟩⟩
theorem jacobian_radical_map_cast (K : Type) [Field K] : (J (Fin g) ℤ).map (Int.castRingHom K) = J (Fin g) K := by
  ext (i | i) (j | j) <;> simp [J, one_apply]
theorem integrality_of_jacobian_radical_rat : is_integer_matrix_integer_matrix_properties (J (Fin g) ℚ) := integer_matrix_iff_coe.2 ⟨_, (jacobian_radical_map_cast ℚ).symm⟩
theorem integrality_of_construction {a v v' S c d} (ha : is_integer_matrix_integer_matrix_properties a) (boolean_component_weight : is_integer_matrix_integer_matrix_properties v) (hv' : is_integer_matrix_integer_matrix_properties v') (hS : is_integer_matrix_integer_matrix_properties S) (hc : is_integer_matrix_integer_matrix_properties c) (hd : is_integer_matrix_integer_matrix_properties d) :
    is_integer_matrix_integer_matrix_properties (fromBlocks_2 a v v' S c d : matrix_over (g + r) ℚ) := fun i j => by
  obtain ⟨i, rfl⟩ := (g_inverse_lipschitz g r).surjective i
  obtain ⟨j, rfl⟩ := (g_inverse_lipschitz g r).surjective j
  simp only [fromBlocks_2, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i | i <;> rcases j with j | j | j
  exacts [ha _ _, zero_mem _, boolean_component_weight _ _, hv' _ _, hc _ _, hS _ _, zero_mem _, zero_mem _, hd _ _]
theorem integrality_of_scaled_vector {c : ℚ} {v : is_product_function g r ℚ} (h : c ∈ (Int.castRingHom ℚ).range) (boolean_component_weight : is_integer_matrix_integer_matrix_properties v) : is_integer_matrix_integer_matrix_properties (submodule_of_sub c 0 v 0) :=
  integrality_of_construction ev_z_eval_one boolean_component_weight (boolean_component_weight.transpose_2.mul integrality_of_jacobian_radical_rat).neg_2 ev_z_eval_one (integer_matrix_one.smul (neg_mem h)) (integer_matrix_one.smul h)
section
variable (K : Type) [Field K] [CharZero K]
theorem good_element_iff_fixed_by_low {β : multiplicative_submultiplicative (g + r)} : fixes_low_vectors β ↔ ∀ j, β.1.map (Int.cast : ℤ → K) *ᵥ low K g j = low K g j :=
  forall_congr' fun j => by
    simp only [low, mulVec_single_one, funext_iff, col_apply, map_apply, Pi.single_apply]
    refine forall_congr' fun i => ?_
    split_ifs <;> norm_cast
theorem span_membership_in_submodule {B : matrix_over g ℤ} : B ∈ symplecticGroup (Fin g) ℤ ↔ B.map (Int.cast : ℤ → K) ∈ symplecticGroup (Fin g) K := by
  rw [SymplecticGroup.mem_iff', SymplecticGroup.mem_iff', ← jacobian_radical_map_cast K, ← (Matrix.map_injective (f := Int.castRingHom K) Int.cast_injective).eq_iff]
  simp only [Matrix.map_mul]
  rfl
end

theorem conj (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (M : seminorm_axioms) (M2 : symplectic_embedding_axioms) (valuation_integral_closure_convergence : complex_conjugation_axioms) {φ : matrix_over (g + r) ℚ →ₗ[ℚ] matrix_over (g + r) ℚ} (h : parabolic_automorphism_structure φ)
    (i0 : ∀ A, is_block_upper_triangular A → φ A = 0 → A = 0) (gamma_in_level3_implies : ∀ A, is_block_upper_triangular A → is_integer_matrix_integer_matrix_properties A → is_integer_matrix_integer_matrix_properties (φ A)) (w_of_WEx_identity : ∃ B, is_integer_matrix_integer_matrix_properties B ∧ φ (central_element g r) = central_element g r + (2 : ℚ) • B)
    (good_dim : ∀ T ∈ extended_siegel_domain g r, ∀ A, is_block_upper_triangular A → theta_series_lie_algebra.to_onnf_abbrev T = toC A → ∃ T' ∈ extended_siegel_domain g r, theta_series_lie_algebra.to_onnf_abbrev T' = toC (φ A)) :
    ∃ β : multiplicative_submultiplicative (g + r), fixes_low_vectors β ∧ ∀ A, is_block_upper_triangular A → φ A * omega_is_good β.1 = omega_is_good β.1 * A := by
  rcases r with _ | r
  · have fin_sum_inclusion : ∀ A : matrix_over (g + 0) ℚ, anti_commutes_with_J A → is_block_upper_triangular A := fun A a => ⟨a, 0, fun j => j.elim0⟩
    have pu : ∀ A : matrix_over (g + 0) ℂ, submatrix_top_left_sum_type A = A := fun A => by ext (i | i) (j | j) <;> rfl
    have gc : ∀ T ∈ extended_siegel_domain g 0, theta_series_lie_algebra.to_onnf_abbrev T = theta_series_lie_algebra.real_cast_bound_at_level (matrix_quadratic_form_bounds.cast_to_complex T) := fun T t => (pu _).symm.trans
      ((congrArg submatrix_top_left_sum_type (valuation_integral_closure_convergence g 0 T t).2.2.1).trans ((M g 0).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1)
    have scaling_factor_existence : ∀ A : matrix_over (g + 0) ℚ, theta_series_lie_algebra.real_cast_bound_at_level (toR A) = toC A := fun A => by ext; simp [theta_series_lie_algebra.real_cast_bound_at_level, toR, toC]
    obtain ⟨β, e⟩ := def_family_of_subgroups.ad_surjective l1 choice_q_H_pi_bound φ (fun A a => (h.par A (fin_sum_inclusion A a)).1) (fun A B a b => h.commutator_x A B (fin_sum_inclusion A a) (fin_sum_inclusion B b))
      (fun B b => (h.surjectivity_alpha B (fin_sum_inclusion B b)).imp fun A a => ⟨a.1.1, a.2⟩) (fun A a => i0 A (fin_sum_inclusion A a)) (fun Y ⟨y, τ, t, e⟩ => by
        obtain ⟨T, t', e'⟩ := good_dim τ ⟨t.1, t⟩ Y (fin_sum_inclusion Y y) (by rw [gc τ ⟨t.1, t⟩, e, scaling_factor_existence])
        rw [gc T t', ← scaling_factor_existence] at e'
        exact ⟨(h.par Y (fin_sum_inclusion Y y)).1, T, t'.2, Matrix.map_injective ofReal_injective e'⟩)
      fun A a => integer_matrix_iff_coe.1 (gamma_in_level3_implies _ (fin_sum_inclusion _ (antisymmetric_map (Int.castRingHom ℚ) a)) (integer_matrix_iff_coe.2 ⟨A, rfl⟩))
    exact ⟨β, fun j => j.elim0, fun A a => e A a.1⟩
  obtain ⟨γ, s, b, S, q, e, boolean_component_weight, H⟩ := tower_one_lower_bound M 0 h M2
  obtain ⟨B, select_good_mf, eB⟩ := w_of_WEx_identity
  have gamma_is_integer_matrix : is_integer_matrix_integer_matrix_properties γ := fun i k => by
    have := congrFun₂ (boolean_component_weight (single k 0 1)) i 0
    rw [mul_single_apply_same, mul_one] at this
    exact this ▸ gamma_in_level3_implies _ (P M 0 _ Q_times_opaque_zero_le_J isSymm_zero) (integrality_of_scaled_vector (zero_mem _) fun i j => by
      rw [single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) _ _
  obtain rfl : b = (2 : ℚ) • predicate_from_base_condition B := by simpa [central_element, top_left_block_of_embed] using congrArg predicate_from_base_condition (e.symm.trans eB)
  obtain rfl : S = (2 : ℚ) • pS B := by simpa [central_element, bottom_right_block_of_embed] using congrArg pS (e.symm.trans eB)
  have evaluate_over_D : is_integer_matrix_integer_matrix_properties (predicate_from_base_condition B) := fun _ _ => select_good_mf _ _
  have map_to_V := evaluate_over_D.smul (c := 2) ⟨2, rfl⟩
  obtain ⟨β, eβ⟩ := integer_matrix_iff_coe.1 (show is_integer_matrix_integer_matrix_properties (six_zero_instance γ ((2 : ℚ) • predicate_from_base_condition B) ((2 : ℚ)⁻¹ • (2 : ℚ) • pS B)) from
    integrality_of_construction gamma_is_integer_matrix map_to_V ((map_to_V.transpose_2.mul integrality_of_jacobian_radical_rat).mul gamma_is_integer_matrix).neg_2 (by
      rw [Matrix.mul_smul, inv_smul_smul₀ two_ne_zero, inv_smul_smul₀ two_ne_zero]
      exact fun i j => sub_mem (select_good_mf _ _) ((map_to_V.transpose_2.mul integrality_of_jacobian_radical_rat).mul evaluate_over_D i j)) integer_matrix_one integer_matrix_one)
  obtain ⟨p1, p2⟩ := (((M2 g (r + 1)).1 ℚ).1 _).2 ⟨γ, s, _, _, q.smul _, eβ.symm⟩
  exact ⟨⟨β, (span_membership_in_submodule ℚ).2 p1⟩, (good_element_iff_fixed_by_low ℚ).2 p2, eβ ▸ H⟩

variable {𝔲 : theta_series_lie_algebra.Sub r} {D : theta_structure_torus_fourier_theta_series n} {ρ : vec_2 n ℚ →ₗ[ℚ] matrix_over (g + r) ℚ} {β β' : multiplicative_submultiplicative (g + r)} {a a' : sq_matrix n ℤ}
section
variable (K : Type) [Field K] [CharZero K]
theorem rho_map_rat_cast_eq (x : vec_2 n ℚ) : rank_in_subset ρ K (bounded_of_le K x) = (ρ x).map Rat.cast := by
  have : ρ x = ∑ i, x i • ρ (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, map_smul]
  rw [this]
  ext i j
  simp [rank_in_subset, Fintype.linearCombination_apply, Matrix.sum_apply, bounded_of_le]
theorem matrix_vector_cast_commutes (a : sq_matrix n ℤ) (x : vec_2 n ℚ) : bounded_of_le K (a.map Int.cast *ᵥ x) = a.map Int.cast *ᵥ bounded_of_le K x :=
  funext fun i => by simp [bounded_of_le, mulVec, dotProduct]
theorem scalar_extension_ad_compat (x y : vec_2 n ℚ) : bounded_of_le K (ad D.L ℚ x *ᵥ y) = ad D.L K (bounded_of_le K x) *ᵥ bounded_of_le K y :=
  funext fun i => ((Rat.castHom K).map_mulVec _ y i).trans (by rw [S.map_ad_map]; rfl)
theorem int_to_complex_vec : Function.Injective (bounded_of_le K : vec_2 n ℚ → _) := fun _ _ e => funext fun i => Rat.cast_injective (congrFun e i)
omit [CharZero K] in
theorem ext_galois_basis {f : vec_2 n K →ₗ[K] matrix_over g K} {a : sq_matrix n K} {p : matrix_over g K} (h : ∀ i, f (a *ᵥ Pi.single i 1) * p = p * f (Pi.single i 1))
    (x : vec_2 n K) : f (a *ᵥ x) * p = p * f x := by
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, h]
end
theorem dual_map_int_mul_compat (a : sq_matrix n ℤ) (b : vec_2 n ℤ) : cast_vec_int_to_rat (a *ᵥ b) = a.map Int.cast *ᵥ cast_vec_int_to_rat b := funext fun i => by simp [cast_vec_int_to_rat, mulVec, dotProduct]
variable (ρ) in
def respects_quadratic_scaling (β : multiplicative_submultiplicative (g + r)) (a : sq_matrix n ℤ) : Prop := ∀ x, ρ (a.map Int.cast *ᵥ x) * omega_is_good β.1 = omega_is_good β.1 * ρ x
theorem respects_quadratic_scaling.mul (h : respects_quadratic_scaling ρ β a) (h' : respects_quadratic_scaling ρ β' a') : respects_quadratic_scaling ρ (β * β') (a * a') := fun x => by
  rw [show (a * a').map (Int.cast : ℤ → ℚ) = a.map Int.cast * a'.map Int.cast from Matrix.map_mul (f := Int.castRingHom ℚ),
    ← mulVec_mulVec, show omega_is_good (β * β').1 = omega_is_good β.1 * omega_is_good β'.1 from int_to_rat_mul _ _, ← mul_assoc, h, mul_assoc, h', mul_assoc]
theorem inv_apply_2 (β : multiplicative_submultiplicative g) : omega_is_good β.1 * omega_is_good (β⁻¹).1 = 1 ∧ omega_is_good (β⁻¹).1 * omega_is_good β.1 = 1 :=
  ⟨(int_to_rat_mul _ _).symm.trans ((congrArg (omega_is_good ·.1) (mul_inv_cancel β)).trans ring_hom_one_matrix_quadratic_form_bounds_2),
    (int_to_rat_mul _ _).symm.trans ((congrArg (omega_is_good ·.1) (inv_mul_cancel β)).trans ring_hom_one_matrix_quadratic_form_bounds_2)⟩
theorem respects_quadratic_scaling.action_preserves_membership {γ : gl_int n} (h : respects_quadratic_scaling ρ β γ.1) : respects_quadratic_scaling ρ β⁻¹ (γ⁻¹).1 := fun x => by
  have := h (gl_int_to_matrix_R ℚ γ⁻¹ *ᵥ x)
  rw [mulVec_mulVec, (gl_int_to_matrix_R_inv γ).1, one_mulVec] at this
  rw [← one_mul (ρ _ * _), ← (inv_apply_2 β).2, mul_assoc, ← mul_assoc (omega_is_good β.1), ← this, mul_assoc, (inv_apply_2 β).1, mul_one]
theorem is_unit_iff_mul_vmap_eq_id : respects_quadratic_scaling ρ 1 a ↔ ∀ x, ρ (a.map Int.cast *ᵥ x) = ρ x := forall_congr' fun x => by
  rw [show omega_is_good (1 : multiplicative_submultiplicative (g + r)).1 = 1 from ring_hom_one_matrix_quadratic_form_bounds_2, mul_one, one_mul]
theorem respects_quadratic_scaling.ad (K : Type) [Field K] [CharZero K] (p : fixes_low_vectors β) (h : respects_quadratic_scaling ρ β a) : local_data_structure_p_adic_valuation_galois_2 ρ K (β.1.map Int.cast) (a.map Int.cast) :=
  ⟨(span_membership_in_submodule K).1 β.2, (good_element_iff_fixed_by_low K).1 p, ext_galois_basis K fun i => by
    have := congrArg (·.map (Rat.castHom K)) (h (Pi.single i 1))
    simp only [Matrix.map_mul] at this
    rw [show (Pi.single i 1 : vec_2 n K) = bounded_of_le K (Pi.single i 1) from funext fun j => by by_cases e : j = i <;> simp [bounded_of_le, e],
      ← matrix_vector_cast_commutes, rho_map_rat_cast_eq, rho_map_rat_cast_eq, show β.1.map (Int.cast : ℤ → K) = (omega_is_good β.1).map (Rat.castHom K) by ext; simp [omega_is_good]]
    exact this⟩
theorem exists_unit_element_parabolic_symplectic_integer_matrix (Q : rho_structure 𝔲 D ρ) (p : fixes_low_vectors β) (p' : fixes_low_vectors β⁻¹) : ∃ a, respects_quadratic_scaling ρ β a := by
  have s : (omega_is_good (β⁻¹).1)ᵀ * J _ ℚ * omega_is_good (β⁻¹).1 = J _ ℚ := SymplecticGroup.mem_iff'.1 ((span_membership_in_submodule ℚ).1 (β⁻¹).2)
  have s1 : J _ ℚ * omega_is_good β.1 = (omega_is_good (β⁻¹).1)ᵀ * J _ ℚ := by rw [← s, mul_assoc, (inv_apply_2 β).2, mul_one, s]
  have s2 : (omega_is_good β.1)ᵀ * J _ ℚ = J _ ℚ * omega_is_good (β⁻¹).1 := by
    have := congrArg transpose s1
    rwa [transpose_mul, transpose_mul, transpose_transpose, J_transpose, mul_neg, neg_mul, neg_inj] at this
  have : ∀ i, ∃ b, ρ (cast_vec_int_to_rat b) = omega_is_good β.1 * ρ (Pi.single i 1) * omega_is_good (β⁻¹).1 := fun i => by
    obtain ⟨B, eB⟩ := (Q.int (Pi.single i 1)).1 ⟨Pi.single i 1, funext fun j => by by_cases e : j = i <;> simp [cast_vec_int_to_rat, e]⟩
    obtain ⟨u, c, v⟩ := (Q.height_range_card _).2 ⟨Pi.single i 1, rfl⟩
    obtain ⟨x, e⟩ := (Q.height_range_card (omega_is_good β.1 * ρ (Pi.single i 1) * omega_is_good (β⁻¹).1)).1 ⟨by
      rw [anti_commutes_with_J, transpose_mul, transpose_mul, mul_assoc, mul_assoc, s2, ← mul_assoc (J _ ℚ), ← mul_assoc (J _ ℚ), s1,
        ← mul_assoc _ (J _ ℚ), mul_assoc _ (J _ ℚ) (ρ _), mul_assoc _ (J _ ℚ * _), ← mul_add, ← add_mul, u, zero_mul, mul_zero], c, fun j => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, show omega_is_good (β⁻¹).1 *ᵥ _ = _ from (good_element_iff_fixed_by_low ℚ).1 p' j, v, mulVec_smul,
        show omega_is_good β.1 *ᵥ _ = _ from (good_element_iff_fixed_by_low ℚ).1 p j]⟩
    obtain ⟨b, rfl⟩ := (Q.int x).2 ⟨β.1 * B * (β⁻¹).1, by rw [e, eB, int_to_rat_mul, int_to_rat_mul]⟩
    exact ⟨b, e⟩
  choose b hb using this
  refine ⟨(of b)ᵀ, ext_galois_basis ℚ fun i => ?_⟩
  rw [mulVec_single_one]
  change ρ (cast_vec_int_to_rat (b i)) * _ = _
  rw [hb, mul_assoc, (inv_apply_2 β).2, mul_one]
theorem exists_unit_witness (M2 : symplectic_embedding_axioms) (Q : rho_structure 𝔲 D ρ) (β : multiplicative_submultiplicative (g + r)) (p : fixes_low_vectors β) : ∃ γ : gl_int n, respects_quadratic_scaling ρ β γ.1 := by
  obtain ⟨G, hG⟩ := (M2 g r).2.1
  have p' := (hG _).1 (G.inv_mem ((hG β).2 p))
  obtain ⟨a, h⟩ := exists_unit_element_parabolic_symplectic_integer_matrix Q p p'
  obtain ⟨a', h'⟩ := exists_unit_element_parabolic_symplectic_integer_matrix Q p' (by rwa [inv_inv])
  have e : a * a' = 1 := Matrix.map_injective (Int.cast_injective (α := ℚ)) (fin4_to_finsupp fun x => by
    have := h.mul h'
    rw [mul_inv_cancel, is_unit_iff_mul_vmap_eq_id] at this
    simpa using Q.inj (this x))
  exact ⟨⟨a, a', e, mul_eq_one_comm.1 e⟩, h⟩
theorem exists_unit_from_lattice_data (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (M : seminorm_axioms) (M2 : symplectic_embedding_axioms) (valuation_integral_closure_convergence : complex_conjugation_axioms) (Q : rho_structure 𝔲 D ρ) {μ₀} (pt : ∀ μ, μ ∈ affine_set D μ₀ ↔ ∃ T, shift_le_x ρ T μ)
    {δ : gl_int n} (h : preserves_structure D μ₀ (gl_int_to_matrix_R ℝ δ)) {z} (hz : gl_int_to_matrix_R ℚ δ *ᵥ D.w = D.w + (2 : ℚ) • cast_vec_int_to_rat z) : ∃ β, fixes_low_vectors β ∧ respects_quadratic_scaling ρ β δ.1 := by
  obtain ⟨l, hl⟩ := ρ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Q.inj)
  obtain ⟨φ, e⟩ : ∃ φ : matrix_over (g + r) ℚ →ₗ[ℚ] matrix_over (g + r) ℚ, ∀ x, φ (ρ x) = ρ (gl_int_to_matrix_R ℚ δ *ᵥ x) :=
    ⟨ρ ∘ₗ (gl_int_to_matrix_R ℚ δ).mulVecLin ∘ₗ l, fun x => congrArg (fun y => ρ (gl_int_to_matrix_R ℚ δ *ᵥ y)) (LinearMap.congr_fun hl x)⟩
  have pr : ∀ x, is_block_upper_triangular (ρ x) := fun x => (Q.height_range_card _).2 ⟨x, rfl⟩
  have inv_gamma_mul_eq_one : (2 * I : ℂ) ≠ 0 := by simp
  refine (conj l1 choice_q_H_pi_bound M M2 valuation_integral_closure_convergence (φ := φ) ⟨fun A s => ?_, fun A B s s' => ?_, fun A s => ?_, fun S q => ?fx⟩ (fun A s z => ?_) (fun A s z => ?_)
    ⟨-ρ (cast_vec_int_to_rat z), (integer_matrix_iff_coe.2 ((Q.int _).1 ⟨z, rfl⟩)).neg_2, by
      rw [← neg_neg (central_element g r), ← Q.w, map_neg, e, hz, map_add, map_smul, neg_add, smul_neg]⟩
    fun T t A s c => ?_).imp fun β q => ⟨q.1, fun x => (congrArg (· * _) (e x).symm).trans (q.2 _ (pr x))⟩
  case fx =>
    obtain ⟨x, ex⟩ := (Q.height_range_card _).1 (P M 0 0 Q_times_opaque_zero_le_J q)
    have : ad D.L ℚ D.w *ᵥ x = (2 : ℚ) • x := Q.inj (by
      rw [Q.commutator_x, Q.w, map_smul, ex, neg_mul, mul_neg, neg_sub_neg, central_element, k_leq_R_bound M Q_times_opaque_zero_le_J, smul M]; simp [commutator_zero_right])
    rw [← ex, e, int_to_complex_vec ℝ ((matrix_vector_cast_commutes ℝ _ x).trans (h.2.2.1 _ (show ad D.L ℝ _ *ᵥ _ = _ by
      rw [← scalar_extension_ad_compat, this]; ext; simp [bounded_of_le])))]
  all_goals obtain ⟨x, rfl⟩ := (Q.height_range_card _).1 s
  · exact e x ▸ pr _
  · obtain ⟨y, rfl⟩ := (Q.height_range_card _).1 s'
    rw [← Q.commutator_x, e, e, e, ← Q.commutator_x]
    refine congrArg ρ (int_to_complex_vec ℝ ?_)
    rw [matrix_vector_cast_commutes, scalar_extension_ad_compat, scalar_extension_ad_compat, matrix_vector_cast_commutes, matrix_vector_cast_commutes, mulVec_mulVec, h.2.1, mulVec_mulVec]
  · exact ⟨_, pr (gl_int_to_matrix_R ℚ δ⁻¹ *ᵥ x), by rw [e, mulVec_mulVec, (gl_int_to_matrix_R_inv δ).1, one_mulVec]⟩
  · rw [← one_mulVec x, ← (gl_int_to_matrix_R_inv δ).2, ← mulVec_mulVec, Q.inj ((e x).symm.trans (z.trans (map_zero _).symm)), mulVec_zero, map_zero]
  · obtain ⟨b, rfl⟩ := (Q.int x).2 (integer_matrix_iff_coe.1 z)
    exact e _ ▸ integer_matrix_iff_coe.2 ((Q.int _).1 ⟨_, (dual_map_int_mul_compat _ b).symm⟩)
  · obtain ⟨T', t', c'⟩ := (pt _).1 (h.2.2.2.le ⟨(2 * I : ℂ)⁻¹ • bounded_of_le ℂ x, (pt _).2 ⟨T, t, by
      rw [map_smul, smul_inv_smul₀ inv_gamma_mul_eq_one, rho_map_rat_cast_eq]; exact c⟩, rfl⟩)
    refine ⟨T', t', ?_⟩
    beta_reduce at c'
    rw [c', e, mulVec_smul, map_smul, smul_inv_smul₀ inv_gamma_mul_eq_one, show (gl_int_to_matrix_R ℝ δ).map ofReal = δ.1.map Int.cast by ext; simp, ← matrix_vector_cast_commutes, rho_map_rat_cast_eq]
    rfl

theorem main_result_parabolic_symplectic_integer_matrix (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (M : seminorm_axioms) (M2 : symplectic_embedding_axioms) (valuation_integral_closure_convergence : complex_conjugation_axioms) (special_mu_set : hodge_locus_property) (opaque_triple_implication : real_periodicity_property) : degree_bound_or_galois := by
  rintro n g r 𝔲 D ρ T₀ μ₀ Q h₀ Λ hΛ ⟨G, hG⟩
  choose! A hA using exists_unit_witness M2 Q
  obtain ⟨w, embed_torsion⟩ := (Q.int D.w).2 (integer_matrix_iff_coe.1 (Q.w ▸ (integrality_of_scaled_vector (one_mem _) ev_z_eval_one).neg_2))
  let t := fun k : Fin n → ZMod 2 => Classical.epsilon fun γ : gl_int n => γ ∈ S.over_element_in_subring D μ₀ ∧ (fun i => ((γ.1 *ᵥ w) i : ZMod 2)) = k
  refine ⟨⟨⟨⟨{γ | ∃ β ∈ Λ, respects_quadratic_scaling ρ β γ.1}, fun ⟨β, b, h⟩ ⟨β', b', h'⟩ => ⟨_, Λ.mul_mem b b', h.mul h'⟩⟩,
    1, Λ.one_mem, is_unit_iff_mul_vmap_eq_id.2 fun x => by simp⟩, fun ⟨β, b, h⟩ => ⟨_, Λ.inv_mem b, h.action_preserves_membership⟩⟩,
    ⟨fun γ ⟨β, b, h⟩ => (opaque_triple_implication n g r 𝔲 D ρ T₀ μ₀ Q h₀).1 _ _ (h.ad ℝ (hΛ β b)), Set.image2 (fun k β => t k * A β) Set.univ G,
      Set.finite_univ.image2 _ G.finite_toSet, fun γ h => ?_⟩,
    fun γ ⟨β, b, h⟩ => ⟨β, b, h.ad ℚ (hΛ β b)⟩, fun β b => ⟨A β, ⟨β, b, hA β (hΛ β b)⟩, (hA β (hΛ β b)).ad ℚ (hΛ β b)⟩⟩
  obtain ⟨k, h1, h2⟩ : ∃ k, t k ∈ S.over_element_in_subring D μ₀ ∧ (fun i => (((t k).1 *ᵥ w) i : ZMod 2)) = fun i => ((γ.1 *ᵥ w) i : ZMod 2) :=
    ⟨_, Classical.epsilon_spec (p := fun γ' : gl_int n => γ' ∈ S.over_element_in_subring D μ₀ ∧ (fun i => ((γ'.1 *ᵥ w) i : ZMod 2)) = _) ⟨γ, h, rfl⟩⟩
  choose z hz using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 (congrFun h2 i)
  have e : gl_int_to_matrix_R ℚ γ *ᵥ cast_vec_int_to_rat w = gl_int_to_matrix_R ℚ (t k) *ᵥ cast_vec_int_to_rat w + (2 : ℚ) • cast_vec_int_to_rat z := by
    rw [← dual_map_int_mul_compat, ← dual_map_int_mul_compat]
    funext i
    simp only [cast_vec_int_to_rat, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact_mod_cast eq_add_of_sub_eq' (hz i)
  obtain ⟨β, p, q⟩ := exists_unit_from_lattice_data l1 choice_q_H_pi_bound M M2 valuation_integral_closure_convergence Q (special_mu_set n g r 𝔲 D ρ T₀ μ₀ Q h₀).2 ((S.over_element_in_subring D μ₀).mul_mem ((S.over_element_in_subring D μ₀).inv_mem h1) h)
    (z := ((t k)⁻¹).1 *ᵥ z) (by
      rw [embed_torsion, gl_int_to_matrix_R_mul, ← mulVec_mulVec, e, mulVec_add, mulVec_mulVec, (gl_int_to_matrix_R_inv _).2, one_mulVec, mulVec_smul, dual_map_int_mul_compat])
  obtain ⟨β', b, p', m⟩ := hG β p
  refine ⟨_, ⟨k, trivial, β', b, rfl⟩, _, m, ?_⟩
  rw [_root_.mul_inv_rev, mul_assoc]
  exact (hA β' p').action_preserves_membership.mul q
theorem arithmetic_condition_from_level_orbit_closure_and_subspace_codimension (a : main_hypotheses_bundle_automorphic_transfer_framework_3) : hodge_locus_property → real_periodicity_property → degree_bound_or_galois := main_result_parabolic_symplectic_integer_matrix a.G.f.complexification_tensor_lift a.G.f.gram_det_bounds a.l.seminorm_axioms_2 a.l.symplectic_embedding_axioms_2 a.l.complex_conjugation_axioms_2
end automorphic_transfer_framework.analytic_matrix_symplectic.is_compatible_galois_descent_and_valuation_bounds
