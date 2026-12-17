import Proofs.antisymmetric_lie_algebra

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
open Matrix automorphic_forms_lie_algebra.B
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct multiplicative_submultiplicative anti_commutes_with_J symm_implies cast_to_complex omega_is_good toR approx_mod_integer inverse_sq_list symplectic_action_axiom analytic_coordinate_subalgebra)
variable {g n : ℕ}
section
variable {R : Type} [Field R] [CharZero R]
omit [CharZero R] in
def ev (x : fin_g_coproduct g → R) : matrix_over g R →ₗ[R] fin_g_coproduct g → R := ⟨⟨fun A => A *ᵥ x, fun A B => add_mulVec A B x⟩, fun c A => smul_mulVec c A x⟩

theorem commutation_relation_mapped (φ : matrix_over g R →ₗ[R] matrix_over g R) (h1 : ∀ A, anti_commutes_with_J A → anti_commutes_with_J (φ A))
    (h2 : ∀ A B, anti_commutes_with_J A → anti_commutes_with_J B → φ (A * B - B * A) = φ A * φ B - φ B * φ A) {e f w : fin_g_coproduct g → R} {c : R} (eval_shifted : alternating_bilinear_form_siegel_parabolic_covering e f = 1)
    (c0 : c ≠ 0) (w_is_grade_zero : w ≠ 0) (hw : φ (e_is_idempotent e e) = c • e_is_idempotent w w) : ∃ β : matrix_over g R, (∀ A, anti_commutes_with_J A → φ A * β = β * A) ∧
      (∀ u, φ (e_is_idempotent u u) = c • e_is_idempotent (β *ᵥ u) (β *ᵥ u)) ∧ ∀ u v, c * alternating_bilinear_form_siegel_parabolic_covering (β *ᵥ u) (β *ᵥ v) = alternating_bilinear_form_siegel_parabolic_covering u v := by
  have algebraic_extension_formally_etale : alternating_bilinear_form_siegel_parabolic_covering f e = -1 := by rw [bilin_form_antisymmetric, eval_shifted]
  have twist_unit : ∀ r, c • e_is_idempotent r w = 0 → r = 0 := fun r h => pairing_left_cancel w_is_grade_zero ((smul_eq_zero.1 h).resolve_left c0)
  have kappa_injective : ∀ A, anti_commutes_with_J A → φ (e_is_idempotent (A *ᵥ e) e) = c • e_is_idempotent (φ A *ᵥ w) w := fun A a => by
    have := h2 A _ a (antisym_outer_product_is_antisymmetric e e)
    rw [antisym_outer_product_commutator a, hw, mul_smul_comm, smul_mul_assoc, ← smul_sub, antisym_outer_product_commutator (h1 A a), antisym_outer_product_symm e, antisym_outer_product_symm w, map_add] at this
    linear_combination (norm := module) (2 : R)⁻¹ • this
  have trace_zero_sl2_subalgebra : ∀ v, ∃ A, anti_commutes_with_J A ∧ A *ᵥ e = v := fun v => ⟨-e_is_idempotent v f - (alternating_bilinear_form_siegel_parabolic_covering v e / 2) • e_is_idempotent f f,
    (antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g R).sub_mem ((antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g R).neg_mem (antisym_outer_product_is_antisymmetric v f)) ((antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g R).smul_mem _ (antisym_outer_product_is_antisymmetric f f)), by
      rw [sub_mulVec, neg_mulVec, smul_mulVec, antisym_outer_product_mulVec, antisym_outer_product_mulVec, algebraic_extension_formally_etale]; module⟩
  obtain ⟨σ, hσ⟩ := (ev e ∘ₗ (antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g R).subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun v => let ⟨A, a, q⟩ := trace_zero_sl2_subalgebra v; ⟨⟨A, a⟩, q⟩)
  obtain ⟨β, K⟩ : ∃ β : matrix_over g R, ∀ A, anti_commutes_with_J A → φ A *ᵥ w = β *ᵥ A *ᵥ e :=
    ⟨LinearMap.toMatrix' (ev w ∘ₗ φ ∘ₗ (antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g R).subtype ∘ₗ σ), fun A a => by
      rw [← toLin'_apply (LinearMap.toMatrix' _), toLin'_toMatrix']
      have := kappa_injective _ ((antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g R).sub_mem a (σ (A *ᵥ e)).2)
      rw [sub_mulVec, show (σ (A *ᵥ e)).1 *ᵥ e = A *ᵥ e from LinearMap.congr_fun hσ _, antisym_outer_product_sub_left, sub_self, map_zero, map_sub,
        sub_mulVec] at this
      exact sub_eq_zero.1 (twist_unit _ this.symm)⟩
  have S1 : ∀ v, φ (e_is_idempotent v e) = c • e_is_idempotent (β *ᵥ v) w := fun v => by
    obtain ⟨A, a, rfl⟩ := trace_zero_sl2_subalgebra v
    rw [kappa_injective A a, K A a]
  have be : β *ᵥ e = w := sub_eq_zero.1 (twist_unit _ (by rw [antisym_outer_product_sub_left, smul_sub, ← S1, hw, sub_self]))
  obtain ⟨d, hd⟩ : ∃ d : matrix_over g R → (fin_g_coproduct g → R) → fin_g_coproduct g → R, ∀ A v, d A v = φ A *ᵥ β *ᵥ v - β *ᵥ A *ᵥ v := ⟨_, fun _ _ => rfl⟩
  have extended_structure_polynomial_ring_hom_triangulation : ∀ A, anti_commutes_with_J A → ∀ v, φ (e_is_idempotent (A *ᵥ e) v) = c • e_is_idempotent (β *ᵥ A *ᵥ e) (β *ᵥ v) + c • e_is_idempotent (d A v) w := fun A a v => by
    have := h2 A _ a (antisym_outer_product_is_antisymmetric v e)
    rw [antisym_outer_product_commutator a, map_add, S1, S1, mul_smul_comm, smul_mul_assoc, ← smul_sub, antisym_outer_product_commutator (h1 A a), K A a, antisym_outer_product_symm v,
      antisym_outer_product_symm (β *ᵥ v)] at this
    rw [hd, antisym_outer_product_sub_left]
    linear_combination (norm := module) this
  have a : ∀ A t, anti_commutes_with_J A → A *ᵥ e = t • e → ∀ v, d A v = 0 := fun A (t : R) a q v => twist_unit _ (by
    have := extended_structure_polynomial_ring_hom_triangulation A a v
    rw [q, mulVec_smul, antisym_outer_product_smul_left, antisym_outer_product_smul_left, map_smul, antisym_outer_product_symm e, S1, be, antisym_outer_product_symm w] at this
    linear_combination (norm := module) -this)
  have b : ∀ A, anti_commutes_with_J A → φ A *ᵥ β *ᵥ e = β *ᵥ A *ᵥ e := fun A a => by rw [be, K A a]
  have he : ∀ x, e_is_idempotent x e *ᵥ e = alternating_bilinear_form_siegel_parabolic_covering x e • e := fun x => by rw [antisym_outer_product_mulVec, bilinear_form_self_zero_bilinear_form_shift_operator, zero_smul, zero_add]
  have st : ∀ x F B v, anti_commutes_with_J F → F *ᵥ e = x → anti_commutes_with_J B →
      φ (e_is_idempotent x e) *ᵥ d B v = alternating_bilinear_form_siegel_parabolic_covering e (B *ᵥ e) • d F v + alternating_bilinear_form_siegel_parabolic_covering e v • d B x + alternating_bilinear_form_siegel_parabolic_covering e x • d B v := fun x F B v p q r => by
    have aH : ∀ v, φ (e_is_idempotent x e) *ᵥ β *ᵥ v = β *ᵥ e_is_idempotent x e *ᵥ v := fun v => sub_eq_zero.1 (hd _ v ▸ a _ _ (antisym_outer_product_is_antisymmetric x e) (he x) v)
    have := a (e_is_idempotent x e * B - B * e_is_idempotent x e + alternating_bilinear_form_siegel_parabolic_covering x e • B - alternating_bilinear_form_siegel_parabolic_covering e (B *ᵥ e) • F) (alternating_bilinear_form_siegel_parabolic_covering x (B *ᵥ e)) ((antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g R).sub_mem
      ((antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g R).add_mem (commutator_of_antisymmetric (antisym_outer_product_is_antisymmetric x e) r) ((antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g R).smul_mem _ r)) ((antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g R).smul_mem _ p)) (by
        rw [sub_mulVec, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, he, q, antisym_outer_product_mulVec,
          mulVec_smul]
        module) v
    rw [hd, map_sub, map_add, map_smul, map_smul, h2 _ _ (antisym_outer_product_is_antisymmetric x e) r] at this
    simp only [hd, sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_add, mulVec_smul, aH, antisym_outer_product_mulVec,
      b B r, bilin_form_antisymmetric x e] at this ⊢
    linear_combination (norm := module) this
  have matrix_to_complex : ∀ x, c * alternating_bilinear_form_siegel_parabolic_covering (β *ᵥ x) w = alternating_bilinear_form_siegel_parabolic_covering x e := fun x => smul_left_injective R w_is_grade_zero (by
    have := K _ (antisym_outer_product_is_antisymmetric x e)
    rwa [he, mulVec_smul, be, S1, smul_mulVec, antisym_outer_product_mulVec, bilinear_form_self_zero_bilinear_form_shift_operator, zero_smul, zero_add, smul_smul] at this)
  have n0 : ∀ B v, anti_commutes_with_J B → alternating_bilinear_form_siegel_parabolic_covering w (d B v) = 0 := fun B v r => by
    obtain ⟨F, p, q⟩ := trace_zero_sl2_subalgebra e
    have := st e F B v p q r
    rw [a F 1 p (by rw [q, one_smul]), hd B e, b B r, sub_self, bilinear_form_self_zero_bilinear_form_shift_operator, hw, smul_mulVec, antisym_outer_product_mulVec, ← two_smul R, smul_zero, smul_zero,
      zero_smul, add_zero, add_zero] at this
    simpa [c0, w_is_grade_zero] using this
  have kill : ∀ z (k : ℕ), alternating_bilinear_form_siegel_parabolic_covering w z = 0 → φ (e_is_idempotent f e) *ᵥ z = (k + 1 : R) • z → z = 0 := fun z k p q => by
    rw [S1, smul_mulVec, antisym_outer_product_mulVec, p, zero_smul, zero_add] at q
    have := congrArg (alternating_bilinear_form_siegel_parabolic_covering (β *ᵥ f)) q
    rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_left_comm, matrix_to_complex, algebraic_extension_formally_etale] at this
    have t : alternating_bilinear_form_siegel_parabolic_covering (β *ᵥ f) z = 0 := (mul_eq_zero.1 (by linear_combination -this : (k + 2 : R) * alternating_bilinear_form_siegel_parabolic_covering (β *ᵥ f) z = 0)).resolve_left
      (by exact_mod_cast (k + 1).succ_ne_zero)
    rw [t, zero_smul, smul_zero] at q
    exact (smul_eq_zero.1 q.symm).resolve_left (by exact_mod_cast k.succ_ne_zero)
  obtain ⟨F, p, q⟩ := trace_zero_sl2_subalgebra f
  have d1 : d F f = 0 := kill _ 2 (n0 _ _ p) (by rw [st f F F f p q p, q, eval_shifted]; module)
  have d2 : ∀ v, d F v = 0 := fun v => kill _ 1 (n0 _ _ p) (by rw [st f F F v p q p, q, eval_shifted, d1]; module)
  have d3 : ∀ B, anti_commutes_with_J B → d B f = 0 := fun B r => kill _ 1 (n0 _ _ r) (by rw [st f F B f p q r, eval_shifted, d1]; module)
  have D4_vec_mul_injective : ∀ B, anti_commutes_with_J B → ∀ v, d B v = 0 := fun B r v => kill _ 0 (n0 _ _ r) (by rw [st f F B v p q r, eval_shifted, d2, d3 B r]; module)
  refine ⟨β, fun A a => fin4_to_finsupp fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← hd, D4_vec_mul_injective A a], fun u => ?_,
    fun u v => smul_left_injective R w_is_grade_zero ?_⟩
  · obtain ⟨A, a, q⟩ := trace_zero_sl2_subalgebra u
    have := extended_structure_polynomial_ring_hom_triangulation A a u
    rwa [D4_vec_mul_injective A a, q, ← zero_smul R w, antisym_outer_product_smul_left, zero_smul, smul_zero, add_zero] at this
  · have := D4_vec_mul_injective _ (antisym_outer_product_is_antisymmetric u e) v
    rw [hd, S1, smul_mulVec, antisym_outer_product_mulVec, antisym_outer_product_mulVec, mulVec_add, mulVec_smul, mulVec_smul, be, bilin_form_antisymmetric w, bilin_form_antisymmetric e, ← matrix_to_complex v] at this
    linear_combination (norm := module) this
end

def rational_pauli_element (Y : matrix_over g ℚ) : Prop := anti_commutes_with_J Y ∧ ∃ τ ∈ symm_implies g, cast_to_complex τ = toR Y
theorem toR_preserves_matrix_mul (A B : matrix_over g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem toR_map_jordan_block : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by ext (i | i) (j | j) <;> simp [toR, J, one_apply, apply_ite Rat.cast]
theorem rational_pauli_element.bound_witness (l1 : inverse_sq_list) {Y : matrix_over g ℚ} (h : rational_pauli_element Y) : Y * Y = -1 ∧ ∀ u, alternating_bilinear_form_siegel_parabolic_covering u (Y *ᵥ u) ≤ 0 := by
  obtain ⟨-, τ, t, e⟩ := h
  obtain ⟨a, -, p, -⟩ := (l1 g).1 τ t
  refine ⟨rat_coord_map_injective (by rw [toR_preserves_matrix_mul, ← e, a]; exact ((map_neg (Rat.castHom ℝ).mapMatrix 1).trans (by rw [map_one])).symm),
    fun u => ?_⟩
  have := p.posSemidef.dotProduct_mulVec_nonneg fun i => (u i : ℝ)
  rw [star_trivial, matrix_quadratic_form_bounds.neg_j_times_tau, e, ← toR_map_jordan_block, ← toR_preserves_matrix_mul, neg_mulVec, dotProduct_neg, neg_nonneg] at this
  rw [bilin_form_eq_matvec, mulVec_mulVec]
  simp only [dotProduct, mulVec, toR, map_apply] at this ⊢
  exact_mod_cast this
theorem pos_sqrt_matrix (choice_q_H_pi_bound : symplectic_action_axiom) (e : fin_g_coproduct g → ℚ) (t : ℚ) : rational_pauli_element (J (Fin g) ℚ + t • (e_is_idempotent e e * J (Fin g) ℚ - J (Fin g) ℚ * e_is_idempotent e e) +
    (t ^ 2 * (2 * e ⬝ᵥ e)) • e_is_idempotent e e) := by
  refine ⟨(antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g ℚ).add_mem ((antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g ℚ).add_mem J_antisymmetry ((antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g ℚ).smul_mem _ (commutator_of_antisymmetric (antisym_outer_product_is_antisymmetric e e) J_antisymmetry)))
    ((antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g ℚ).smul_mem _ (antisym_outer_product_is_antisymmetric e e)), ?_⟩
  obtain ⟨τ, t0, c⟩ := automorphic_forms_lie_algebra.commutator_triple_identities.exponential_of_single_element (J_squared (Fin g) ℝ) (by rw [J_squared, neg_neg]; exact PosDef.one)
  have x0 : t • e_is_idempotent e e * t • e_is_idempotent e e = 0 := by
    have := antisym_outer_product_conjugation e 1
    rw [mul_one, one_mulVec, bilinear_form_self_zero_bilinear_form_shift_operator, mul_zero, zero_smul] at this
    rw [smul_mul_smul_comm, this, smul_zero]
  have s : anti_commutes_with_J (t • e_is_idempotent e e) := (antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g ℚ).smul_mem _ (antisym_outer_product_is_antisymmetric e e)
  obtain ⟨m, q, -⟩ := ((choice_q_H_pi_bound g).2.2.2 (1 + t • e_is_idempotent e e) (SymplecticGroup.mem_iff'.2 (by
    unfold anti_commutes_with_J at s
    rw [transpose_add, transpose_one]
    generalize t • e_is_idempotent e e = x at *
    linear_combination (norm := noncomm_ring) s + s * x - J (Fin g) ℚ * x0))).2 τ t0
  refine ⟨_, m, ?_⟩
  rw [q, c, inv_eq_right_inv (B := toR (1 - t • e_is_idempotent e e)) (by
    rw [← toR_preserves_matrix_mul, show (1 + t • e_is_idempotent e e) * (1 - t • e_is_idempotent e e) = 1 by
      generalize t • e_is_idempotent e e = x at *
      linear_combination (norm := noncomm_ring) -x0]
    exact map_one (Rat.castHom ℝ).mapMatrix), ← toR_map_jordan_block, ← toR_preserves_matrix_mul, ← toR_preserves_matrix_mul]
  congr 1
  simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, antisym_outer_product_conjugation, bilin_form_J_negation]
  module
theorem integral_of_linear_times_indicator {q : ℚ} {m : ℤ} (h : q * q = m) : ∃ k : ℤ, q = k := by
  have := Rat.mul_self_den q
  rw [h, Rat.den_intCast] at this
  exact ⟨q.num, (Rat.coe_int_num_of_den_eq_one (Nat.eq_one_of_mul_eq_one_left this.symm)).symm⟩
theorem algebraic_fixed_point {κ : Type} [Fintype κ] (x : κ → ℚ) : ∃ m y : κ → ℤ, ∀ a, x a = (∑ b, x b * m b) * y a := by
  classical
  obtain ⟨⟨d, d0⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose B hB using h
  obtain ⟨m, hm⟩ := Finset.gcd_eq_sum_mul Finset.univ B
  choose y hy using fun a => Finset.gcd_dvd (f := B) (Finset.mem_univ a)
  have e : ∀ a, (d : ℚ) * x a = B a := fun a => (zsmul_eq_mul _ _).symm.trans (hB a).symm
  refine ⟨m, y, fun a => mul_left_cancel₀ (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d0) : (d : ℚ) ≠ 0) ?_⟩
  rw [e, ← mul_assoc, Finset.mul_sum, hy a, hm]
  simp only [← mul_assoc, e]
  push_cast
  rfl

theorem ad_surjective (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (φ : matrix_over g ℚ →ₗ[ℚ] matrix_over g ℚ) (h1 : ∀ A, anti_commutes_with_J A → anti_commutes_with_J (φ A))
    (h2 : ∀ A B, anti_commutes_with_J A → anti_commutes_with_J B → φ (A * B - B * A) = φ A * φ B - φ B * φ A) (h3 : ∀ B, anti_commutes_with_J B → ∃ A, anti_commutes_with_J A ∧ φ A = B)
    (h4 : ∀ A, anti_commutes_with_J A → φ A = 0 → A = 0) (h5 : ∀ Y, rational_pauli_element Y → rational_pauli_element (φ Y)) (reduction_coordinate_height_dichotomy : ∀ A, anti_commutes_with_J A → ∃ B, φ (omega_is_good A) = omega_is_good B) :
    ∃ β : multiplicative_submultiplicative g, ∀ A, anti_commutes_with_J A → φ A * omega_is_good β.1 = omega_is_good β.1 * A := by
  rcases isEmpty_or_nonempty (fin_g_coproduct g) with z | ⟨⟨i⟩⟩
  · exact ⟨1, fun _ _ => Matrix.ext fun i => z.elim i⟩
  obtain ⟨e, exp_decay_factor⟩ : ∃ e : fin_g_coproduct g → ℚ, e ⬝ᵥ e = 1 := ⟨Pi.single i 1, by simp⟩
  have e0 : e ≠ 0 := fun z => by simp [z] at exp_decay_factor
  obtain ⟨f, eval_shifted⟩ := pairing_nonzero_has_inverse e0
  have c0_prime_bound : φ (e_is_idempotent e e) * φ (e_is_idempotent e e) = 0 := by
    have k := fun t => ((h5 _ (pos_sqrt_matrix choice_q_H_pi_bound e t)).bound_witness l1).1
    simp only [exp_decay_factor, map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm] at k
    linear_combination (norm := module) (96 : ℚ)⁻¹ • (k 2 - (4 : ℚ) • k 1 + (6 : ℚ) • k 0 - (4 : ℚ) • k (-1) + k (-2))
  obtain ⟨u, w_is_grade_zero⟩ : ∃ u, φ (e_is_idempotent e e) *ᵥ u ≠ 0 := by_contra fun z => e0 (pairing_left_cancel e0 (h4 _ (antisym_outer_product_is_antisymmetric e e) (fin4_to_finsupp fun u => by
    rw [zero_mulVec]; exact by_contra fun y => z ⟨u, y⟩)))
  obtain ⟨c, c0, hw⟩ : ∃ c : ℚ, c ≠ 0 ∧ φ (e_is_idempotent e e) = c • e_is_idempotent (φ (e_is_idempotent e e) *ᵥ u) (φ (e_is_idempotent e e) *ᵥ u) := by
    obtain ⟨A, a, q⟩ := h3 _ (antisym_outer_product_is_antisymmetric u u)
    have s := antisym_outer_product_is_antisymmetric e e
    have x0 := antisym_outer_product_conjugation e 1
    rw [mul_one, one_mulVec, bilinear_form_self_zero_bilinear_form_shift_operator, mul_zero, zero_smul] at x0
    have k := h2 _ _ s (commutator_of_antisymmetric s a)
    rw [show e_is_idempotent e e * (e_is_idempotent e e * A - A * e_is_idempotent e e) - (e_is_idempotent e e * A - A * e_is_idempotent e e) * e_is_idempotent e e = -(e_is_idempotent e e * A * e_is_idempotent e e + e_is_idempotent e e * A * e_is_idempotent e e) by
      linear_combination (norm := noncomm_ring) x0 * A + A * x0, antisym_outer_product_conjugation, h2 _ _ s a, q, antisym_outer_product_commutator (h1 _ s), antisym_outer_product_symm u, mul_add,
      add_mul, add_sub_add_comm, antisym_outer_product_commutator (h1 _ s), mulVec_mulVec, c0_prime_bound, zero_mulVec, ← zero_smul ℚ u, antisym_outer_product_smul_left, zero_smul, zero_add,
      map_neg, map_add, map_smul] at k
    have k' : e_is_idempotent (φ (e_is_idempotent e e) *ᵥ u) (φ (e_is_idempotent e e) *ᵥ u) = (-2 * alternating_bilinear_form_siegel_parabolic_covering e (A *ᵥ e)) • φ (e_is_idempotent e e) := by
      linear_combination (norm := module) -((2 : ℚ)⁻¹ • k)
    have p_adic_prime_nonzero : -2 * alternating_bilinear_form_siegel_parabolic_covering e (A *ᵥ e) ≠ 0 := fun z => w_is_grade_zero (pairing_left_cancel w_is_grade_zero (by rw [k', z, zero_smul]))
    exact ⟨_, inv_ne_zero p_adic_prime_nonzero, by rw [k', inv_smul_smul₀ p_adic_prime_nonzero]⟩
  obtain ⟨β, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := commutation_relation_mapped φ h1 h2 eval_shifted c0 w_is_grade_zero hw
  have cp : 0 < c := by
    have := ((h5 _ (pos_sqrt_matrix choice_q_H_pi_bound e 0)).bound_witness l1).2 (β *ᵥ e)
    have q := card_le_two_pow_T e (J (Fin g) ℚ *ᵥ e)
    rw [zero_smul, zero_pow two_ne_zero, zero_mul, zero_smul, add_zero, add_zero, mulVec_mulVec, bound_iterated _ J_antisymmetry, ← mulVec_mulVec] at this
    rw [bilin_form_J_negation, exp_decay_factor] at q
    by_contra z
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 z) this]
  have i_two_ge_one : ∀ a : fin_g_coproduct g × fin_g_coproduct g, ∃ m : ℤ, c * β a.1 a.2 * β a.1 a.2 = m := fun ⟨k, j⟩ => by
    have ring_int_embedding : omega_is_good (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [omega_is_good, J, one_apply]
    have s : e_is_idempotent (Pi.single j 1) (Pi.single j 1) = (2 : ℚ) • omega_is_good (single j j 1 * J (Fin g) ℤ) := by
      rw [matrix_quadratic_form_bounds.poly_q.int_to_rat_mul, ring_int_embedding, e_is_idempotent, ← two_smul ℚ, smul_mul_assoc]
      congr 2
      ext p q
      by_cases a : j = p <;> by_cases b : j = q <;> simp [omega_is_good, vecMulVec_apply, single_apply, Pi.single_apply, a, b, eq_comm]
    obtain ⟨B, hB⟩ := reduction_coordinate_height_dichotomy (single j j 1 * J (Fin g) ℤ) (good_theta_instance (by
      rw [← inv_smul_smul₀ (two_ne_zero (α := ℚ)) (omega_is_good _), ← s]; exact (antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g ℚ).smul_mem _ (antisym_outer_product_is_antisymmetric _ _)))
    have := congrArg (fun M => (M * J (Fin g) ℚ) k k) (k_leq_R_bound (Pi.single j 1))
    simp only [s, map_smul, hB] at this
    rw [e_is_idempotent, smul_mul_assoc, smul_mul_assoc, mul_assoc, J_squared, ← ring_int_embedding, ← matrix_quadratic_form_bounds.poly_q.int_to_rat_mul] at this
    refine ⟨-(B * J (Fin g) ℤ) k k, ?_⟩
    simp only [omega_is_good, mulVec_single_one, mul_neg, mul_one, Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply, vecMulVec_apply,
      map_apply, col_apply, smul_eq_mul] at this
    rw [Int.cast_neg]
    linear_combination this / 2
  choose m1 i_two_ge_one using i_two_ge_one
  choose double_poly_map inv_gamma_mul_eq_one using fun a a' : fin_g_coproduct g × fin_g_coproduct g => integral_of_linear_times_indicator (q := c * β a.1 a.2 * β a'.1 a'.2) (m := m1 a * m1 a') (by
    rw [Int.cast_mul, ← i_two_ge_one, ← i_two_ge_one]; ring)
  obtain ⟨m, y, hy⟩ := algebraic_fixed_point fun a : fin_g_coproduct g × fin_g_coproduct g => β a.1 a.2
  obtain ⟨k, hk⟩ : ∃ k : ℤ, c * ((∑ a : fin_g_coproduct g × fin_g_coproduct g, β a.1 a.2 * m a) * ∑ a : fin_g_coproduct g × fin_g_coproduct g, β a.1 a.2 * m a) = k :=
    ⟨∑ a, ∑ a', double_poly_map a a' * (m a * m a'), by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a' _ => by rw [← inv_gamma_mul_eq_one]; ring⟩
  generalize (∑ a : fin_g_coproduct g × fin_g_coproduct g, β a.1 a.2 * m a) = r at hy hk
  obtain rfl : β = r • omega_is_good (of fun p q => y (p, q)) := Matrix.ext fun p q => hy (p, q)
  generalize (of fun p q => y (p, q) : matrix_over g ℤ) = B at *
  have s : k • (Bᵀ * J (Fin g) ℤ * B) = J (Fin g) ℤ := intEmbed_injective (by
    have ring_int_embedding : omega_is_good (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [omega_is_good, J, one_apply]
    refine (map_zsmul (Int.castRingHom ℚ).mapMatrix _ _).trans ?_
    change k • omega_is_good _ = _
    rw [matrix_quadratic_form_bounds.poly_q.int_to_rat_mul, matrix_quadratic_form_bounds.poly_q.int_to_rat_mul, ring_int_embedding, ← Int.cast_smul_eq_zsmul ℚ, ← hk]
    refine matrix_bilinear_form_injective fun u v => ?_
    rw [← bilin_form_eq_matvec, ← card_le_two_pow_T, smul_mulVec, smul_mulVec, smul_mulVec, map_smul, map_smul, LinearMap.smul_apply, dotProduct_smul,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, show omega_is_good Bᵀ = (omega_is_good B)ᵀ from rfl, vecMul_transpose, bilin_form_eq_matvec]
    simp only [smul_eq_mul]
    ring)
  have matrix_right_inverse : k = 1 := Int.eq_one_of_dvd_one (by exact_mod_cast hk ▸ mul_nonneg cp.le (mul_self_nonneg r))
    ⟨-((Bᵀ * J (Fin g) ℤ * B) * J (Fin g) ℤ) i i, by
      have := congrArg (fun M => (M * J (Fin g) ℤ) i i) s
      simp only [smul_mul_assoc, J_squared, Matrix.smul_apply, Matrix.neg_apply, one_apply_eq, smul_eq_mul] at this
      rw [mul_neg, this, neg_neg]⟩
  rw [matrix_right_inverse, one_smul] at s
  refine ⟨⟨B, SymplecticGroup.mem_iff'.2 s⟩, fun A a => smul_right_injective _ (r := r) (fun z => by simp [z, matrix_right_inverse] at hk) ?_⟩
  simpa only [mul_smul_comm, smul_mul_assoc] using bound_iterated A a

theorem equivariant_map_commutes_projection (γ : gl_int n) (a : vec_2 n ℚ) : int_to_rat_coe (int_vec_to_rat γ *ᵥ a) = multiplicative_action_instance γ (int_to_rat_coe a) := funext fun i => by
  simp [int_to_rat_coe, int_vec_to_rat, multiplicative_action_instance, mulVec, dotProduct]
theorem main_structure_graded_algebra_evaluation_complex.gamma_in_level3_implies_L_property (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) {D : data_bundle_almost_complex_lattice_automorphic} {b : Fin D.n → matrix_over g ℤ} {π} (h : main_structure_graded_algebra_evaluation_complex D b π) {γ} (a : preserves_structure D.L D.y₀ γ) :
    ∃ β : multiplicative_submultiplicative g, ∀ x, threshold_count ℚ b (int_vec_to_rat γ *ᵥ x) * omega_is_good β.1 = omega_is_good β.1 * threshold_count ℚ b x := by
  obtain ⟨l, hl⟩ := (threshold_count ℚ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.coord_injective)
  obtain ⟨φ, e⟩ : ∃ φ : matrix_over g ℚ →ₗ[ℚ] matrix_over g ℚ, ∀ x, φ (threshold_count ℚ b x) = threshold_count ℚ b (gl_int_to_matrix_R ℚ γ *ᵥ x) :=
    ⟨threshold_count ℚ b ∘ₗ (gl_int_to_matrix_R ℚ γ).mulVecLin ∘ₗ l, fun x => congrArg (fun y => threshold_count ℚ b (gl_int_to_matrix_R ℚ γ *ᵥ y)) (LinearMap.congr_fun hl x)⟩
  refine (ad_surjective l1 choice_q_H_pi_bound φ (fun A s => ?_) (fun A B s s' => ?_) (fun A s => ?_) (fun A s z => ?_) (fun A ⟨s, τ, t, c⟩ => ?_)
    fun A s => ?_).imp fun β q x => (congrArg (· * _) (e x).symm).trans (q _ (h.coord_is_special x))
  rotate_right
  · obtain ⟨x, rfl⟩ := h.surjectivity_alpha A s
    exact ⟨threshold_count ℤ b (γ.1 *ᵥ x), by
      rw [coord_int_to_rat, coord_int_to_rat, e]; exact congrArg _ (funext fun i => ((Int.castRingHom ℚ).map_mulVec γ.1 x i).symm)⟩
  all_goals obtain ⟨x, rfl⟩ := h.coord_surjective_onto_special s
  · exact e x ▸ h.coord_is_special _
  · obtain ⟨y, rfl⟩ := h.coord_surjective_onto_special s'
    rw [← h.commutator_x, e, e, e, ← h.commutator_x, mulVec_mulVec, ad_int_equivariance a, mulVec_mulVec]
  · exact ⟨_, h.coord_is_special (gl_int_to_matrix_R ℚ γ⁻¹ *ᵥ x), by rw [e, mulVec_mulVec, (gl_int_to_matrix_R_inv γ).1, one_mulVec]⟩
  · rw [← one_mulVec x, ← (gl_int_to_matrix_R_inv γ).2, ← mulVec_mulVec, h.coord_injective ((e x).symm.trans (z.trans (map_zero _).symm)), mulVec_zero,
      map_zero]
  · obtain ⟨τ', t', c'⟩ := h.bij.2.2 (a.2.le ⟨_, h.bij.1 t, rfl⟩)
    rw [h.cast_to_complex τ t, coord_rat_to_real, ← map_smul] at c
    refine ⟨e x ▸ h.coord_is_special _, τ', t', ?_⟩
    rw [h.cast_to_complex τ' t', c', e, coord_rat_to_real, show int_to_rat_coe (gl_int_to_matrix_R ℚ γ *ᵥ x) = _ from equivariant_map_commutes_projection γ x, ← h.coord_injective c, multiplicative_action_instance, multiplicative_action_instance, mulVec_smul, map_smul]

theorem map_preserves_matrix (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) : nilpotent_exp_approximation := fun _ _ _ _ s _ a => by
  obtain ⟨b, rfl, h⟩ := good_config_implies_basis s
  exact h.gamma_in_level3_implies_L_property l1 choice_q_H_pi_bound a

end almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
