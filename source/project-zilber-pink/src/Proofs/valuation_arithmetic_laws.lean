import Proofs.derivations_char_p

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data Matrix Polynomial
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext

variable {T : structure_equiv_lift} {m m' : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p j l : ℕ} {κ κ' : Type} [Field κ] [Field κ'] {r : m.A V ⊤ →+* κ}
  {r' : m'.A V ⊤ →+* κ'} {y y' : κ}
theorem valuation_transfer_derivations_and_valuations {a : m.A V ⊤} (h : T.cyclic_vector_property_cartan_subalgebra_spectral j a.1) : hat_map_def r j (r a) := ⟨0, a, 1, (zero_add j).symm ▸ h, fun s x => by simp, by simp, by simp⟩
theorem val_mul_derivations_and_valuations (h : hat_map_def r j y) (h' : hat_map_def r l y') : hat_map_def r (j + l) (y * y') := by
  obtain ⟨⟨d, a, b, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩, d', a', b', bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := h, h'
  exact ⟨d + d', a * a', b * b', add_add_add_comm d j d' l ▸ mul_reverses_order a1 bound_iterated, mul_reverses_order a2 k_leq_R_bound, by simp [a3, card_le_two_pow_T], by
    rw [map_mul, map_mul, ← a_le_t_minus_invR_times_J_with_Q, ← block_matrix_assembly]; ring⟩
theorem val_add_derivations_and_valuations (h : hat_map_def r j y) (h' : hat_map_def r j y') : hat_map_def r j (y + y') := by
  obtain ⟨⟨d, a, b, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩, d', a', b', bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := h, h'
  exact ⟨d + d', a * b' + b * a', b * b', fun s x => by
    simp only [Subring.coe_add, Subring.coe_mul, map_add, map_mul, a1 s x, a2 s x, bound_iterated s x, k_leq_R_bound s x]; ring, mul_reverses_order a2 k_leq_R_bound,
    by simp [a3, card_le_two_pow_T], by simp only [map_add, map_mul, ← a_le_t_minus_invR_times_J_with_Q, ← block_matrix_assembly]; ring⟩
theorem val_zero_derivations_and_valuations (n : ℤ) : hat_map_def r 0 n := map_intCast r n ▸ valuation_transfer_derivations_and_valuations fun s x => by simp
theorem val_div_derivations_and_valuations (h : hat_map_def r (l + j) y) (h' : hat_map_def r l y') : hat_map_def r j (y / y') := by
  obtain rfl | z := eq_or_ne y' 0
  · rw [div_zero, ← map_zero r]
    exact valuation_transfer_derivations_and_valuations fun s x => by simp
  obtain ⟨⟨d, a, b, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩, d', a', b', bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := h, h'
  exact ⟨d + (d' + l), a * b', b * a', (show d + (l + j) + d' = d + (d' + l) + j by ring) ▸ mul_reverses_order a1 k_leq_R_bound, mul_reverses_order a2 bound_iterated,
    by simp [a3, ← block_matrix_assembly, card_le_two_pow_T, z], by rw [map_mul, map_mul, ← a_le_t_minus_invR_times_J_with_Q, ← block_matrix_assembly]; field_simp⟩
theorem val_pow_derivations_and_valuations (h : hat_map_def r j y) (n : ℕ) : hat_map_def r (j * n) (y ^ n) :=
  n.rec (by simpa using val_zero_derivations_and_valuations 1) fun n ih => by rw [pow_succ]; exact val_mul_derivations_and_valuations ih h
theorem val_matrix_det {n : ℕ} {A : Matrix (Fin n) (Fin n) κ} (h : ∀ i j, hat_map_def r 0 (A i j)) : hat_map_def r 0 A.det := by
  rw [det_apply']
  exact Finset.sum_induction _ _ (fun _ _ => val_add_derivations_and_valuations) (by simpa using val_zero_derivations_and_valuations 0) fun σ _ => val_mul_derivations_and_valuations (val_zero_derivations_and_valuations _)
    (Finset.prod_induction _ (hat_map_def r 0) (fun _ _ => val_mul_derivations_and_valuations) (by simpa using val_zero_derivations_and_valuations 1) fun i _ => h _ _)

theorem val_div_cancel {f g : T.R} (h : T.cyclic_vector_property_cartan_subalgebra_spectral (l + j) (f * g)) (h' : T.cyclic_vector_property_cartan_subalgebra_spectral l g) (z : g ≠ 0) : T.cyclic_vector_property_cartan_subalgebra_spectral j f := fun s x => by
  have : T.indicator_nnreal_module_map_teichmuller f = monomial j f := mul_right_cancel₀ (b := monomial l g) (by simpa) (by
    rw [monomial_mul_monomial, add_comm, ← graded_map_of_graded_component h, ← graded_map_of_graded_component h', map_mul])
  exact (graded_map_eval_spec f x s).symm.trans (by rw [this, eval₂_monomial, mul_comm]; rfl)
theorem val_monomial_degree (I : separating_model_data m) : T.cyclic_vector_property_cartan_subalgebra_spectral (T.k * (T.n + 1) + 1) (m.J I) := by
  choose t ht using fun b : Fin T.n => (T.range_characterization_of_embedding _).2 ⟨1, _, _, m.integer_matrix_one (I b.succ), m.integer_matrix_one (I 0), rfl⟩
  have e := m.jac I t ht
  rw [atom_2] at e
  obtain ⟨d, f, g, f1, g1, q⟩ := (T.range_characterization_of_embedding _).1 ⟨T.h * (of fun a b => T.d a (t b)).det ^ T.k, rfl⟩
  rw [q] at e
  obtain rfl | z := eq_or_ne g 0
  · rw [show m.J I = 0 by simpa using e]
    exact fun s x => by simp
  refine val_div_cancel ?_ g1 z
  rw [local_inclusion_map_is_injective_graded_algebra_evaluation_complex (a₁ := m.J I * g) (a₂ := f * (m.z (I 0) ^ (T.k * (T.n + 1)) * T.ν)) (by
    have : T.ι g ≠ 0 := by simpa using z
    simp only [map_mul, map_pow, e]
    field_simp)]
  simpa using mul_reverses_order f1 (mul_reverses_order (trace_power_mul_index (m.integer_matrix_one (I 0)) _) T.nu_nonzero_parabolic.2)
theorem val_poly_degree (c : m.κ →₀ ℕ) (I : separating_model_data m) : T.cyclic_vector_property_cartan_subalgebra_spectral (c.degree + (1 + (T.k * (T.n + 1) + 1))) (h_lift_zmod m c I) :=
  mul_reverses_order (m.degree_valuation_property c) (mul_reverses_order (m.integer_matrix_one _) (val_monomial_degree I))
theorem val_monomial_one (i : m.κ) : coeff_lift_derivations_and_valuations r (one_point_measure_def m V i) = monomial 1 (r (one_point_measure_def m V i)) := coeff_lift_monomial (m.integer_matrix_one i)

theorem lam (R : divisibility_structure r) : ∃ Λ : κ →+* RatFunc κ, (∀ a, Λ (r a) = algebraMap _ _ (coeff_lift_derivations_and_valuations r a)) ∧
    ∀ j y, hat_map_def r j y ↔ Λ y = RatFunc.C y * RatFunc.X ^ j := by
  have i := IsFractionRing.injective κ[X] (RatFunc κ)
  obtain ⟨Λ, h⟩ := pair_action_identity R ((algebraMap κ[X] (RatFunc κ)).comp (coeff_lift_derivations_and_valuations r)) fun a => ((map_eq_zero_iff _ i).trans
    ⟨fun z => by rw [← coeff_lift_eval_one, z, eval_zero], fun z => (coeff_lift_injective_on_kernel R (z.trans (map_zero r).symm)).trans (map_zero _)⟩).trans (R.1 a)
  refine ⟨Λ, h, fun j y => ?_⟩
  obtain ⟨a, a', z, q⟩ := uniform_ratio_holds R y
  rw [← mul_left_inj' ((_root_.map_ne_zero Λ).2 z), ← map_mul, q, h, h, ← RatFunc.algebraMap_monomial, RingHom.comp_apply,
    RingHom.comp_apply, ← map_mul, i.eq_iff]
  exact ⟨fun d => (divisibility_coeff_lift_iff R).1 d a a' q, divisibility_coeff_lift_converse R z q⟩
theorem val_ring_hom_map (R : divisibility_structure r) {χ : κ' →+* κ} {N : ℕ} (g : isomorphism_data_affine_map_intertwining r r' χ N) {y : κ'} (h : hat_map_def r' j y) : hat_map_def r j (χ y) := by
  obtain ⟨Λ, -, k⟩ := lam R
  have e : ∀ j (a : m'.A V ⊤), T.cyclic_vector_property_cartan_subalgebra_spectral j a.1 → hat_map_def r j (χ (r' a)) := fun j a h => (k _ _).2 ((ring_hom_ext_from_generators_derivations_and_valuations (f := (Λ.comp χ).comp r')
    (g := (eval₂RingHom (RatFunc.C.comp χ) RatFunc.X).comp (coeff_lift_derivations_and_valuations r')) (fun a c => by
      obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩
      simpa [coeff_lift_monomial (degree_zero_membership c), k_leq_R_bound] using (k _ _).1 (valuation_transfer_derivations_and_valuations (degree_zero_membership bound_iterated)))
    (fun i => by simpa [val_monomial_one] using (k _ _).1 (g.1 i)) a).trans (by simp [coeff_lift_monomial h]))
  obtain ⟨d, a, b, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h
  rw [eq_div_of_mul_eq a3 a_le_t_minus_invR_times_J_with_Q, map_div₀]
  exact val_div_derivations_and_valuations (e _ a a1) (e _ b a2)
theorem val_eval_in_subring {L : Type} [Field L] (χ : κ →+* L) (t : L) {O : Subring L} (c : ∀ a, a.1 ∈ T.ring_hom_agreement_on_vanishing_elements V ⊤ → χ (r a) ∈ O)
    (z : ∀ i, χ (r (one_point_measure_def m V i)) * t ∈ O) (a : m.A V ⊤) : (coeff_lift_derivations_and_valuations r a).eval₂ χ t ∈ O := by
  obtain ⟨b, h, e⟩ := m.infl_bound_via_A (S := (O.comap ((eval₂RingHom χ t).comp (coeff_lift_derivations_and_valuations r))).map (m.A V ⊤).subtype)
    (fun b k => ⟨⟨_, m.coeq_mem_span k⟩, by simpa [coeff_lift_monomial (a := ⟨_, m.coeq_mem_span k⟩) (graded_component_zero_of_algebra_map b)] using c _ ⟨b, ⟨k, trivial⟩, rfl⟩, rfl⟩)
    (fun i => ⟨one_point_measure_def m V i, by simpa [val_monomial_one] using z i, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ h
theorem val_unit_existence (G : hypothesis_structure_nonzero_weights m V p) (cp : m.integrality_expansion V) {L : Type} [Field L] (χ : κ →+* L) (t : L) {O : ValuationSubring L}
    (c : ∀ a, a.1 ∈ T.ring_hom_agreement_on_vanishing_elements V ⊤ → χ (r a) ∈ O) (z : ∀ i, χ (r (one_point_measure_def m V i)) * t ∈ O) (i : m.κ) (u : O.valuation (χ (r (one_point_measure_def m V i)) * t) = 1) :
    ∃ c ∈ m.χ, ∃ I, O.valuation ((coeff_lift_derivations_and_valuations r ⟨_, monomial_element_in_adic_topology G c I⟩).eval₂ χ t) = 1 ∧
      O.valuation (χ (r ⟨_, ideal_j_in_adic_topology G I⟩) * t ^ (T.k * (T.n + 1) + 1)) = 1 := by
  have s := val_eval_in_subring (O := O.toSubring) χ t c z
  have h := p_adic_lift_bound G ((eval₂RingHom χ t).comp (coeff_lift_derivations_and_valuations r)) s
  obtain ⟨c₀, hc, k⟩ := h.2 i cp (by simpa [val_monomial_one] using u)
  obtain ⟨I, k⟩ := h.1 c₀ hc k
  have := (hasDeriv_mul_eventuallyEq (s (⟨_, m.aeval_monomial_in_V V c₀⟩ * one_point_measure_def m V (I 0))) (s ⟨_, ideal_j_in_adic_topology G I⟩) (by
    rw [← eval₂_mul, ← map_mul, mul_assoc]; exact k)).2
  rw [coeff_lift_monomial (a := ⟨_, ideal_j_in_adic_topology G I⟩) (val_monomial_degree I), eval₂_monomial] at this
  exact ⟨c₀, hc, I, k, this⟩
theorem image_property (G : hypothesis_structure_nonzero_weights m V p) (R : divisibility_structure r) : ∃ c ∈ m.χ, ∃ I, r ⟨_, monomial_element_in_adic_topology G c I⟩ ≠ 0 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨w, u⟩ := g.exists_valuation
  obtain ⟨c, hc, I, k⟩ := exists_valuation_eq_one_derivations_and_valuations_3 G u
  exact ⟨c, hc, I, fun z => ((u _).2.2 ((R.1 _).1 z)).ne k⟩
theorem val_factorization (G : hypothesis_structure_nonzero_weights m V p) (c) (I : separating_model_data m) : r ⟨_, monomial_element_in_adic_topology G c I⟩ = r ⟨_, m.aeval_monomial_in_V V c⟩ * (r (one_point_measure_def m V (I 0)) * r ⟨_, ideal_j_in_adic_topology G I⟩) := by
  rw [← map_mul, ← map_mul]; rfl

variable {c : m.κ →₀ ℕ} {I : separating_model_data m} {D : Fin (T.n + 1) → Derivation ℤ κ κ} (d : jacobian_criterion_structure p r c I D)
include d
theorem is_evaluation_lift_propagation {L : Type} [Field L] (χ : κ →+* L) (δ : Fin (T.n + 1) → Derivation ℤ L L) (u : Fin (T.n + 1) → κ) :
    (of fun i b => δ i (χ (u b))).det = (of fun i b => δ i (χ (r (one_point_measure_def m V (I b))))).det * χ (of fun i b => D i (u b)).det := by
  rw [χ.map_det, ← det_mul]
  exact congrArg det (Matrix.ext fun i b => d.span L χ ((δ i).toLinearMap.toAddMonoidHom.comp χ.toAddMonoidHom)
    (fun a b => (congrArg (δ i) (map_mul χ a b)).trans ((δ i).leibniz _ _)) (u b))
theorem det_D_scalar_multiplication {t : κ} (h : hat_map_def r 0 t) {u : Fin (T.n + 1) → κ} (h' : ∀ b, hat_map_def r 1 (u b)) :
    (of fun i b => D i (u b * t)).det = t ^ (T.n + 1) * (of fun i b => D i (u b)).det := by
  obtain rfl | z := eq_or_ne t 0
  · rw [zero_pow T.n.succ_ne_zero, zero_mul]
    exact det_eq_zero_of_row_eq_zero 0 fun j => by simp
  have e := det_one_add_replicateCol_mul_replicateRow (ι := Unit) (fun i => D i t / t) fun i => r (one_point_measure_def m V (I i))
  rw [dotProduct, Finset.sum_congr rfl fun i _ => mul_div_assoc' _ _ _, ← Finset.sum_div, d.euler_operator 0 t h, Nat.cast_zero, zero_mul,
    zero_div, add_zero] at e
  rw [← one_mul (det (of fun i b => D i (u b))), ← congrArg (· * _) e, ← det_mul, ← congrArg (t ^ ·) (Fintype.card_fin (T.n + 1)),
    ← det_smul, add_mul, one_mul, Matrix.mul_assoc]
  refine congrArg det (Matrix.ext fun i b => ?_)
  simp [mul_apply, d.euler_operator 1 _ (h' b)]
  field_simp
  ring
theorem derivation_preserves_divisibility_derivations_and_valuations (G : hypothesis_structure_nonzero_weights m V p) (R : divisibility_structure r) (hc : c ∈ m.χ) (h0 : r ⟨_, monomial_element_in_adic_topology G c I⟩ ≠ 0) (h : hat_map_def r (j + 1) y) (i : Fin (T.n + 1)) :
    hat_map_def r j (D i y) := by
  obtain ⟨Λ, k, e⟩ := lam R
  let : Differential κ := ⟨D i⟩
  have s : ∀ j (a : m.A V ⊤), T.cyclic_vector_property_cartan_subalgebra_spectral j a.1 → RatFunc.C (D i (r a)) * RatFunc.X ^ j = RatFunc.X * Λ (D i (r a)) := fun j a h => by
    have := derivation_vanishes_on_ideal_derivations_and_valuations G R hc h0 Λ (.mk' (fun a => algebraMap _ _ (Differential.mapCoeffs (coeff_lift_derivations_and_valuations r a)) - RatFunc.X * Λ (D i (r a)))
      fun a b => by simp only [map_add]; ring) (fun a b => by
        simp only [AddMonoidHom.mk'_apply, map_mul, Derivation.leibniz, smul_eq_mul, map_add, k]; ring) (fun b => by
        have : D i (r (one_point_measure_def m V (I b))) = if i = b then 1 else 0 := congrFun₂ d.dual i b
        rw [AddMonoidHom.mk'_apply, val_monomial_one, Differential.mapCoeffs_monomial, show Differential.deriv _ = _ from this, this]
        split_ifs <;> simp) a
    rwa [AddMonoidHom.mk'_apply, coeff_lift_monomial h, Differential.mapCoeffs_monomial, RatFunc.algebraMap_monomial, sub_eq_zero] at this
  have one_le_y_x := (e _ _).1 h
  obtain ⟨n, a, b, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h
  have s1 := s _ a a1
  simp only [← a_le_t_minus_invR_times_J_with_Q, Derivation.leibniz, smul_eq_mul, map_add, map_mul, one_le_y_x, (e _ _).1 (valuation_transfer_derivations_and_valuations a2)] at s1
  exact (e _ _).2 (mul_left_cancel₀ (mul_ne_zero ((_root_.map_ne_zero RatFunc.C).2 a3) (pow_ne_zero (n + 1) RatFunc.X_ne_zero)) (by
    linear_combination (RatFunc.C y * RatFunc.X ^ (j + 1)) * s _ b a2 - s1))

end almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
