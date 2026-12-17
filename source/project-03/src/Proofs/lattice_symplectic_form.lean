import Proofs.bilinear_form_uniqueness
import Proofs.theta_quadratic_existence
import Proofs.alternating_form_decomposition
import Proofs.lattice_eigenspace_decomposition

namespace sigma_decomposition_and_lattice.J

open Matrix galois_stabilizer_arithmetic group_action_lifting group_action_lifting.T vanishing_ideal_cone_geometry ring_automorphism_lifting.K Filter Topology approximation_hypotheses_valuation_definitions
open scoped ComplexOrder
variable {g : ℕ} {Ω Ω' H N : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))} {ϑ : (Fin g → ℂ) → connected_decomposition_group_action (Fin g) 4 → ℂ}

noncomputable def bilin_form_from_matrix_im (H : Matrix (Fin g) (Fin g) ℂ) : LinearMap.BilinForm ℝ (Fin g → ℂ) :=
  LinearMap.mk₂ ℝ (fun a b => (hermitian_form_bilinear H a b).im) (fun _ _ _ => by simp [hermitian_form_bilinear, mulVec_add])
    (fun _ _ _ => by simp [hermitian_form_bilinear, mulVec_smul]) (fun _ _ _ => by simp [hermitian_form_bilinear]) fun _ _ _ => by simp [hermitian_form_bilinear]

theorem H_posDef_and_integer_bilinear (h : analytic_group_data Ω σ Λ (polarization_lattice g) G) (t : theta_function_transformation_theta_function_analytic_lattice Λ H ϑ)
    (k : ∀ z a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (one_point_coords 4 Ω a b)) = c • ϑ z) :
    H.PosDef ∧ ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, bilin_form_from_matrix_im H l l' = n := by
  obtain ⟨c₀, h₀⟩ := k 0 0 (zero_mem _)
  have x0 : c₀ • ϑ 0 ≠ 0 := fun e => (teichmuller_lift_degree_bound h.sg).ne 0 (funext fun b => by
    simpa using congrFun (h₀.trans e) b)
  obtain ⟨a1, a2, a3⟩ := t.to_nat_primrec h.energy_vector fun e => x0 (by simp [e])
  refine ⟨a1.posDef_iff_isUnit.2 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero H.mulVecLin).2 fun v boolean_component_weight => ?_)), a2⟩
  obtain ⟨L, l1, q_times_H1_times_exp_le_H1_pi⟩ := exists_perfect_closure_with_property h.sg
  have m : ∀ r : ℝ, r • v ∈ Λ := fun r => by
    obtain ⟨a, ha⟩ := h.left (r • v)
    obtain ⟨c, hc⟩ := k _ _ ha
    rw [← zero_add (r • v), a3 _ (by rw [mulVec_smul, show H *ᵥ v = 0 from boolean_component_weight, smul_zero]),
      ← inv_smul_smul₀ (left_ne_zero_of_smul x0) (ϑ 0), ← h₀, smul_smul] at hc
    have e : one_point_coords 4 Ω a = σ.symm (c * c₀⁻¹) • one_point_coords 4 Ω 0 := funext fun b => σ.injective (by
      simpa using congrFun hc b)
    rw [h.sg.gaussian_power_formula, h.sg.gaussian_power_formula, smul_smul, ← eq_inv_smul_iff₀ (ex_never_zero_periodic_function_fourier _), smul_smul] at e
    have := (q_times_H1_times_exp_le_H1_pi.inj _ _).1 ⟨_, e⟩
    rw [show affine_transform Ω 0 = 0 by ext; simp [affine_transform, embed_real_to_complex_complex_exponential_fundamentals, mulVec, dotProduct], sub_zero, l1, ← h.snd] at this
    simpa [h.fst] using sub_mem ha this
  have := h.energy_vector.1
  simpa using PreconnectedSpace.constant (f := fun r : ℝ => (⟨r • v, m r⟩ : Λ)) inferInstance
    (by fun_prop) (x := 1) (y := 0)

theorem nat_smul_inv_nat_smul_id_galois_lattice_decomposition {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : n ≠ 0) (x : E) :
    n • (n : ℝ)⁻¹ • x = x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hn)]

theorem lattice_decomposition_via_U (h : analytic_group_data Ω σ Λ (polarization_lattice g) G) {n : ℕ} (hn : n ≠ 0) {U : V (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, n • a ∈ polarization_lattice g → (U a, a) ∈ G) : (∀ l ∈ polarization_lattice g, U l ∈ Λ) ∧
      ∀ x ∈ Λ, ∃ l ∈ polarization_lattice g, ∃ y ∈ Λ, x = U l + n • y := by
  refine ⟨fun l hl => by simpa [h.fst] using sub_mem (k l (nsmul_mem hl n)) ((h.snd l).2 hl),
    fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := h.left ((n : ℝ)⁻¹ • x)
  have b : n • a ∈ polarization_lattice g := by
    simpa [nat_smul_inv_nat_smul_id_galois_lattice_decomposition hn, h.snd] using sub_mem (nsmul_mem ha n) ((h.fst x).2 hx)
  refine ⟨_, b, _, by simpa [h.fst] using sub_mem ha (k a b), ?_⟩
  rw [smul_sub, nat_smul_inv_nat_smul_id_galois_lattice_decomposition hn, map_nsmul, add_sub_cancel]

theorem sym_takes_integer_values {l l' : V (Fin g)} (h : l ∈ polarization_lattice g) (h' : l' ∈ polarization_lattice g) : ∃ k : ℤ, sym l l' = k := by
  obtain ⟨l, rfl⟩ := polarization_lattice_span.mem_implies_exists_l.1 h
  obtain ⟨l', rfl⟩ := polarization_lattice_span.mem_implies_exists_l.1 h'
  exact ⟨_, sym_of_embed_pair_formula _ _⟩

theorem exp_two_t_eq_one_iff_integer {t : ℝ} : ex (2 * t) = 1 ↔ ∃ k : ℤ, t = k := by
  rw [ex, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ⟨fun e => ?_, fun e => by rw [e]; push_cast; ring⟩
  exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
    (show _ * (t : ℂ) = _ * (k : ℂ) by linear_combination e)

theorem sym_divisibility_equiv_bilinear_divisibility {p : ℕ} (hp : p ≠ 0) {U : V (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, (16 * p) • a ∈ polarization_lattice g → ∀ b, (16 * p) • b ∈ polarization_lattice g →
      σ (ex (16 * sym a b)) = ex (bilin_form_from_matrix_im H (U a) (U b))) {l l'} (h : l ∈ polarization_lattice g) (h' : l' ∈ polarization_lattice g) :
    (∃ k : ℤ, sym l l' = p * k) ↔ ∃ k : ℤ, bilin_form_from_matrix_im H (U l) (U l') = 16 * (p * k) := by
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have p1 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have := k (((2 * p : ℕ) : ℝ)⁻¹ • l) (by
    rw [show 16 * p = 8 * (2 * p) by ring, mul_smul, nat_smul_inv_nat_smul_id_galois_lattice_decomposition (by omega)]
    exact nsmul_mem h _) (((4 : ℕ) : ℝ)⁻¹ • l') (by
    rw [show 16 * p = 4 * p * 4 by ring, mul_smul, nat_smul_inv_nat_smul_id_galois_lattice_decomposition (by omega)]
    exact nsmul_mem h' _)
  simp only [map_smul, LinearMap.smul_apply, sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry, smul_eq_mul] at this
  replace this : σ (ex (2 * (sym l l' / p : ℝ))) = ex (2 * (bilin_form_from_matrix_im H (U l) (U l') / (16 * p) : ℝ)) := by
    convert this using 2
    · congr 1
      push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring
  have e := exp_two_t_eq_one_iff_integer.symm.trans (((EmbeddingLike.map_eq_one_iff (f := σ)).symm.trans
    (by rw [this])).trans exp_two_t_eq_one_iff_integer)
  simp only [div_eq_iff p0, div_eq_iff (mul_ne_zero (by norm_num : (16 : ℝ) ≠ 0) p0)] at e
  simpa only [mul_comm, mul_left_comm, mul_assoc] using e

theorem sym_divisible_implies_scalar_multiple {p : ℕ} {l : V (Fin g)} (h : l ∈ polarization_lattice g)
    (k : ∀ l' ∈ polarization_lattice g, ∃ k : ℤ, sym l l' = p * k) : ∃ l' ∈ polarization_lattice g, l = p • l' := by
  obtain ⟨x, rfl⟩ := polarization_lattice_span.mem_implies_exists_l.1 h
  choose a ha using fun i => k _ (polarization_lattice_span.mem_implies_exists_l.2 ⟨(0, Pi.single i 1), rfl⟩)
  choose b hb using fun i => k _ (polarization_lattice_span.mem_implies_exists_l.2 ⟨(-Pi.single i 1, 0), rfl⟩)
  simp only [sym_of_embed_pair_formula] at ha hb
  refine ⟨_, polarization_lattice_span.mem_implies_exists_l.2 ⟨(a, b), rfl⟩, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · simpa [energy_vector] using ha i
  · simpa [energy_vector] using hb i

theorem gaussian_integral_differentiable (s : symmetric_positive_definite_imaginary Ω) (h : H.IsHermitian)
    (k : ∀ a b, bilin_form_from_matrix_im H (N *ᵥ affine_transform Ω a) (N *ᵥ affine_transform Ω b) = 16 * sym a b) {f : (Fin g → ℂ) → ℂ}
    (d : Differentiable ℂ f) : structure_differentiable_at_zero Ω 1 fun a => Complex.exp (-(Real.pi / 2) *
      hermitian_form_bilinear H (N *ᵥ affine_transform Ω ((4⁻¹ : ℝ) • a)) (N *ᵥ affine_transform Ω ((4⁻¹ : ℝ) • a))) *
        f (N *ᵥ affine_transform Ω ((4⁻¹ : ℝ) • a)) := by
  have e : ∀ z y, hermitian_form_bilinear (Nᴴ * H * N) z y = hermitian_form_bilinear H (N *ᵥ z) (N *ᵥ y) := fun z y => by
    simp only [hermitian_form_bilinear, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  obtain ⟨q, q_bracket_bound, pm_identity⟩ := c_function_identities.gaussians_is_gaussian s (isHermitian_conjTranspose_mul_mul N h) fun a b => e _ _ ▸ k a b
  obtain ⟨P, hP⟩ := s.lift_equiv_from_images
  have n : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z :=
    N.mulVecLin.toContinuousLinearMap.differentiable
  refine ⟨fun z => Complex.exp (-(Real.pi / 2) * q ((4⁻¹ : ℝ) • z)) * f (N *ᵥ (4⁻¹ : ℝ) • z),
    by fun_prop, fun a => ?_⟩
  have e1 : affine_transform Ω ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℝ) • affine_transform Ω a := hP ▸ map_smul P _ _
  have e2 : embed_real_to_complex_complex_exponential_fundamentals ((4⁻¹ : ℝ) • a).1 = (4⁻¹ : ℝ) • embed_real_to_complex_complex_exponential_fundamentals a.1 := by ext; simp [embed_real_to_complex_complex_exponential_fundamentals]
  simp only [← e1, pm_identity, e, ex, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [e2, e1, smul_dotProduct, dotProduct_smul]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem exp_quadratic_identity (h : H.IsHermitian) {z l : Fin g → ℂ} :
    Complex.exp (-(Real.pi / 2) * hermitian_form_bilinear H (z + l) (z + l)) *
      Complex.exp (Real.pi * (hermitian_form_bilinear H z l + hermitian_form_bilinear H l l / 2)) =
    ex (bilin_form_from_matrix_im H z l) * Complex.exp (-(Real.pi / 2) * hermitian_form_bilinear H z z) := by
  rw [ex, ← Complex.exp_add, ← Complex.exp_add, c_function_identities.bilinear_c_function_identities, c_function_identities.hermitian_symmetry_c_function_identities h z l]
  congr 1
  have := Complex.sub_conj (hermitian_form_bilinear H z l)
  push_cast at this
  change _ = _ * ((hermitian_form_bilinear H z l).im : ℂ) + _
  linear_combination (Real.pi / 2 : ℂ) * this

def compatible_map_predicate (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (F : V (Fin g) → ℂ) (n : ℕ)
    (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Prop :=
  (∀ l ∈ polarization_lattice g, U l ∈ polarization_lattice g) ∧ (∀ x ∈ polarization_lattice g, ∃ l ∈ polarization_lattice g, ∃ y ∈ polarization_lattice g, x = U l + (4 * n) • y) ∧
    ∀ a, n • a ∈ polarization_lattice g → σ (gaussian_lattice_product Ω a) = F (U a) ∧
      ∀ b, n • b ∈ polarization_lattice g → σ (ex (sym a b)) = ex (sym (U a) (U b))

theorem existence_compatible_map_and_lattice (s : symmetric_positive_definite_imaginary Ω) (σ : RingAut ℂ) : ∃ (Ω' : _) (F : V (Fin g) → ℂ)
    (Γ : AddSubgroup (V (Fin g) × V (Fin g))), symmetric_positive_definite_imaginary Ω' ∧ structure_differentiable_at_zero Ω' 1 F ∧
    (∀ l ∈ polarization_lattice g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x) ∧ (∀ x, (x, 0) ∈ Γ → x ∈ polarization_lattice g) ∧
    ∀ n, n ≠ 0 → ∃ (U : _) (d : ℂ), compatible_map_predicate Ω σ (d • F) n U ∧ ∀ a, n • a ∈ polarization_lattice g → (U a, a) ∈ Γ := by
  obtain ⟨Λ, G, h⟩ := ring_aut_lattice_existence s σ
  obtain ⟨H, ϑ, t, q_bracket_bound, pm_identity, ev_negation_identity⟩ := h.product_upper_set
  obtain ⟨pd, it⟩ := H_posDef_and_integer_bilinear h t pm_identity
  have sc : ∀ z y, (hermitian_form_bilinear ((16⁻¹ : ℝ) • H) z y).im = 16⁻¹ * bilin_form_from_matrix_im H z y := fun z y => by
    simp [hermitian_form_bilinear, bilin_form_from_matrix_im, smul_mulVec]
  obtain ⟨Ω', N, m, x, s', n0, -, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, complex_expression_le_bound⟩ := hermitian_lattice_normal_form_galois_lattice_decomposition h.energy_vector
    (pd.smul (show (0 : ℝ) < 16⁻¹ by norm_num)) fun l hl l' hl' => by
      obtain ⟨U, d, hU⟩ := ev_negation_identity (16 * 1) (by omega)
      obtain ⟨u1, primrec_snd_unpair⟩ := lattice_decomposition_via_U h (by omega) fun a ha => (hU a ha).1
      obtain ⟨a, a1, b, a2, rfl⟩ := primrec_snd_unpair l hl
      obtain ⟨i, hi⟩ := it b a2 l' hl'
      obtain ⟨a', a3, b', a_le_t_minus_invR_times_J_with_Q, e⟩ := primrec_snd_unpair l' hl'
      obtain ⟨j, hj⟩ := it _ (u1 a a1) b' a_le_t_minus_invR_times_J_with_Q
      obtain ⟨k, hk⟩ := (sym_divisibility_equiv_bilinear_divisibility one_ne_zero (fun a ha => (hU a ha).2.2) a1 a3).1
        (by simpa using sym_takes_integer_values a1 a3)
      refine ⟨i + j + k, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hi, e, map_add,
        map_nsmul, hj, hk]
      simp only [nsmul_eq_mul]
      push_cast
      ring
  obtain ⟨rfl, rfl⟩ := complex_expression_le_bound fun p hp l hl k => by
    obtain ⟨U, d, hU⟩ := ev_negation_identity (16 * p) (by have := hp.pos; omega)
    obtain ⟨u1, primrec_snd_unpair⟩ := lattice_decomposition_via_U h (by have := hp.pos; omega) fun a ha => (hU a ha).1
    obtain ⟨a, a1, b, a2, rfl⟩ := primrec_snd_unpair l hl
    obtain ⟨a', a3, rfl⟩ := sym_divisible_implies_scalar_multiple (p := p) a1 fun l' hl' => by
      obtain ⟨i, hi⟩ := k _ (u1 l' hl')
      obtain ⟨j, hj⟩ := it b a2 _ (u1 l' hl')
      refine (sym_divisibility_equiv_bilinear_divisibility hp.ne_zero (fun a ha => (hU a ha).2.2) a1 hl').2 ⟨i - j, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hj,
        nsmul_eq_mul] at hi
      push_cast at hi ⊢
      linarith
    exact ⟨_, add_mem (u1 a' a3) (nsmul_mem a2 16), by rw [map_nsmul, smul_add, mul_comm, mul_smul]⟩
  obtain ⟨P, hP⟩ := s'.lift_equiv_from_images
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : V (Fin g) ≃ₗ[ℝ] Fin g → ℂ, ∀ a, N *ᵥ affine_transform Ω' a = Ψ a :=
    ⟨P.toLinearEquiv.trans ((N.toLinearEquiv' (N.invertibleOfIsUnitDet n0.isUnit)).restrictScalars
      ℝ), fun a => hP ▸ rfl⟩
  have c1 : ∀ a b, bilin_form_from_matrix_im H (N *ᵥ affine_transform Ω' a) (N *ᵥ affine_transform Ω' b) = 16 * sym a b := fun a b => by
    rw [card_le_two_pow_threshold, sc]
    ring
  have ho := gaussian_integral_differentiable s' t.is_K c1 (differentiable_pi.1 t.diff 0)
  simp only [hΨ, one_smul] at ho c1 exponential_size_bound product_le_exponential
  have four : ∀ x : V (Fin g), (4⁻¹ : ℝ) • 4 • x = x := fun x => by
    rw [smul_comm]
    exact nat_smul_inv_nat_smul_id_galois_lattice_decomposition four_ne_zero x
  refine ⟨Ω', _, G.comap (Ψ.toAddEquiv.toAddMonoidHom.prodMap (AddMonoidHom.id _)), s', ho,
    fun l hl x => ?_, fun x hx => exponential_size_bound x ((h.fst _).1 hx), fun n hn => ?_⟩
  · rw [smul_add, four, map_add, q_bracket_bound _ (product_le_exponential l hl), Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      exp_quadratic_identity t.is_K, c1, sym_smul_left_theta_exponential_symmetry, mul_assoc]
    congr 2
    push_cast
    ring
  obtain ⟨U, d, hU⟩ := ev_negation_identity (4 * n) (by omega)
  obtain ⟨u1, primrec_snd_unpair⟩ := lattice_decomposition_via_U h (by omega) fun a ha => (hU a ha).1
  have r : ∀ a, n • a ∈ polarization_lattice g → (4 * n) • (4⁻¹ : ℝ) • a ∈ polarization_lattice g := fun a ha => by
    rwa [smul_comm, mul_smul, four]
  refine ⟨Ψ.symm.toLinearMap ∘ₗ U, d, ⟨fun l hl => exponential_size_bound _ (by simpa using u1 l hl), fun x hx => ?_,
    fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun a ha => by
      simpa using (hU a (by rw [mul_smul]; exact nsmul_mem ha 4)).1⟩
  · obtain ⟨l, l1, y, parameter_y_at_least_one, e⟩ := primrec_snd_unpair _ (product_le_exponential x hx)
    exact ⟨l, l1, Ψ.symm y, exponential_size_bound _ (by simpa using parameter_y_at_least_one), Ψ.injective (by
      simpa [-nsmul_eq_mul] using e)⟩
  · have := congrFun (hU _ (r a ha)).2.1 0
    rw [ring_automorphism_lifting.K.one_point_coords, alg_ev_map, show scaled_base_point (0 : connected_decomposition_group_action (Fin g) 4) = 0 by ext <;> simp [scaled_base_point], smul_smul] at this
    simpa [sym, ex_zero, mul_assoc] using this
  · have := (hU _ (r a ha)).2.2 _ (r b hb)
    change _ = ex (bilin_form_from_matrix_im H _ _) at this
    rw [← Ψ.apply_symm_apply (U _), ← Ψ.apply_symm_apply (U ((4⁻¹ : ℝ) • b)), c1] at this
    simp only [map_smul, sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry] at this
    convert this using 2
    · congr 1
      push_cast
      ring
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      push_cast
      ring

end sigma_decomposition_and_lattice.J
