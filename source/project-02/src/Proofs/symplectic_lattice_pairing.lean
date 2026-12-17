import Mathlib.Data.Rat.Star
import Proofs.theta_function_automorphic
import Proofs.sigma_type_block_decomposition

section
open multivariate_polynomial_homogeneous.differentiable_lattice_structure
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.galois_equivariance_lattice

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω Ω' H N : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
  {G : AddSubgroup ((Fin g → ℂ) × phase_space_pair (Fin g))} {ϑ : (Fin g → ℂ) → pair_of_fin_functions (Fin g) 4 → ℂ}

noncomputable def real_bilinear_form_from_matrix (H : Matrix (Fin g) (Fin g) ℂ) :
    LinearMap.BilinForm ℝ (Fin g → ℂ) :=
  LinearMap.mk₂ ℝ (fun a b => (hermitian_form H a b).im) (fun _ _ _ => by
    simp [hermitian_form, mulVec_add])
    (fun _ _ _ => by simp [hermitian_form, mulVec_smul]) (fun _ _ _ => by
      simp [hermitian_form]) fun _ _ _ => by simp [hermitian_form]

theorem hermitian_posdef_and_integer_bilinear (h : abelian_variety_data_structure Ω σ Λ (lattice_subgroup_generated_by_integer_cast g) G)
    (t : theta_automorphy_condition Λ H ϑ)
    (k : ∀ z a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (gauss_sum_eval_scaled 4 Ω a b)) = c • ϑ z) :
    H.PosDef ∧ ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, real_bilinear_form_from_matrix H l l' = n := by
  obtain ⟨c₀, h₀⟩ := k 0 0 (zero_mem _)
  have x0 : c₀ • ϑ 0 ≠ 0 := fun e => (two_four h.sg).ne 0 (funext fun b => by
    simpa using congrFun (h₀.trans e) b)
  obtain ⟨a1, a2, a3⟩ := t.theta_automorphy_consequences h.energy_vector fun e => x0 (by simp [e])
  refine ⟨a1.posDef_iff_isUnit.2 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero H.mulVecLin).2 fun v frame_derivative_formula => ?_)), a2⟩
  obtain ⟨L, l1, q_times_H1_times_exp_le_H1_pi⟩ := lattice_and_ring_hom_property h.sg
  have m : ∀ r : ℝ, r • v ∈ Λ := fun r => by
    obtain ⟨a, ha⟩ := h.left (r • v)
    obtain ⟨c, hc⟩ := k _ _ ha
    rw [← zero_add (r • v), a3 _ (by rw [mulVec_smul, show H *ᵥ v = 0 from frame_derivative_formula, smul_zero]),
      ← inv_smul_smul₀ (left_ne_zero_of_smul x0) (ϑ 0), ← h₀, smul_smul] at hc
    have e : gauss_sum_eval_scaled 4 Ω a = σ.symm (c * c₀⁻¹) • gauss_sum_eval_scaled 4 Ω 0 :=
      funext fun b => σ.injective (by
      simpa using congrFun hc b)
    rw [h.sg.gaussian_expansion,
      h.sg.gaussian_expansion, smul_smul,
      ← eq_inv_smul_iff₀ (complex_exp_never_zero _), smul_smul] at e
    have := (q_times_H1_times_exp_le_H1_pi.inj _ _).1 ⟨_, e⟩
    rw [show shifted_momentum Ω 0 = 0 by
      ext; simp [shifted_momentum, embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct], sub_zero, l1, ← h.snd] at this
    simpa [h.fst] using sub_mem ha this
  have := h.energy_vector.1
  simpa using PreconnectedSpace.constant (f := fun r : ℝ => (⟨r • v, m r⟩ : Λ)) inferInstance
    (by fun_prop) (x := 1) (y := 0)

theorem scalar_mul_cancel_real {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ} (hn : n ≠ 0)
    (x : E) :
    n • (n : ℝ)⁻¹ • x = x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hn)]

theorem lattice_decomposition_via_linear_map (h : abelian_variety_data_structure Ω σ Λ (lattice_subgroup_generated_by_integer_cast g) G) {n : ℕ}
    (hn : n ≠ 0) {U : phase_space_pair (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, n • a ∈ lattice_subgroup_generated_by_integer_cast g → (U a, a) ∈ G) : (∀ l ∈ lattice_subgroup_generated_by_integer_cast g, U l ∈ Λ) ∧
      ∀ x ∈ Λ, ∃ l ∈ lattice_subgroup_generated_by_integer_cast g, ∃ y ∈ Λ, x = U l + n • y := by
  refine ⟨fun l hl => by simpa [h.fst] using sub_mem (k l (nsmul_mem hl n)) ((h.snd l).2 hl),
    fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := h.left ((n : ℝ)⁻¹ • x)
  have b : n • a ∈ lattice_subgroup_generated_by_integer_cast g := by
    simpa [scalar_mul_cancel_real hn, h.snd] using sub_mem (nsmul_mem ha n) ((h.fst x).2 hx)
  refine ⟨_, b, _, by simpa [h.fst] using sub_mem ha (k a b), ?_⟩
  rw [smul_sub, scalar_mul_cancel_real hn, map_nsmul, add_sub_cancel]

theorem pairing_is_integer {l l' : phase_space_pair (Fin g)} (h : l ∈ lattice_subgroup_generated_by_integer_cast g)
    (h' : l' ∈ lattice_subgroup_generated_by_integer_cast g) : ∃ k : ℤ, symplectic_form_gaussian_sum_identities l l' = k := by
  obtain ⟨l, rfl⟩ := mem_lattice_iff_exists_l.1 h
  obtain ⟨l', rfl⟩ := mem_lattice_iff_exists_l.1 h'
  exact ⟨_, bilinear_on_lattice_components _ _⟩

theorem exp_two_pi_t_eq_one_iff_integer {t : ℝ} : complex_exponential_factor (2 * t) = 1 ↔ ∃ k : ℤ, t = k := by
  rw [complex_exponential_factor, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ⟨fun e => ?_, fun e => by rw [e]; push_cast; ring⟩
  exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
    (show _ * (t : ℂ) = _ * (k : ℂ) by linear_combination e)

theorem divisibility_equivalence_via_bilinear_form {p : ℕ} (hp : p ≠ 0) {U : phase_space_pair (Fin g) →ₗ[ℝ] Fin g → ℂ}
    (k : ∀ a, (16 * p) • a ∈ lattice_subgroup_generated_by_integer_cast g → ∀ b, (16 * p) • b ∈ lattice_subgroup_generated_by_integer_cast g →
      σ (complex_exponential_factor (16 * symplectic_form_gaussian_sum_identities a b)) = complex_exponential_factor (real_bilinear_form_from_matrix H (U a) (U b))) {l l'}
        (h : l ∈ lattice_subgroup_generated_by_integer_cast g) (h' : l' ∈ lattice_subgroup_generated_by_integer_cast g) :
    (∃ k : ℤ, symplectic_form_gaussian_sum_identities l l' = p * k) ↔ ∃ k : ℤ,
      real_bilinear_form_from_matrix H (U l) (U l') = 16 * (p * k) := by
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have p1 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have := k (((2 * p : ℕ) : ℝ)⁻¹ • l) (by
    rw [show 16 * p = 8 * (2 * p) by ring, mul_smul, scalar_mul_cancel_real (by omega)]
    exact nsmul_mem h _) (((4 : ℕ) : ℝ)⁻¹ • l') (by
    rw [show 16 * p = 4 * p * 4 by ring, mul_smul, scalar_mul_cancel_real (by omega)]
    exact nsmul_mem h' _)
  simp only [map_smul, LinearMap.smul_apply, bilinear_smul_left, bilinear_smul_right,
    smul_eq_mul] at this
  replace this :
    σ (complex_exponential_factor (2 * (symplectic_form_gaussian_sum_identities l l' / p : ℝ))) = complex_exponential_factor
    (2 * (real_bilinear_form_from_matrix H (U l) (U l') / (16 * p) : ℝ)) := by
    convert this using 2
    · congr 1
      push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring
  have e := exp_two_pi_t_eq_one_iff_integer.symm.trans
    (((EmbeddingLike.map_eq_one_iff (f := σ)).symm.trans
    (by rw [this])).trans exp_two_pi_t_eq_one_iff_integer)
  simp only [div_eq_iff p0, div_eq_iff (mul_ne_zero (by norm_num : (16 : ℝ) ≠ 0) p0)] at e
  simpa only [mul_comm, mul_left_comm, mul_assoc] using e

theorem divisibility_implies_scalar_multiple_galois_equivariance_lattice {p : ℕ} {l : phase_space_pair (Fin g)} (h : l ∈ lattice_subgroup_generated_by_integer_cast g)
    (k : ∀ l' ∈ lattice_subgroup_generated_by_integer_cast g, ∃ k : ℤ, symplectic_form_gaussian_sum_identities l l' = p * k) :
      ∃ l' ∈ lattice_subgroup_generated_by_integer_cast g, l = p • l' := by
  obtain ⟨x, rfl⟩ := mem_lattice_iff_exists_l.1 h
  choose a ha using fun i => k _ (mem_lattice_iff_exists_l.2 ⟨(0, Pi.single i 1), rfl⟩)
  choose b hb using fun i => k _ (mem_lattice_iff_exists_l.2 ⟨(-Pi.single i 1, 0), rfl⟩)
  simp only [bilinear_on_lattice_components] at ha hb
  refine ⟨_, mem_lattice_iff_exists_l.2 ⟨(a, b), rfl⟩, Prod.ext (funext fun i => ?_) (funext fun i =>
    ?_)⟩
  · simpa [cast_integer_to_real_pair] using ha i
  · simpa [cast_integer_to_real_pair] using hb i

theorem theta_transform_property (s : valid_kahler_potential Ω) (h : H.IsHermitian)
    (k : ∀ a b, real_bilinear_form_from_matrix H (N *ᵥ shifted_momentum Ω a) (N *ᵥ shifted_momentum Ω b) = 16 * symplectic_form_gaussian_sum_identities
      a b) {f : (Fin g → ℂ) → ℂ}
    (d : Differentiable ℂ f) : oscillatory_integrand_class Ω 1 fun a => Complex.exp (-(Real.pi / 2) *
      hermitian_form H (N *ᵥ shifted_momentum Ω ((4⁻¹ : ℝ) • a)) (N *ᵥ shifted_momentum Ω ((4⁻¹ : ℝ) • a))) *
        f (N *ᵥ shifted_momentum Ω ((4⁻¹ : ℝ) • a)) := by
  have e : ∀ z y, hermitian_form (Nᴴ * H * N) z y = hermitian_form H (N *ᵥ z) (N *ᵥ y) :=
    fun z y => by
    simp only [hermitian_form, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  obtain ⟨q, q_bracket_bound, pm_identity⟩ :=
    hermitian_form_differentiable_extension s (isHermitian_conjTranspose_mul_mul N h) fun a b =>
    e _ _ ▸ k a b
  obtain ⟨P, hP⟩ := s.hermitian_positive_definite_diagonalization
  have n : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z :=
    N.mulVecLin.toContinuousLinearMap.differentiable
  refine ⟨fun z => Complex.exp (-(Real.pi / 2) * q ((4⁻¹ : ℝ) • z)) * f (N *ᵥ (4⁻¹ : ℝ) • z),
    by fun_prop, fun a => ?_⟩
  have e1 : shifted_momentum Ω ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℝ) • shifted_momentum Ω a := hP ▸ map_smul P _ _
  have e2 : embed_real_to_complex_gaussian_sum_identities ((4⁻¹ : ℝ) • a).1 = (4⁻¹ : ℝ) • embed_real_to_complex_gaussian_sum_identities a.1 := by
    ext; simp [embed_real_to_complex_gaussian_sum_identities]
  simp only [← e1, pm_identity, e, complex_exponential_factor, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [e2, e1, smul_dotProduct, dotProduct_smul]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem gaussian_exp_identity (h : H.IsHermitian) {z l : Fin g → ℂ} :
    Complex.exp (-(Real.pi / 2) * hermitian_form H (z + l) (z + l)) *
      Complex.exp (Real.pi * (hermitian_form H z l + hermitian_form H l l / 2)) =
    complex_exponential_factor (real_bilinear_form_from_matrix H z l) * Complex.exp (-(Real.pi / 2) * hermitian_form H z z) := by
  rw [complex_exponential_factor, ← Complex.exp_add, ← Complex.exp_add, bilinear_form_additivity_differentiable_lattice_structure, hermitian_form_conjugate_symmetry_differentiable_lattice_structure_3 h z l]
  congr 1
  have := Complex.sub_conj (hermitian_form H z l)
  push_cast at this
  change _ = _ * ((hermitian_form H z l).im : ℂ) + _
  linear_combination (Real.pi / 2 : ℂ) * this

def lattice_map_condition (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (F : phase_space_pair (Fin g) → ℂ) (n : ℕ)
    (U : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g)) : Prop :=
  (∀ l ∈ lattice_subgroup_generated_by_integer_cast g, U l ∈ lattice_subgroup_generated_by_integer_cast g) ∧ (∀ x ∈ lattice_subgroup_generated_by_integer_cast g, ∃ l ∈ lattice_subgroup_generated_by_integer_cast g,
    ∃ y ∈ lattice_subgroup_generated_by_integer_cast g, x = U l + (4 * n) • y) ∧
    ∀ a, n • a ∈ lattice_subgroup_generated_by_integer_cast g → σ (gauss_sum_shifted Ω a) = F (U a) ∧
      ∀ b, n • b ∈ lattice_subgroup_generated_by_integer_cast g →
        σ (complex_exponential_factor (symplectic_form_gaussian_sum_identities a b)) = complex_exponential_factor (symplectic_form_gaussian_sum_identities (U a) (U b))

theorem existence_of_transformed_theta (s : valid_kahler_potential Ω) (σ : RingAut ℂ) :
    ∃ (Ω' : _) (F : phase_space_pair (Fin g) → ℂ)
    (Γ : AddSubgroup (phase_space_pair (Fin g) × phase_space_pair (Fin g))), valid_kahler_potential Ω' ∧
      oscillatory_integrand_class Ω' 1 F ∧
    (∀ l ∈ lattice_subgroup_generated_by_integer_cast g, ∀ x, F (x + 4 • l) = complex_exponential_factor (4 * symplectic_form_gaussian_sum_identities x l) * F x) ∧
      (∀ x, (x, 0) ∈ Γ → x ∈ lattice_subgroup_generated_by_integer_cast g) ∧
    ∀ n, n ≠ 0 → ∃ (U : _) (d : ℂ), lattice_map_condition Ω σ (d • F) n U ∧ ∀ a, n • a ∈ lattice_subgroup_generated_by_integer_cast g →
      (U a, a) ∈ Γ := by
  obtain ⟨Λ, G, h⟩ := existence_of_lattice_and_group_for_aut s σ
  obtain ⟨H, ϑ, t, q_bracket_bound, pm_identity, ev_negation_identity⟩ := h.theta_function_automorphic_construction
  obtain ⟨pd, it⟩ := hermitian_posdef_and_integer_bilinear h t pm_identity
  have sc : ∀ z y, (hermitian_form ((16⁻¹ : ℝ) • H) z y).im = 16⁻¹ * real_bilinear_form_from_matrix H z y :=
    fun z y => by
    simp [hermitian_form, real_bilinear_form_from_matrix, smul_mulVec]
  obtain ⟨Ω', N, m, x, s', n0, -, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, complex_expression_le_bound⟩ := hermitian_lattice_normal_form_galois_equivariance_lattice h.energy_vector
    (pd.smul (show (0 : ℝ) < 16⁻¹ by norm_num)) fun l hl l' hl' => by
      obtain ⟨U, d, hU⟩ := ev_negation_identity (16 * 1) (by omega)
      obtain ⟨u1, primrec_snd_unpair⟩ := lattice_decomposition_via_linear_map h (by omega) fun a ha => (hU a ha).1
      obtain ⟨a, a1, b, a2, rfl⟩ := primrec_snd_unpair l hl
      obtain ⟨i, hi⟩ := it b a2 l' hl'
      obtain ⟨a', a3, b', a_le_t_minus_invR_times_J_with_Q, e⟩ := primrec_snd_unpair l' hl'
      obtain ⟨j, hj⟩ := it _ (u1 a a1) b' a_le_t_minus_invR_times_J_with_Q
      obtain ⟨k, hk⟩ :=
        (divisibility_equivalence_via_bilinear_form one_ne_zero (fun a ha => (hU a ha).2.2) a1 a3).1
        (by simpa using pairing_is_integer a1 a3)
      refine ⟨i + j + k, ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hi, e, map_add,
        map_nsmul, hj, hk]
      simp only [nsmul_eq_mul]
      push_cast
      ring
  obtain ⟨rfl, rfl⟩ := complex_expression_le_bound fun p hp l hl k => by
    obtain ⟨U, d, hU⟩ := ev_negation_identity (16 * p) (by have := hp.pos; omega)
    obtain ⟨u1, primrec_snd_unpair⟩ := lattice_decomposition_via_linear_map h (by have := hp.pos; omega) fun a ha =>
      (hU a ha).1
    obtain ⟨a, a1, b, a2, rfl⟩ := primrec_snd_unpair l hl
    obtain ⟨a', a3, rfl⟩ := divisibility_implies_scalar_multiple_galois_equivariance_lattice (p := p) a1 fun l' hl' => by
      obtain ⟨i, hi⟩ := k _ (u1 l' hl')
      obtain ⟨j, hj⟩ := it b a2 _ (u1 l' hl')
      refine (divisibility_equivalence_via_bilinear_form hp.ne_zero (fun a ha => (hU a ha).2.2) a1 hl').2 ⟨i - j,
        ?_⟩
      rw [sc, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hj,
        nsmul_eq_mul] at hi
      push_cast at hi ⊢
      linarith
    exact ⟨_, add_mem (u1 a' a3) (nsmul_mem a2 16), by rw [map_nsmul, smul_add, mul_comm, mul_smul]⟩
  obtain ⟨P, hP⟩ := s'.hermitian_positive_definite_diagonalization
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : phase_space_pair (Fin g) ≃ₗ[ℝ] Fin g → ℂ, ∀ a, N *ᵥ shifted_momentum Ω' a = Ψ a :=
    ⟨P.toLinearEquiv.trans ((N.toLinearEquiv' (N.invertibleOfIsUnitDet n0.isUnit)).restrictScalars
      ℝ), fun a => hP ▸ rfl⟩
  have c1 : ∀ a b,
    real_bilinear_form_from_matrix H (N *ᵥ shifted_momentum Ω' a) (N *ᵥ shifted_momentum Ω' b) = 16 * symplectic_form_gaussian_sum_identities a b :=
    fun a b => by
    rw [card_le_two_pow_threshold, sc]
    ring
  have ho := theta_transform_property s' t.is_K c1 (differentiable_pi.1 t.diff 0)
  simp only [hΨ, one_smul] at ho c1 exponential_size_bound product_le_exponential
  have four : ∀ x : phase_space_pair (Fin g), (4⁻¹ : ℝ) • 4 • x = x := fun x => by
    rw [smul_comm]
    exact scalar_mul_cancel_real four_ne_zero x
  refine ⟨Ω', _, G.comap (Ψ.toAddEquiv.toAddMonoidHom.prodMap (AddMonoidHom.id _)), s', ho,
    fun l hl x => ?_, fun x hx => exponential_size_bound x ((h.fst _).1 hx), fun n hn => ?_⟩
  · rw [smul_add, four, map_add, q_bracket_bound _ (product_le_exponential l hl), Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      gaussian_exp_identity t.is_K, c1, bilinear_smul_left, mul_assoc]
    congr 2
    push_cast
    ring
  obtain ⟨U, d, hU⟩ := ev_negation_identity (4 * n) (by omega)
  obtain ⟨u1, primrec_snd_unpair⟩ := lattice_decomposition_via_linear_map h (by omega) fun a ha => (hU a ha).1
  have r : ∀ a, n • a ∈ lattice_subgroup_generated_by_integer_cast g → (4 * n) • (4⁻¹ : ℝ) • a ∈ lattice_subgroup_generated_by_integer_cast g := fun a ha => by
    rwa [smul_comm, mul_smul, four]
  refine ⟨Ψ.symm.toLinearMap ∘ₗ U, d, ⟨fun l hl => exponential_size_bound _ (by simpa using u1 l hl), fun x hx => ?_,
    fun a ha => ⟨?_, fun b hb => ?_⟩⟩, fun a ha => by
      simpa using (hU a (by rw [mul_smul]; exact nsmul_mem ha 4)).1⟩
  · obtain ⟨l, l1, y, parameter_y_at_least_one, e⟩ := primrec_snd_unpair _ (product_le_exponential x hx)
    exact ⟨l, l1, Ψ.symm y, exponential_size_bound _ (by simpa using parameter_y_at_least_one), Ψ.injective (by
      simpa [-nsmul_eq_mul] using e)⟩
  · have := congrFun (hU _ (r a ha)).2.1 0
    rw [gauss_sum_eval_scaled, gauss_kernel_twist, show scale_lattice_point (0 : pair_of_fin_functions (Fin g) 4) = 0 by
      ext <;> simp [scale_lattice_point], smul_smul] at this
    simpa [symplectic_form_gaussian_sum_identities, complex_exp_zero, mul_assoc] using this
  · have := (hU _ (r a ha)).2.2 _ (r b hb)
    change _ = complex_exponential_factor (real_bilinear_form_from_matrix H _ _) at this
    rw [← Ψ.apply_symm_apply (U _), ← Ψ.apply_symm_apply (U ((4⁻¹ : ℝ) • b)), c1] at this
    simp only [map_smul, bilinear_smul_left, bilinear_smul_right] at this
    convert this using 2
    · congr 1
      push_cast
      ring
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      push_cast
      ring

end multivariate_polynomial_homogeneous.gaussian_sum_identities.galois_equivariance_lattice

end

section
open multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.galois_equivariance_lattice

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : intermediate_field_Q_galois_automorphisms_alg_closure}
  {e : alg_closure_Q →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (phase_space_pair (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × phase_space_pair (Fin g))}
variable {Ω' : Matrix (Fin g) (Fin g) ℂ} {F : phase_space_pair (Fin g) → ℂ}

theorem torsion_element_has_multiple_in_lattice {a : phase_space_pair (Fin g)} (h : rational_phase_space_point a) :
    ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ lattice_subgroup_generated_by_integer_cast g :=
  let ⟨m, l, a, b⟩ := h
  ⟨m, a, mem_lattice_iff_exists_l.2 ⟨l, by rw [← b, Nat.cast_smul_eq_nsmul]⟩⟩

theorem existence_of_nonvanishing_theta (s : valid_kahler_potential Ω) (σ : RingAut ℂ) :
    ∃ (Ω' : _) (F : phase_space_pair (Fin g) → ℂ), valid_kahler_potential Ω' ∧
    oscillatory_integrand_class Ω' 1 F ∧ (∀ l ∈ lattice_subgroup_generated_by_integer_cast g, ∀ x,
      F (x + 4 • l) = complex_exponential_factor (4 * symplectic_form_gaussian_sum_identities x l) * F x) ∧
    (∃ x, rational_phase_space_point x ∧ F x ≠ 0) ∧ ∀ n, n ≠ 0 → ∃ U, lattice_map_condition Ω σ F n U := by
  obtain ⟨Ω', F, Γ, s', h, p, z, k⟩ := existence_of_transformed_theta s σ
  obtain ⟨a, a1, a2⟩ :=
    dense_nonvanishing_set.exists_mem_open
    (isOpen_ne_fun s.theta_analytic_one.gaussian_integral_continuous
    (continuous_const (y := 0))) (Function.ne_iff.1 s.theta_nonzero_gaussian_sum_identities)
  obtain ⟨m, m0, hm⟩ := torsion_element_has_multiple_in_lattice a1
  have deg_lex_monomial_order : ∀ {n : ℕ} (k : ℕ) {a}, n • a ∈ lattice_subgroup_generated_by_integer_cast g → (k * n) • a ∈ lattice_subgroup_generated_by_integer_cast g :=
    fun k a e => by
    rw [mul_smul]
    exact nsmul_mem e k
  obtain ⟨U₀, d₀, ⟨u1, -, primrec_snd_unpair⟩, witt_vector_generator_root_height_bounds_3_2⟩ := k (m * (4 * m)) (by positivity)
  have e0 := (primrec_snd_unpair a (by rw [mul_comm]; exact deg_lex_monomial_order _ hm)).1
  have ne : (d₀ • F) (U₀ a) ≠ 0 := e0 ▸ (map_ne_zero σ).2 a2
  refine ⟨Ω', d₀ • F, s', h.smul _, fun l hl x => by
    simp only [Pi.smul_apply, p l hl, smul_eq_mul]; ring,
    ⟨_, (mem_lattice_iff_exists_l.1 (u1 _ hm)).elim fun l e => ⟨m, l, m0, by
      rw [e, map_nsmul, Nat.cast_smul_eq_nsmul]⟩, ne⟩, fun n n0 => ?_⟩
  obtain ⟨U, d, ⟨v1, v2, v3⟩, bound_g_by_beta_J⟩ := k (n * (m * (4 * m))) (by positivity)
  obtain ⟨c, rfl⟩ : ∃ c, a = (4 * m) • c := ⟨_, (scalar_mul_cancel_real (by omega) a).symm⟩
  rw [← mul_smul] at hm
  have l1 := z (U c - U₀ c) (by simpa using sub_mem (bound_g_by_beta_J c (deg_lex_monomial_order n hm)) (witt_vector_generator_root_height_bounds_3_2 c hm))
  have e1 := (v3 ((4 * m) • c) (deg_lex_monomial_order n (by
    rw [smul_comm]; exact nsmul_mem hm _))).1
  obtain ⟨i, hi⟩ := pairing_is_integer (u1 _ hm) l1
  rw [show U ((4 * m) • c) = U₀ ((4 * m) • c) + 4 • m • (U c - U₀ c) by
    rw [map_nsmul, map_nsmul, ← mul_smul, smul_sub, add_sub_cancel], e0, Pi.smul_apply,
    Pi.smul_apply, p _ (nsmul_mem l1 m), periodic_mod_two (t := 0) (2 * i) (by
      rw [mul_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, bilinear_smul_left] at hi
      rw [← Nat.cast_smul_eq_nsmul ℝ m, bilinear_smul_right, hi]
      push_cast
      ring), complex_exp_zero, one_mul] at e1
  obtain rfl : d₀ = d := mul_right_cancel₀ (right_ne_zero_of_mul ne) e1
  have h_exists_16 : ∀ {a}, n • a ∈ lattice_subgroup_generated_by_integer_cast g → (n * (m * (4 * m))) • a ∈ lattice_subgroup_generated_by_integer_cast g := fun e => by
    rw [mul_comm]
    exact deg_lex_monomial_order _ e
  refine ⟨U, v1, fun x hx => ?_, fun a ha => ⟨(v3 a (h_exists_16 ha)).1, fun b hb =>
    (v3 a (h_exists_16 ha)).2 b (h_exists_16 hb)⟩⟩
  obtain ⟨l, exponential_size_bound, y, product_le_exponential, e⟩ := v2 x hx
  exact ⟨l, exponential_size_bound, _, nsmul_mem product_le_exponential (m * (4 * m)), by rw [e, smul_smul, mul_assoc 4 n]⟩

theorem translation_eigenvalue_is_sign (s : valid_kahler_potential Ω) (p : ∀ l ∈ lattice_subgroup_generated_by_integer_cast g,
    ∀ x, F (x + 4 • l) = complex_exponential_factor (4 * symplectic_form_gaussian_sum_identities x l) * F x)
    {n : ℕ} (hn : n ≠ 0) {U} (h : lattice_map_condition Ω σ F n U) {b} (hb : b ∈ lattice_subgroup_generated_by_integer_cast g) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ x, n • x ∈ lattice_subgroup_generated_by_integer_cast g → gauss_kernel_twist 1 b F x = ε * F x := by
  obtain ⟨u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := h
  obtain ⟨l, a1, l₂, a2, rfl⟩ := primrec_snd_unpair b hb
  obtain ⟨k, rfl⟩ := mem_lattice_iff_exists_l.1 a1
  refine ⟨(-1) ^ (k.1 ⬝ᵥ k.2), by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; simp,
    fun x hx => ?_⟩
  obtain ⟨a, a3, l₁, a_le_t_minus_invR_times_J_with_Q, e⟩ := primrec_snd_unpair _ hx
  obtain ⟨a, rfl⟩ : ∃ c, a = n • c := ⟨_, (scalar_mul_cancel_real hn a).symm⟩
  obtain rfl : x = U a + 4 • l₁ := nsmul_right_injective hn (by
    simp only [e, smul_add, map_nsmul, smul_smul, mul_comm])
  have c1 := congrArg σ (congrFun (s.theta_shift_sign k) a)
  rw [gauss_kernel_twist, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, Complex.ofReal_one, one_mul,
    (witt_vector_generator_root_height_bounds_3_2 a a3).1,
    (witt_vector_generator_root_height_bounds_3_2 _ (nsmul_mem a1 n)).2 a a3, (witt_vector_generator_root_height_bounds_3_2 _ (by
      rw [smul_add]; exact add_mem a3 (nsmul_mem a1 n))).1, map_add, map_zpow₀, map_neg,
    map_one] at c1
  have m := u1 _ a1
  have double_poly_map := nsmul_mem a2 n
  rw [mul_smul]
  generalize U (cast_integer_to_real_pair k) = β, U a = y, n • l₂ = l₃ at c1 m double_poly_map ⊢
  obtain ⟨i, hi⟩ := pairing_is_integer m a_le_t_minus_invR_times_J_with_Q
  obtain ⟨j, hj⟩ := pairing_is_integer m double_poly_map
  obtain ⟨o, ho⟩ := pairing_is_integer double_poly_map a_le_t_minus_invR_times_J_with_Q
  rw [gauss_kernel_twist, add_add_add_comm, ← smul_add, p _ (add_mem a_le_t_minus_invR_times_J_with_Q double_poly_map), p _ a_le_t_minus_invR_times_J_with_Q,
    mul_left_comm ((-1) ^ _), ← c1,
    ← mul_assoc, ← mul_assoc, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative]
  congr 1
  refine periodic_mod_two (4 * i + 2 * j + 8 * o) ?_
  simp only [← Nat.cast_smul_eq_nsmul ℝ, bilinear_add_left_gaussian_sum_identities, bilinear_add_right_gaussian_sum_identities,
    bilinear_smul_left,
    bilinear_smul_right, hi, hj, ho, bilinear_antisymmetric (a := l₃) (b := y)]
  push_cast
  ring

theorem rational_lattice_map_existence (h : valid_kahler_potential Ω) (σ : RingAut ℂ) :
    ∃ Ω' F, valid_kahler_potential Ω' ∧ is_compatible_with_lattice Ω' (integer_lattice_subgroup _) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : rational_pair_type (Fin g) →ₗ[ℚ] rational_pair_type (Fin g), (∀ l ∈ integer_lattice_subgroup _,
      U l ∈ integer_lattice_subgroup _) ∧ ∀ a, N • a ∈ integer_lattice_subgroup _ →
      σ (gauss_sum_shifted Ω (cast_rat_to_real_pair a)) = F (cast_rat_to_real_pair (U a)) ∧
        ∀ b, N • b ∈ integer_lattice_subgroup _ →
          σ (complex_exponential_factor (rational_symplectic_form a b : ℚ)) = complex_exponential_factor (rational_symplectic_form (U a) (U b) : ℚ) := by
  obtain ⟨Ω', F, s, h1, p, ⟨x, x1, C0prime_lower_bound⟩, k⟩ := existence_of_nonvanishing_theta h σ
  refine ⟨Ω', F, s, ⟨h1, fun b hb => ?_⟩, fun N hN => ?_⟩
  · obtain ⟨m, m0, hm⟩ := torsion_element_has_multiple_in_lattice x1
    refine ⟨gauss_kernel_twist 1 (cast_rat_to_real_pair b) F x / F x, ?_, ?_⟩
    · obtain ⟨U, hU⟩ := k m m0
      obtain ⟨ε, e1, e2⟩ :=
        translation_eigenvalue_is_sign h p m0 hU (image_lattice_equiv.2 hb)
      rwa [e2 x hm, mul_div_cancel_right₀ _ C0prime_lower_bound]
    · refine Continuous.ext_on dense_nonvanishing_set (h1.gauss_kernel_twist s _).gaussian_integral_continuous
        (h1.smul _).gaussian_integral_continuous
        fun y hy => ?_
      obtain ⟨n, n0, hn⟩ := torsion_element_has_multiple_in_lattice hy
      obtain ⟨U, hU⟩ := k (m * n) (by positivity)
      obtain ⟨ε, -, e2⟩ := translation_eigenvalue_is_sign h p (by
        positivity) hU (image_lattice_equiv.2 hb)
      rw [e2 x (by rw [mul_comm, mul_smul]; exact nsmul_mem hm _), mul_div_cancel_right₀ _ C0prime_lower_bound]
      exact e2 y (by rw [mul_smul]; exact nsmul_mem hn _)
  · obtain ⟨U, u1, -, primrec_snd_unpair⟩ := k N hN
    obtain ⟨U', v1, v2⟩ := real_linear_map_rational_lift u1
    have e : ∀ a b : rational_pair_type (Fin g),
      ((rational_symplectic_form a b : ℚ) : ℂ) = (symplectic_form_gaussian_sum_identities (cast_rat_to_real_pair a) (cast_rat_to_real_pair b) : ℝ) :=
      fun a b => by
      simp [symplectic_form_gaussian_sum_identities, rational_symplectic_form, cast_rat_to_real_pair, dotProduct]
    exact ⟨U', v2, fun a ha => ⟨v1 a ▸ (primrec_snd_unpair _ (scalar_mult_lattice_equiv.2 ha)).1, fun b hb => by
      rw [e, e, v1, v1,
        (primrec_snd_unpair _ (scalar_mult_lattice_equiv.2 ha)).2 _ (scalar_mult_lattice_equiv.2 hb)]⟩⟩

theorem torsion_action_trivial_implies_fixed {c E θ} {Φ : field_fixing_subgroup M →* AddMonoid.End
    (rational_pair_type (Fin g) ⧸ integer_lattice_subgroup (Fin g))} (h : embedding_compatibility_gaussian_sum_identities e Ω c E θ)
    (hc : c ≠ 0) (k : galois_action_structure E θ Φ)
    (u : ∃ m, ∀ g : field_fixing_subgroup M, near_identity_exists m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    full_adelic_structure E θ Φ := by
  refine ⟨fun r hr => weil_representation_structure.map_of_injective_2 e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.coefficient_true_branch] using theta_function_satisfies_condition h.sg (r := r) (by
      omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable alg_closure_Q := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ alg_closure_Q := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ alg_closure_Q).trans (by simp))
  obtain ⟨σ, hσ⟩ := complex_automorphism_extending_embedding_v2 e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, parametric_hypotheses_imply_cardinality_bound⟩ := rational_lattice_map_existence h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q =>
    ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [gauss_kernel_twist, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (parametric_hypotheses_imply_cardinality_bound N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.coefficient_true_branch, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end multivariate_polynomial_homogeneous.gaussian_sum_identities.galois_equivariance_lattice

end
