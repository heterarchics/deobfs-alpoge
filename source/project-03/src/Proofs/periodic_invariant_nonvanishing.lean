import Proofs.theta_weighted_homogeneity

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N M k m : ℕ} {F G G' : V ν → ℂ}

structure periodic_invariant_function (m : ℕ) (Ω : Matrix ν ν ℂ) (G : V ν → ℂ) : Prop where
  gaussians_is_gaussian : structure_differentiable_at_zero Ω 1 G
  period : ∀ l, alg_ev_map 1 ((m : ℝ) • energy_vector l) G = G
  h_periodic_invariance : ∀ u, alg_ev_map 1 (energy_vector (u, 0)) G = G

theorem shift_operators_commute (l l' : (ν → ℤ) × (ν → ℤ)) (G : V ν → ℂ) :
    alg_ev_map 1 (energy_vector l) (alg_ev_map 1 (energy_vector l') G) = alg_ev_map 1 (energy_vector l') (alg_ev_map 1 (energy_vector l) G) := by
  rw [gaussian_shift_composition, gaussian_shift_composition, add_comm, sym_antisymmetric_theta_exponential_symmetry (energy_vector l), sym_of_embed_pair_formula, ex_periodic_mod_two (l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1)]
  push_cast
  ring

theorem periodic_invariant_function.even_m_vanishing_second_component [NeZero m] (hG : periodic_invariant_function m Ω G) (h : symmetric_positive_definite_imaginary Ω) (hm : Even m) {b : connected_decomposition_group_action ν m}
    (hb : P b G ≠ 0) : b.2 = 0 := by
  obtain ⟨c, hc⟩ := theta_projection_eigenvalue h hm hG.gaussians_is_gaussian hG.period b
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hb
  funext i
  have e : alg_ev_map 1 (energy_vector (Pi.single i 1, 0)) (P b G) = P b G := by
    rw [P, sum_compat]
    exact Finset.sum_congr rfl fun c _ => by rw [S, smul_compat_theta_exponential_symmetry, smul_compat_theta_exponential_symmetry, shift_operators_commute, hG.h_periodic_invariance]
  have e₁ := congrFun e w
  rw [hc] at hw e₁
  rw [alg_ev_map, Pi.smul_apply, theta_quasi_periodicity_complex_exponential_fundamentals h, smul_eq_mul, Pi.smul_apply, smul_eq_mul] at e₁
  have e₂ : ex ((1 : ℝ) * sym (energy_vector (Pi.single i 1, 0)) w) * ex (-(sym (energy_vector (Pi.single i 1, 0)) w : ℝ)) = 1 := by
    rw [← ex_add_periodic_function_fourier, Complex.ofReal_one, one_mul, add_neg_cancel, ex_zero]
  obtain ⟨z, hz⟩ := ex_eq_one_implies_integer_complex_exponential_fundamentals (r := sym (scaled_base_point b) (energy_vector (Pi.single i 1, 0))) (mul_right_cancel₀ hw (by
    simp only [dotProduct_zero, zpow_zero, one_mul, Pi.smul_apply, smul_eq_mul] at e₁ ⊢
    linear_combination e₁ - ex ((2 * sym (scaled_base_point b) (energy_vector (Pi.single i 1, 0)) : ℝ) : ℂ) * c * alg_ev_map 1 (scaled_base_point b) (gaussian_lattice_product Ω) w * e₂))
  rw [embedding_first_component] at hz
  simp only [sym, dotProduct_zero, dotProduct_single, mul_one, zero_sub, scaled_base_point] at hz
  have m₀ : (m : ℝ) ≠ 0 := NeZero.ne _
  have e₃ : ((b.2 i : ℕ) : ℝ) = m * -z := by
    field_simp at hz
    linear_combination -hz
  have e₄ : ((b.2 i : ℕ) : ℤ) = m * -z := by exact_mod_cast e₃
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e₄⟩) (b.2 i).2)

theorem periodic_invariant_function.vanishing_on_rational_slice_implies_zero_at_origin (hG : periodic_invariant_function m Ω G) (hG' : periodic_invariant_function m Ω G') (h : symmetric_positive_definite_imaginary Ω) (hm : Even m)
    (m₀ : m ≠ 0) (G₀ : G ≠ 0) (hz : ∀ u v : ν → ℤ, G (fun i => u i / m, fun i => v i) = 0) : G' 0 = 0 := by
  have := NeZero.mk m₀
  have m₁ : (m : ℝ) ≠ 0 := NeZero.ne _
  have card : (Fintype.card (connected_decomposition_group_action ν m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((theta_projection_sum_identity (m := m) (F := G)).trans_ne (smul_ne_zero card G₀))
  obtain ⟨c, hc⟩ := theta_projection_eigenvalue h hm hG.gaussians_is_gaussian hG.period b
  have hP : ∀ u : ν → ℤ, P b G (fun i => u i / m, 0) = 0 := fun u => by
    rw [P, Finset.sum_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    have e : ((fun i => u i / m, 0) : V ν) + energy_vector (up d) =
        (fun i => (((u + (m : ℤ) • (up d).1) i : ℤ) : ℝ) / m, fun i => ((up d).2 i : ℝ)) := by
      ext i
      · simp only [energy_vector, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
      · simp [energy_vector]
    simp only [S, alg_ev_map, Pi.smul_apply, e, hz, mul_zero, smul_zero]
  refine (smul_eq_zero.1 ((congrFun (theta_projection_sum_identity (m := m) (F := G')) 0).symm.trans ?_)).resolve_left card
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun b' _ => by_contra fun hb' => hb' ?_
  obtain ⟨c', hc'⟩ := theta_projection_eigenvalue h hm hG'.gaussians_is_gaussian hG'.period b'
  have e : ((fun i => ((up b').1 - (up b).1) i / m, 0) : V ν) + scaled_base_point b = 0 + scaled_base_point b' := by
    ext i
    · simp [scaled_base_point, up, sub_div]
    · simp [scaled_base_point, hG.even_m_vanishing_second_component h hm hb, hG'.even_m_vanishing_second_component h hm (Function.ne_iff.2 ⟨0, hb'⟩)]
  have e' := hP ((up b').1 - (up b).1)
  rw [hc] at hb e'
  rw [Pi.smul_apply, alg_ev_map, e, smul_eq_zero_iff_right (left_ne_zero_of_smul hb), mul_eq_zero_iff_left (ex_never_zero_periodic_function_fourier _)] at e'
  rw [hc', Pi.smul_apply, alg_ev_map, e', mul_zero, smul_zero]

omit [DecidableEq ν] in
theorem periodic_eigenform_structure.scaled_function_is_periodic_invariant (hF : periodic_eigenform_structure N Ω k F) (N₀ : N ≠ 0) (k₀ : k ≠ 0) :
    periodic_invariant_function (k * N ^ 2) ((k * N ^ 2 : ℂ) • Ω) fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) := by
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₁ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have key : ∀ (y : V ν) l, ((N : ℝ) • y.1, (k * N : ℝ)⁻¹ • y.2) = (N : ℝ) • energy_vector l →
      (alg_ev_map 1 y fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2)) = fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) :=
    fun y l e => funext fun a => by
      rw [← congrFun (hF.period l) _, ← e]
      simp only [alg_ev_map, sym, Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      push_cast
      congr 2
      field_simp
  obtain ⟨f, f₁, f₂⟩ := hF.gaussians_is_gaussian
  refine ⟨⟨fun z => f ((k * N : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩,
    fun l => key _ (((k * N ^ 2 : ℕ) : ℤ) • l.1, l.2) ?_, fun u => key _ (u, 0) ?_⟩
  · have e : affine_transform Ω ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) = (k * N : ℂ)⁻¹ • affine_transform ((k * N ^ 2 : ℂ) • Ω) a := by
      simp only [affine_transform, real_to_complex_smul, mulVec_smul, smul_mulVec, smul_add, smul_smul]
      push_cast
      congr 2
      field_simp
    simp only [f₂, e, real_to_complex_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · ext i
    · simp [energy_vector]
    · simp only [energy_vector, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
  · ext i <;> simp [energy_vector]

theorem periodic_eigenform_structure.nonvanishing_at_lattice_point (hF : periodic_eigenform_structure N Ω k F) (h : symmetric_positive_definite_imaginary Ω) (hN : Even N) (M₀ : M ≠ 0) (hM : N * k ∣ M)
    (F₀ : F ≠ 0) : ∃ l, F (scaled_lattice_vector_matrix_quadratic_forms_2 M l) ≠ 0 := by
  obtain ⟨j, rfl⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have k₀ : k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have j₂ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  have h' : symmetric_positive_definite_imaginary ((k * N ^ 2 : ℂ) • Ω) := ⟨h.1.smul _, by
    convert h.2.smul (a := (k * N ^ 2 : ℝ)) (by positivity) using 1
    ext u v
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, ← Complex.im_ofReal_mul]
    push_cast
    rfl⟩
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (evaluation_nonzero_hensel_lift_main_2 h hN N₀ 0)
  have hF' := (theta_weighted_homogeneous h hN b).pow k
  rw [mul_one] at hF'
  by_contra! hz
  have e := (hF.scaled_function_is_periodic_invariant N₀ k₀).vanishing_on_rational_slice_implies_zero_at_origin (hF'.scaled_function_is_periodic_invariant N₀ k₀) h'
    ((hN.pow_of_ne_zero two_ne_zero).mul_left _) (by positivity)
    (fun e => F₀ (funext fun a => by
      simpa only [smul_inv_smul₀ N₂, inv_smul_smul₀ (mul_ne_zero k₂ N₂), Pi.zero_apply] using
        congrFun e ((N : ℝ)⁻¹ • a.1, (k * N : ℝ) • a.2)))
    fun u v => (congrArg F (by
      ext i <;> simp only [scaled_lattice_vector_matrix_quadratic_forms_2, energy_vector, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] <;> push_cast <;>
        field_simp)).trans (hz ((j : ℤ) • (u, v)))
  simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, Pi.pow_apply] at e
  exact pow_ne_zero k hb e

theorem periodic_eigenform_structure.nonvanishing_of_factorial_divisibility (hF : periodic_eigenform_structure N Ω k F) (h : symmetric_positive_definite_imaginary Ω) (hN : Even N) (M₀ : M ≠ 0) {K : ℕ}
    (hM : N * K.factorial ∣ M) (hk : k ≤ K) (F₀ : F ≠ 0) : ∃ l, F (scaled_lattice_vector_matrix_quadratic_forms_2 M l) ≠ 0 := by
  obtain rfl | k₀ := k.eq_zero_or_pos
  · obtain ⟨b, hb⟩ := Function.ne_iff.1 (evaluation_nonzero_hensel_lift_main_2 h hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) 0)
    have hb' := theta_weighted_homogeneous h hN b
    exact ((hF.mul hb').nonvanishing_at_lattice_point h hN M₀ ((mul_dvd_mul_left N (one_dvd _)).trans hM)
      (hF.gaussians_is_gaussian.mul_T_ne_zero h hb'.gaussians_is_gaussian F₀ (Function.ne_iff.2 ⟨0, hb⟩))).imp fun l => left_ne_zero_of_mul
  · exact hF.nonvanishing_at_lattice_point h hN M₀ ((mul_dvd_mul_left N (Nat.dvd_factorial k₀ hk)).trans hM) F₀

end matrix_quadratic_forms
