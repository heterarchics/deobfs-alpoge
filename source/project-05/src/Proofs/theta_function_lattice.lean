import Proofs.galois_descent_criterion
import Proofs.integrality_cardinality_bound
import Proofs.lattice_index_linear_independence

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g)} {T : phase_space_pair (Fin c) →ₗ[ℝ] phase_space_pair
    (Fin g)} {Λ : AddSubgroup (phase_space_pair (Fin g))}

private theorem two_differentiable (h : valid_kahler_potential Ω) (N : ℕ) :
    Differentiable ℂ (gauss_sum_full_term N Ω) :=
  differentiableOn_univ.1 (analytic_on_power_hermitian (E := Fin g →
    ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) N).differentiableOn

private theorem theta_multiplication_identity (t x y : ℂ) (m : ℕ) :
    complex_exponential_factor t * x * (complex_exponential_factor t * y) ^ m = complex_exponential_factor ((m + 1) * t) * (x * y ^ m) := by
  rw [mul_pow, add_mul, is_additive_to_multiplicative, one_mul, complex_exponential_factor, complex_exponential_factor, ← Complex.exp_nat_mul,
    mul_left_comm (m : ℂ)]
  ring

private theorem product_expansion_in_theta_basis (h : valid_kahler_potential Ω) (hN : Even N) (N₀ : N ≠ 0) :
    ∃ m : ℕ, ∀ b b', ∃ u : pair_of_fin_functions (Fin g) N → ℂ,
    ∀ z, gauss_sum_full_term 2 Ω z b * gauss_sum_full_term 2 Ω z b' ^ m = ∑ i,
      u i * gauss_sum_full_term N Ω z i := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((m : ℂ) + 1) * 2 ^ 2 = N ^ 2 := by
    obtain ⟨k, rfl⟩ := hN
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 2 (show k ≠ 0 by omega))
    refine ⟨m, ?_⟩
    rw [← Nat.cast_succ, ← hm]
    push_cast
    ring
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have N₂ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have e (a b b') : gauss_sum_eval_scaled 2 Ω a b * gauss_sum_eval_scaled 2 Ω a b' ^ m =
      complex_exponential_factor (N ^ 2 * (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a)) * (gauss_sum_full_term 2 Ω
        (shifted_momentum Ω a) b * gauss_sum_full_term 2 Ω (shifted_momentum Ω a) b' ^ m) := by
    simp only [h.gaussian_expansion, Pi.smul_apply, smul_eq_mul,
      theta_multiplication_identity]
    rw [← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm]
  refine ⟨m, fun b b' => ?_⟩
  have d (b) : Differentiable ℂ fun z => gauss_sum_full_term 2 Ω ((N : ℂ)⁻¹ • z) b :=
    differentiable_pi.1 ((two_differentiable h 2).comp (by fun_prop)) b
  obtain ⟨u, hu⟩ :=
    h.decompose_f_as_coset_sum (F := fun x =>
    gauss_sum_eval_scaled 2 Ω ((N : ℝ)⁻¹ • x) b * gauss_sum_eval_scaled 2 Ω ((N : ℝ)⁻¹ • x) b' ^ m) hN N₀
    ⟨_, (d b).mul ((d b').pow m), fun a => by
      simp only [e, bilinear_form_smul_gaussian_sum_identities, Prod.smul_fst, complex_map_smul, smul_dotProduct,
        dotProduct_smul, smul_eq_mul,
        Pi.mul_apply, Pi.pow_apply]
      push_cast
      congr 2
      field_simp⟩ fun l => funext fun a => by
      simp only [gauss_kernel_twist, smul_add, inv_smul_smul₀ N₁,
        h.gaussian_shift_even even_two, Pi.smul_apply, smul_eq_mul, theta_multiplication_identity]
      rw [← mul_assoc, ← is_additive_to_multiplicative, ← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm,
        bilinear_smul_left, bilinear_smul_left,
        bilinear_antisymmetric]
      convert one_mul _
      convert complex_exp_zero
      push_cast
      field_simp
      ring
  obtain ⟨P, hP⟩ := h.hermitian_positive_definite_diagonalization
  refine ⟨u, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  have k := congrFun hu ((N : ℝ) • a)
  simp only [inv_smul_smul₀ N₁, e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at k
  refine mul_left_cancel₀ (complex_exp_never_zero _) (hP ▸ k.trans ?_)
  rw [Finset.mul_sum, hP]
  exact Finset.sum_congr rfl fun i _ =>
    (congrArg _ (congrFun (h.gaussian_expansion N a) i)).trans
      (mul_left_comm _ _ _)

theorem theta_spanning_property_matrix_quadratic_forms (h : valid_kahler_potential Ω) (hN : Even N) (N₀ : N ≠ 0) :
    theta_structure_matrix_quadratic_forms (gauss_sum_full_term N Ω) (lattice_from_matrix_cols Ω) := by
  obtain ⟨P, hP⟩ := h.hermitian_positive_definite_diagonalization
  have e : ∀ a,
    gauss_sum_full_term N Ω (P a) = complex_exponential_factor
    (-((N : ℂ) ^ 2 * (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a))) • gauss_sum_eval_scaled N Ω a := fun a => by
    rw [h.gaussian_expansion, smul_smul, ← is_additive_to_multiplicative, neg_add_cancel,
      complex_exp_zero, one_smul, hP]
  have ne : ∀ z, gauss_sum_full_term N Ω z ≠ 0 := fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (complex_exp_never_zero _) (h.even_degree_nonvanishing hN N₀ a)
  obtain ⟨m, hm⟩ := product_expansion_in_theta_basis h hN N₀
  refine ⟨two_differentiable h N, ne, fun z t κ k => ?_, fun z w =>
    ⟨fun ⟨κ, k⟩ => ?_, fun k => ?_⟩,
    (two_2 h).compact⟩
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((two_2 h).ne_zero z)
    have b₁ : gauss_sum_full_term 2 Ω z b' ^ m ≠ 0 := pow_ne_zero _ b₀
    refine h.fderiv_proportionality_implies_zero_direction (z := z)
      (c := κ - m * gauss_sum_full_term 2 Ω z b' ^ (m - 1) * fderiv ℂ
      (gauss_sum_full_term 2 Ω) z t b' / gauss_sum_full_term 2 Ω z b' ^ m)
      (funext fun b => ?_)
    obtain ⟨u, hu⟩ := hm b b'
    have d₁ := hasDerivAt_pi.1 (has_deriv_at_complex_shift_gaussian_sum_identities (two_differentiable h 2) z 0
      t)
    have d₂ := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_pi.1 (has_deriv_at_complex_shift_gaussian_sum_identities (two_differentiable h N) z 0 t)
        i).const_mul (u i)
    simp only [← hu] at d₂
    have d₃ := d₂.unique ((d₁ b).fun_mul ((d₁ b').fun_pow m))
    simp only [add_zero, zero_smul, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ,
      ← Finset.mul_sum, ← hu] at d₃
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -d₃
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((two_2 h).ne_zero w)
    have key (b) :
      gauss_sum_full_term 2 Ω z b * gauss_sum_full_term 2 Ω z b' ^ m = κ *
      (gauss_sum_full_term 2 Ω w b * gauss_sum_full_term 2 Ω w b' ^ m) := by
      obtain ⟨u, hu⟩ := hm b b'
      simp only [hu, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ, Finset.mul_sum]
    have b₁ : gauss_sum_full_term 2 Ω z b' ^ m ≠ 0 := right_ne_zero_of_mul (key b' ▸ mul_ne_zero
      (fun o => ne z (by rw [k, o, zero_smul])) (mul_ne_zero b₀ (pow_ne_zero _ b₀)))
    refine ((two_2 h).fibre z w).1
      ⟨κ * gauss_sum_full_term 2 Ω w b' ^ m / gauss_sum_full_term 2 Ω z b' ^ m, funext fun b =>
      ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff b₁, key]
    ring
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨l, hl⟩ := orbit_membership_via_lattice.1 k
    rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
    rw [e, e, ← hl, h.gaussian_shift_even hN, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (complex_exp_never_zero _)]⟩

theorem isometry_embedding_x.lattice_image_theta_relation (sym_implies : valid_kahler_potential Ω) (h : isometry_embedding_x Ω Ω' T) (hN : Even N)
    (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, ∃ l', T (δ • cast_integer_to_real_pair l) = cast_integer_to_real_pair l') : ∃ f L, theta_structure_matrix_quadratic_forms f L ∧
      (∀ a, shifted_momentum Ω' a ∈ L ↔ ∃ l, T a = (N : ℝ) • cast_integer_to_real_pair l) ∧ ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧
        f (shifted_momentum Ω' a) = κ • lift_to_away_den N Ω (T a) := by
  obtain ⟨P, hP⟩ := sym_implies.hermitian_positive_definite_diagonalization
  obtain ⟨Q, hQ⟩ := h.symmetric_implies.hermitian_positive_definite_diagonalization
  obtain ⟨A, hA⟩ := h.linear
  have E := theta_spanning_property_matrix_quadratic_forms sym_implies hN N₀
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let B : (Fin c → ℂ) →L[ℂ] (Fin g → ℂ) := (N : ℂ)⁻¹ • A.mulVecLin.toContinuousLinearMap
  have hB (a) : B (shifted_momentum Ω' a) = shifted_momentum Ω ((N : ℝ)⁻¹ • T a) := by
    rw [bilinear_form_smul_gaussian_sum_identities, hA]
    simp [B]
  have mem (a) : B (shifted_momentum Ω' a) ∈ lattice_from_matrix_cols Ω ↔ ∃ l, T a = (N : ℝ) • cast_integer_to_real_pair l := by
    rw [hB, orbit_membership_via_lattice, ← hP]
    exact exists_congr fun l => by rw [P.injective.eq_iff, eq_inv_smul_iff₀ N₁, eq_comm]
  refine ⟨gauss_sum_full_term N Ω ∘ B, (lattice_from_matrix_cols Ω).comap B.toLinearMap.toAddMonoidHom,
    ⟨E.differentiable.comp B.differentiable, fun z => E.ne_zero _, fun z t κ k => ?_, fun z w => ?_,
      Q '' Metric.closedBall 0 (N * δ), (isCompact_closedBall _ _).image Q.continuous, fun z => ?_⟩,
        mem,
    fun a => ⟨(complex_exponential_factor ((N : ℂ) ^ 2 * (embed_real_to_complex_gaussian_sum_identities ((N : ℝ)⁻¹ • T a).1 ⬝ᵥ shifted_momentum Ω
      ((N : ℝ)⁻¹ • T a))))⁻¹,
      inv_ne_zero (complex_exp_never_zero _), ?_⟩⟩
  · rw [fderiv_comp z (E.differentiable _) B.differentiableAt, B.fderiv] at k
    obtain ⟨a, rfl⟩ := Q.surjective t
    have e : B (Q a) = 0 := E.fderiv_condition _ _ _ k
    rw [hQ, hB, ← hP, P.map_eq_zero_iff, smul_eq_zero_iff_right (inv_ne_zero N₁)] at e
    have e' := h.form a (-a.2, a.1)
    rw [e] at e'
    simp only [symplectic_form_gaussian_sum_identities, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg,
      sub_neg_eq_add, sub_zero] at e'
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Q.map_eq_zero_iff.2 (Prod.ext (dotProduct_self_eq_zero.1 (by linarith))
      (dotProduct_self_eq_zero.1 (by linarith)))
  · exact (E.fibre _ _).trans (by rw [← map_sub]; rfl)
  · obtain ⟨a, rfl⟩ := Q.surjective z
    have p : (0 : ℝ) < N * δ := by positivity
    obtain ⟨a, rfl⟩ : ∃ a', ((N : ℝ) * δ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨Q (((N : ℝ) * δ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))),
      ⟨_, ?_, rfl⟩, ?_⟩
    · have hx : ∀ x : Fin c → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      exact mul_le_of_le_one_right p.le (max_le (hx _) (hx _))
    · obtain ⟨l, hl⟩ := exponent (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋)
      rw [← map_sub, hQ]
      refine (mem _).2 ⟨l, ?_⟩
      rw [← hl, ← map_smul, ← smul_sub, mul_smul, Nat.cast_smul_eq_nsmul ℝ δ]
      refine congrArg (fun y => T ((N : ℝ) • δ • y)) ?_
      ext i <;> simp [cast_integer_to_real_pair]
  · rw [Function.comp_apply, hB, eq_inv_smul_iff₀ (complex_exp_never_zero _),
      ← sym_implies.gaussian_expansion]
    funext b
    rw [equals_matrix_quadratic_forms sym_implies, gauss_sum_eval_scaled, smul_inv_smul₀ N₁]

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix MvPolynomial

variable {g c N δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g)} {T : phase_space_pair (Fin c) →ₗ[ℝ] phase_space_pair
    (Fin g)}

noncomputable def preimage_lattice_subgroup (T : phase_space_pair (Fin c) →ₗ[ℝ] phase_space_pair (Fin g)) :
    AddSubgroup (phase_space_pair (Fin c)) :=
  (integer_span_subgroup g).comap T.toAddMonoidHom

theorem mem_preimage_lattice_iff {a : phase_space_pair (Fin c)} :
    a ∈ preimage_lattice_subgroup T ↔ ∃ l, T a = cast_integer_to_real_pair l :=
  exists_congr fun _ => eq_comm

namespace isometry_embedding_x

theorem preimage_lattice_contained_in_full (h : isometry_embedding_x Ω Ω' T) : preimage_lattice_subgroup T ≤ integer_span_subgroup c :=
  fun a ⟨l, hl⟩ =>
  (h.integral a l hl.symm).imp fun _ => Eq.symm

theorem scaled_lattice_in_preimage_and_factorization (h : isometry_embedding_x Ω Ω' T) (he : projection_onto_lattice Ω e) (δ₀ : δ ≠ 0)
    (bounded_degree_polynomial_representation_height_integrality_etale_results : ∀ l, ∃ l', δ • e (cast_integer_to_real_pair l) = cast_integer_to_real_pair l')
      (range : LinearMap.range T = LinearMap.range e) :
    (∀ l, δ • cast_integer_to_real_pair l ∈ preimage_lattice_subgroup T) ∧ ∀ b ∈ dual_lattice (preimage_lattice_subgroup T), ∃ l,
      T b = e (cast_integer_to_real_pair l) := by
  let D := ((integer_span_subgroup g).map (δ • e).toAddMonoidHom).comap T.toAddMonoidHom
  have le (y) (hy : y ∈ D) : ∃ l, y = cast_integer_to_real_pair l := by
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hy
    exact (bounded_degree_polynomial_representation_height_integrality_etale_results l).elim fun l' hl' => h.integral y l' (hl.symm.trans hl')
  have key {x} (hx : lattice_pairing_integer_def D x) : δ • x ∈ preimage_lattice_subgroup T := by
    refine mem_preimage_lattice_iff.2 (integral_pairing_implies_lattice_membership_matrix_quadratic_forms_3 fun l => ?_)
    obtain ⟨a, ha⟩ := range.ge ⟨δ • cast_integer_to_real_pair l, rfl⟩
    obtain ⟨y, hy⟩ := range.le ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := hx a ⟨_, ⟨l, rfl⟩, (map_nsmul e δ _).symm.trans ha.symm⟩
    refine ⟨-n, ?_⟩
    rw [← h.form, ha, ← he.adjoint, ← hy, he.idempotent, hy, ← Nat.cast_smul_eq_nsmul ℝ,
      bilinear_smul_right] at hn
    rw [bilinear_antisymmetric, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, bilinear_smul_left,
      hn, Int.cast_neg]
  refine ⟨fun l => key fun y hy => (le y hy).elim fun l' k =>
    ⟨_, k ▸ bilinear_on_lattice_components l l'⟩, fun b hb => ?_⟩
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ :=
    integral_pairing_implies_lattice_membership_gen le (x := δ • b) fun x hx => (hb _ (key hx)).elim fun n hn => ⟨-n, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, bilinear_smul_right] at hn ⊢
    rw [bilinear_antisymmetric, mul_neg, hn, Int.cast_neg]⟩
  exact ⟨l, nsmul_right_injective δ₀ (hl.trans (map_nsmul T δ b)).symm⟩

theorem zmodq_module_extension (sym_implies : valid_kahler_potential Ω) (h : isometry_embedding_x Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0)
    (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • cast_integer_to_real_pair l ∈ preimage_lattice_subgroup T) (L : (pair_of_fin_functions (Fin g) N →
      ℂ) →ₗ[ℂ] (Option (Option (Fin c)) → ℂ)) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (tower_exponent_bound_matrix_quadratic_forms c N * (integer_span_subgroup c).relIndex
        (dual_lattice (preimage_lattice_subgroup T))) ∧
      ∀ a, eval (L (lift_to_away_den N Ω (T a))) Q = 0 := by
  have J₀ := (relative_index_squared_bound δ₀ h.preimage_lattice_contained_in_full exponent).1
  obtain ⟨R, hR, hi⟩ := homogeneous_vanishing_height.linear_independent_homogeneous_powers (κ := Option (Fin c))
    (((c + 1) * N ^ 2) ^ c * (integer_span_subgroup c).relIndex (dual_lattice (preimage_lattice_subgroup T)))
  rw [Fintype.card_option, Fintype.card_fin] at hR
  rw [tower_exponent_bound_matrix_quadratic_forms, mul_assoc]
  refine homogeneous_vanishing_height.dependent_homogeneous_polynomial_existence (fun a => L (lift_to_away_den N Ω (T a))) hR hi fun hi => ?_
  have form (u) :=
    periodic_function_structure.eval (N := N) (Ω := Ω) (x := fun a => L (lift_to_away_den N Ω a)) (w := 1) (fun v => by
    have e : (fun a => L (lift_to_away_den N Ω a) v) =
        ∑ b, (fun _ => L (fun j => if b = j then 1 else 0) v) * fun a => lift_to_away_den N Ω a b := by
      funext x
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp [mul_comm]
    rw [e]
    exact Finset.sum_induction _ _ (fun _ _ => periodic_function_structure.add) periodic_function_structure.zero_2 fun b _ =>
      (periodic_function_structure.const _).mul (is_periodic sym_implies hN b)) (hR u)
  obtain ⟨A, hA⟩ := h.linear
  have e := cardinality_bound_for_independent_functions h.symmetric_implies hN N₀ (mul_ne_zero c.succ_ne_zero (mul_ne_zero
    (by positivity : ((c + 1) * N ^ 2) ^ c ≠ 0) J₀)) δ₀ h.preimage_lattice_contained_in_full exponent
    (fun u => by
      simpa only [Fintype.prod_unique] using oscillatory_integrand_class.finset_prod_x h.symmetric_implies (α := Unit)
        (fun _ => sym_implies) (fun _ => (form u).gaussians_is_gaussian)
        (fun _ => T) (fun _ => A) (fun _ => hA) fun a b => by rw [Fintype.sum_unique, h.form])
    (fun u l hl => funext fun a => by
      obtain ⟨m, hm⟩ := mem_preimage_lattice_iff.1 hl
      rw [← congrFun ((form u).period m) (T a)]
      simp only [gauss_kernel_twist, map_add, map_smul, hm, ← h.form]) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin,
    mul_right_comm c.succ,
    mul_pow _ (_ * _), mul_right_comm, ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) c.succ_ne_zero)

theorem relative_index_bound_lattice_preimage_index_bounds_3 (sym_implies : valid_kahler_potential Ω) (h : isometry_embedding_x Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0)
    (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • cast_integer_to_real_pair l ∈ preimage_lattice_subgroup T) {S : Set (phase_space_pair (Fin g) →
      ℂ)} (hS : ∀ F ∈ S, periodic_function_structure N Ω 1 F)
    {H : AddSubgroup (phase_space_pair (Fin c))} (hH : ∀ a, a ∈ H ↔ ∀ F ∈ S,
      F (T ((N : ℝ) • a)) = 0) (le : preimage_lattice_subgroup T ≤ H)
    (finite : (preimage_lattice_subgroup T).relIndex H ≠ 0) : (preimage_lattice_subgroup T).relIndex H ≤
      tower_exponent_bound_matrix_quadratic_forms c N * (integer_span_subgroup c).relIndex (dual_lattice (preimage_lattice_subgroup T)) := by
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  obtain ⟨f, L, embeds, hL, hf⟩ :=
    h.lattice_image_theta_relation sym_implies hN N₀ δ₀ fun l => mem_preimage_lattice_iff.1 (exponent l)
  obtain ⟨P, hP⟩ := h.symmetric_implies.hermitian_positive_definite_diagonalization
  let φ : phase_space_pair (Fin c) →+ (Fin c → ℂ) ⧸ L := (QuotientAddGroup.mk' L).comp
    (P.toLinearEquiv.toAddMonoidHom.comp (DistribSMul.toAddMonoidHom _ (N : ℝ)))
  have hφ (a) : φ a = (shifted_momentum Ω' ((N : ℝ) • a) : (Fin c → ℂ) ⧸ L) := hP ▸ rfl
  have ker : φ.ker = preimage_lattice_subgroup T := AddSubgroup.ext fun a => by
    simp only [AddMonoidHom.mem_ker, hφ, QuotientAddGroup.eq_zero_iff, hL, map_smul,
      mem_preimage_lattice_iff,
      smul_right_inj N₁]
  have surjective_cover (z) : ∃ a, z = shifted_momentum Ω' ((N : ℝ) • a) :=
    ⟨(N : ℝ)⁻¹ • P.symm z, by simp [N₁, ← hP]⟩
  have card : (preimage_lattice_subgroup T).relIndex H = Nat.card (H.map φ) :=
    ker ▸ AddSubgroup.relIndex_ker ..
  have fin : (H.map φ : Set ((Fin c → ℂ) ⧸ L)).Finite := Nat.finite_of_card_ne_zero (card ▸ finite)
  refine (card.trans (Set.ncard_eq_toFinset_card _ fin)).trans_le (embeds.plus_two_bounded_by_l (fun M => ?_)
    (S := {s | (fun a => s ⬝ᵥ lift_to_away_den N Ω a) ∈ S}) fun z => ?_)
  · refine (h.zmodq_module_extension sym_implies hN N₀ δ₀ exponent M).imp fun Q hQ => ⟨hQ.1, hQ.2.1, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := surjective_cover z
    obtain ⟨κ, -, hκ⟩ := hf ((N : ℝ) • a)
    rw [hκ, map_smul, eval_homogeneous_smul_matrix_quadratic_forms hQ.2.1, hQ.2.2, mul_zero]
  · obtain ⟨a, rfl⟩ := surjective_cover z
    obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := hf ((N : ℝ) • a)
    rw [Set.Finite.mem_toFinset, ← hφ, SetLike.mem_coe, ← AddSubgroup.mem_comap,
      AddSubgroup.comap_map_eq, ker,
      sup_eq_left.2 le, hH, hκ]
    simp only [dotProduct_smul, smul_eq_zero_iff_right infinite_place_coefficient_data]
    refine ⟨fun k s hs => k _ hs, fun k F hF => ?_⟩
    obtain ⟨s, hs⟩ := sym_implies.decompose_f_as_coset_sum hN N₀ (F := F) (by
      simpa using (hS F hF).gaussians_is_gaussian) (by simpa using (hS F hF).period)
    obtain rfl : F = fun a => s ⬝ᵥ lift_to_away_den N Ω a :=
      hs.trans (funext fun a => by simp [dotProduct, equals_matrix_quadratic_forms sym_implies])
    exact k s hF

end isometry_embedding_x

theorem final_conclusion_matrix_quadratic_forms_3 : main_projection_statement := by
  intro g N Ω H S sym_implies hN N₀ hS hH
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have closed : IsClosed (H : Set (phase_space_pair (Fin g))) := by
    rw [show (H : Set _) = ⋂ F ∈ S, {x | F x = 0} from Set.ext fun x => by simp [hH]]
    exact isClosed_biInter fun F hF => isClosed_eq (hS F hF).gaussians_is_gaussian.gaussian_integral_continuous continuous_const
  have period (l) : (N : ℝ) • cast_integer_to_real_pair l ∈ H := (hH _).2 fun F hF => by
    simpa [gauss_kernel_twist, complex_exp_never_zero, (hH _).1 H.zero_mem F hF] using congrFun
      ((hS F hF).period l) 0
  let W : Submodule ℝ (phase_space_pair (Fin g)) :=
    { carrier := {v | ∀ t : ℝ, t • v ∈ H}
      add_mem' := fun {a b} ha hb t => smul_add t a b ▸ add_mem (ha t) (hb t)
      zero_mem' := fun t => by simp
      smul_mem' := fun s v boolean_component_weight t => (smul_smul t s v).symm ▸ boolean_component_weight _ }
  obtain ⟨e, he, hW⟩ := projection_onto_invariant_submodule sym_implies W fun v boolean_component_weight w hw t => (hH _).2 fun F hF =>
    structure_differentiable_at_zero.vanishing_under_complex_rotation_matrix_quadratic_forms_3 (hS F hF).gaussians_is_gaussian hw (fun s => (hH _).1 (boolean_component_weight s) F hF) t
  have mem (x) : e x ∈ H := one_smul ℝ (e x) ▸ (hW _).1 (he.idempotent x) 1
  have low (l) : (N : ℝ) • (cast_integer_to_real_pair l - e (cast_integer_to_real_pair l)) ∈ H := by
    rw [smul_sub, ← map_smul]
    exact sub_mem (period l) (mem _)
  obtain ⟨δ, δ₀, hδ⟩ := he.idempotent_discrete_scaling fun K hK => by
    refine ((closed_subgroup_no_lines_compact_finite (H := H ⊓ e.ker.toAddSubgroup)
      (closed.inter e.ker.closed_of_finiteDimensional) (fun v boolean_component_weight =>
        ((hW v).2 fun t => (boolean_component_weight t).1).symm.trans ?_)
      (hK.image (continuous_const_smul (N : ℝ)))).preimage (smul_right_injective _ N₁).injOn).subset
        ?_
    · simpa using (boolean_component_weight 1).2
    · rintro _ ⟨k, l, rfl⟩
      exact ⟨⟨low l, by simp [he.idempotent]⟩, _, k, rfl⟩
  have bounded_degree_polynomial_representation_height_integrality_etale_results (l) :
    ∃ l', δ • (LinearMap.id - e : _ →ₗ[ℝ] _) (cast_integer_to_real_pair l) = cast_integer_to_real_pair l' :=
    (hδ l).elim fun l' hl =>
    ⟨(δ : ℤ) • l + (-1 : ℤ) • l', by
      rw [lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, ← hl]
      simp [sub_eq_add_neg, Nat.cast_smul_eq_nsmul]⟩
  obtain ⟨c, hc, Ω', T, hT, range⟩ := he.idempotent_complement_idempotent.range_preserving_linear_map sym_implies δ₀ bounded_degree_polynomial_representation_height_integrality_etale_results
  obtain ⟨exponent, dual⟩ := hT.scaled_lattice_in_preimage_and_factorization he.idempotent_complement_idempotent δ₀ bounded_degree_polynomial_representation_height_integrality_etale_results range
  let H' := H.comap ((N : ℝ) • T).toAddMonoidHom
  have le : preimage_lattice_subgroup T ≤ H' := fun a ⟨l, hl⟩ => (congrArg ((N : ℝ) • · ∈ H) hl).mp (period l)
  have finite := relative_index_nonzero_matrix_quadratic_forms_3 δ₀ (H := H')
    (closed.preimage ((N : ℝ) • T).continuous_of_finiteDimensional) (fun v boolean_component_weight => by
      obtain ⟨y, hy⟩ := range.le ⟨v, rfl⟩
      have zero : T v = 0 :=
        ((hW _).2 fun t => by simpa [H', smul_smul, N₁] using boolean_component_weight (t * (N : ℝ)⁻¹)).symm.trans
        (by simp [← hy, he.idempotent])
      have form (b) : symplectic_form_gaussian_sum_identities v b = 0 := by
        rw [← hT.form, zero, bilinear_antisymmetric, bilinear_form_zero_right_gaussian_sum_identities, neg_zero]
      ext i
      · simpa [symplectic_form_gaussian_sum_identities] using form (0, Pi.single i 1)
      · simpa [symplectic_form_gaussian_sum_identities] using form (Pi.single i 1, 0)) le exponent
  have upper := hT.relative_index_bound_lattice_preimage_index_bounds_3 sym_implies hN N₀ δ₀ exponent hS (H := H') (fun a => by
    rw [map_smul]; exact hH _) le finite
  obtain ⟨J₀, lower⟩ := relative_index_squared_bound δ₀ hT.preimage_lattice_contained_in_full exponent
  replace lower := lower.trans (AddSubgroup.relIndex_le_of_le_right (L := H')
    (fun b hb => (dual b hb).elim fun l hl => (congrArg ((N : ℝ) • · ∈ H) hl).mpr (low l)) finite)
  have bound : (preimage_lattice_subgroup T).relIndex H' ≤ tower_exponent_bound_matrix_quadratic_forms g N ^ 2 := by
    refine upper.trans
      ((Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right ((sq _).symm.trans_le (lower.trans upper))
      (Nat.pos_of_ne_zero J₀))).trans ((sq _).symm.trans_le ?_))
    unfold tower_exponent_bound_matrix_quadratic_forms
    gcongr
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨e, he, mem, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := range.ge ⟨(N : ℝ)⁻¹ • x, rfl⟩
  replace ha : (N : ℝ) • T a = x - e x := by simp [ha, smul_sub, N₁]
  obtain ⟨d, hd⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero finite) bound
  obtain ⟨l, hl⟩ :=
    mem_preimage_lattice_iff.1 (nsmul_mem ((preimage_lattice_subgroup T).nsmul_relIndex_mem (K := H')
    ((congrArg (· ∈ H) ha).mpr (sub_mem hx (mem x)))) d)
  exact ⟨l, by rw [← ha, ← hl, hd, mul_nsmul, map_nsmul, map_nsmul, smul_comm (N : ℝ),
    smul_comm (N : ℝ)]⟩

end matrix_quadratic_forms

end
