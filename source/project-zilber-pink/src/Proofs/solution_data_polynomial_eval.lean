import Mathlib

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.S
open Matrix MvPolynomial Filter Topology

theorem P_holds_for_algebra_map {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d m => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← h (mem_support_iff.1 m), Finsupp.weight_apply, mul_left_comm]
  simp [Finsupp.sum]

theorem diophantine_union {A κ : Type} [Finite κ] (P : A → MvPolynomial κ ℂ) :
    ∃ T : Set A, T.Finite ∧ ∀ x a, eval x (P a) ≠ 0 → ∃ a ∈ T, eval x (P a) ≠ 0 := by
  obtain ⟨s, a, b⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (Ideal.span (Set.range P)))
  obtain ⟨T, -, c, d⟩ := s.finite_toSet.exists_subset_finite_image_eq (Set.image_univ.symm ▸ a : _ ⊆ P '' Set.univ)
  refine ⟨T, c, fun x u h => by_contra fun n => h ((b.le.trans (Ideal.span_le.2 ?_ : _ ≤ RingHom.ker (eval x)))
    (Ideal.subset_span ⟨u, rfl⟩))⟩
  rw [← d]
  rintro _ ⟨v, m, rfl⟩
  exact by_contra fun k => n ⟨v, m, k⟩

theorem det_adjugate_in_subalgebra {Z κ : Type} [Fintype κ] [DecidableEq κ] {𝓡 : Subalgebra ℂ (Z → ℂ)} {F : Z → Matrix κ κ ℂ}
    (h : ∀ i j, (F · i j) ∈ 𝓡) : (fun z => (F z).det) ∈ 𝓡 ∧ ∀ i j, (fun z => (F z).adjugate i j) ∈ 𝓡 := by
  let M : Matrix κ κ 𝓡 := of fun i j => ⟨_, h i j⟩
  let φ := fun z => (Pi.evalRingHom (fun _ => ℂ) z).comp 𝓡.val.toRingHom
  exact ⟨(congrArg (· ∈ 𝓡) (funext fun z => (φ z).map_det M)).mp M.det.2, fun i j =>
    (congrArg (· ∈ 𝓡) (funext fun z => congrFun (congrFun ((φ z).map_adjugate M) i) j)).mp (M.adjugate i j).2⟩

section
variable {E κ : Type} {𝒮 : Subring ((E → ℂ) × (E → ℂ))} {σ : ℂ →+* ℂ} (c : ∀ a : ℂ, (fun _ => a, fun _ => σ a) ∈ 𝒮)
include c
theorem computable_pred_mem_list {U U' : κ → E → ℂ} (h : ∀ j, (U j, U' j) ∈ 𝒮) (R : MvPolynomial κ ℂ) :
    (fun q => eval₂ (.id ℂ) (U · q) R, fun q => eval₂ σ (U' · q) R) ∈ 𝒮 := by
  induction R using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C]; exact c a
  | add P Q a b => simp only [eval₂_add]; exact add_mem a b
  | mul_X P i a => simp only [eval₂_mul, eval₂_X]; exact mul_mem a (h i)
theorem det_product_in_relation {n N : ℕ} {F F' : E → Matrix (Fin n) (Fin N) ℂ} (h : ∀ i a, ((F · i a), (F' · i a)) ∈ 𝒮)
    (L : Matrix (Fin N) (Fin n) ℂ) : (fun q => (L * F q).det, fun q => (L.map σ * F' q).det) ∈ 𝒮 := by
  have e : ∀ (τ : ℂ →+* ℂ) (M : Matrix (Fin n) (Fin N) ℂ), eval₂ τ (fun j : Fin n × Fin N => M j.1 j.2)
      (of fun i a => ∑ l, C (L i l) * X (l, a)).det = (L.map τ * M).det := fun τ M =>
    ((eval₂Hom τ _).map_det _).trans (congrArg det (Matrix.ext fun i j => by simp [mul_apply]))
  have := computable_pred_mem_list c (fun j : Fin n × Fin N => h j.1 j.2) (of fun i a => ∑ l, C (L i l) * X (l, a)).det
  simp only [e] at this
  exact this
end

structure hermitian_complex_structure (n r : ℕ) where
  poly_q : MvPolynomial (Fin r) ℂ
  lie_adjoint_and_bilinear_forms : MvPolynomial (Fin r) ℂ
  gaussian_sum_period_domain : Fin n → Fin r → MvPolynomial (Fin r) ℂ
  least_value_vanishing : Fin n → Fin n → Fin n → MvPolynomial (Fin r) ℂ
  almost_finite_zeros : Fin n → Fin n → Fin n → MvPolynomial (Fin r) ℂ
variable {n r N : ℕ} (Q : hermitian_complex_structure n r) (α : Fin n → Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin n) (Fin N) ℂ) (k : ℕ)
def matrix_from_vector_analytic_approximation_and_hat_transform {R : Type} [CommRing R] (x : Fin n → R) : Matrix (Fin n) (Fin n) R := ∑ i, x i • (α i).map (Int.cast : ℤ → R)
structure zeta_measure_structure (σ : ℂ →+* ℂ) (t : Fin r → ℂ) (g : Matrix (Fin n) (Fin n) ℂ) (dt : Fin n → Fin r → ℂ)
    (dg : Fin n → Fin n → Fin n → ℂ) (ω : Matrix (Fin N) (Fin n) ℂ → ℂ) : Prop where
  e1 : g.det = eval₂ σ t Q.poly_q
  e2 : ∀ L, (L.map σ * g * B.map σ).det ^ k = eval₂ σ t Q.lie_adjoint_and_bilinear_forms * ω L ^ k
  g_inverse_lipschitz : ∀ a i, ∑ l, g l a * dt l i = eval₂ σ t (Q.gaussian_sum_period_domain a i)
  eventually_property_c_at_top : ∀ a i j, (g.adjugate * of fun i j => ∑ l, g l a * dg l i j) i j = eval₂ σ t (Q.least_value_vanishing a i j)
  bounded_height_and_index_main_implication : ∀ a i j, (g.adjugate * matrix_from_vector_analytic_approximation_and_hat_transform α (g · a) * g) i j = eval₂ σ t (Q.almost_finite_zeros a i j)
variable {Q α B k}

theorem ad_trace_zero {R Z : Type} [CommRing R] (c : ℂ →+* R) (φ : Z → R →+* ℂ) (ψ : R →+* ℂ)
    (T : ∀ a b, (∀ q, φ q a = φ q b) → ψ a = ψ b) (t : Fin r → R) (g : Matrix (Fin n) (Fin n) R) (dt : Fin n → Fin r → R)
    (dg : Fin n → Fin n → Fin n → R) (ω : Matrix (Fin N) (Fin n) ℂ → R) (h : ∀ q, zeta_measure_structure Q α B k ((φ q).comp c) (φ q ∘ t)
      (g.map (φ q)) (fun l i => φ q (dt l i)) (fun l i j => φ q (dg l i j)) (φ q ∘ ω)) :
    zeta_measure_structure Q α B k (ψ.comp c) (ψ ∘ t) (g.map ψ) (fun l i => ψ (dt l i)) (fun l i j => ψ (dg l i j)) (ψ ∘ ω) := by
  have K : ∀ {a b : R} {a' b' : (R →+* ℂ) → ℂ}, (∀ χ : R →+* ℂ, χ a = a' χ) → (∀ χ : R →+* ℂ, χ b = b' χ) →
      (∀ q, a' (φ q) = b' (φ q)) → a' ψ = b' ψ := fun u v w =>
    (u ψ).symm.trans ((T _ _ fun q => (u _).trans ((w q).trans (v _).symm)).trans (v ψ))
  have n0 := fun P (χ : R →+* ℂ) => eval₂_comp_left χ c t P
  have n1 : ∀ χ : R →+* ℂ, ∀ i j, χ (g.adjugate i j) = (g.map χ).adjugate i j := fun χ i j =>
    congrFun (congrFun (χ.map_adjugate g) i) j
  have shift_two : ∀ (L : Matrix (Fin N) (Fin n) ℂ) (χ : R →+* ℂ), χ ((L.map c * g * B.map c).det ^ k) =
      (L.map (χ.comp c) * g.map χ * B.map (χ.comp c)).det ^ k := fun L χ => by
    rw [map_pow, χ.map_det, χ.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
    rfl
  have degree_bound_lower : ∀ L (χ : R →+* ℂ), χ (eval₂ c t Q.lie_adjoint_and_bilinear_forms * ω L ^ k) = eval₂ (χ.comp c) (χ ∘ t) Q.lie_adjoint_and_bilinear_forms * χ (ω L) ^ k := fun L χ => by
    rw [map_mul, map_pow, n0]
  have degree_triple : ∀ a i (χ : R →+* ℂ), χ (∑ l, g l a * dt l i) = ∑ l, g.map χ l a * χ (dt l i) := by simp
  have square_cubic_bound : ∀ a i j (χ : R →+* ℂ), χ ((g.adjugate * of fun i j => ∑ l, g l a * dg l i j) i j) =
      ((g.map χ).adjugate * of fun i j => ∑ l, g.map χ l a * χ (dg l i j)) i j := by simp [mul_apply, n1]
  have triple_product_cubic_bound : ∀ a i j (χ : R →+* ℂ), χ ((g.adjugate * matrix_from_vector_analytic_approximation_and_hat_transform α (g · a) * g) i j) =
      ((g.map χ).adjugate * matrix_from_vector_analytic_approximation_and_hat_transform α (g.map χ · a) * g.map χ) i j := by simp [mul_apply, n1, matrix_from_vector_analytic_approximation_and_hat_transform, Matrix.sum_apply]
  exact ⟨K (fun χ => χ.map_det g) (n0 _) fun q => (h q).e1, fun L => K (shift_two L) (degree_bound_lower L) fun q => (h q).e2 L,
    fun a i => K (degree_triple a i) (n0 _) fun q => (h q).g_inverse_lipschitz a i, fun a i j => K (square_cubic_bound a i j) (n0 _) fun q => (h q).eventually_property_c_at_top a i j,
    fun a i j => K (triple_product_cubic_bound a i j) (n0 _) fun q => (h q).bounded_height_and_index_main_implication a i j⟩

theorem transpose_2 {E : Type} {𝒮 : Subring ((E → ℂ) × (E → ℂ))} {σ : ℂ →+* ℂ} (c : ∀ a : ℂ, (fun _ => a, fun _ => σ a) ∈ 𝒮)
    {X : Set E} {q' : E} (T : ∀ a ∈ 𝒮, (∀ q ∈ X, a.1 q = 0) → a.2 q' = 0) {t t' : Fin r → E → ℂ}
    {g g' : Fin n → Fin n → E → ℂ} {dt x_calc_value : Fin n → Fin r → E → ℂ} {dg height_bound_transfer_abstract : Fin n → Fin n → Fin n → E → ℂ}
    {ω ω' : Matrix (Fin N) (Fin n) ℂ → E → ℂ} (h1 : ∀ i, (t i, t' i) ∈ 𝒮) (h2 : ∀ i j, (g i j, g' i j) ∈ 𝒮)
    (h3 : ∀ l i, (dt l i, x_calc_value l i) ∈ 𝒮) (h4 : ∀ l i j, (dg l i j, height_bound_transfer_abstract l i j) ∈ 𝒮) (h5 : ∀ L, (ω L, ω' L) ∈ 𝒮)
    (h : ∀ q ∈ X, zeta_measure_structure Q α B k (.id ℂ) (t · q) (of (g · · q)) (dt · · q) (dg · · · q) (ω · q)) :
    zeta_measure_structure Q α B k σ (t' · q') (of (g' · · q')) (x_calc_value · · q') (height_bound_transfer_abstract · · · q') (ω' · q') :=
  ad_trace_zero (R := 𝒮) (((Pi.constRingHom E ℂ).prod ((Pi.constRingHom E ℂ).comp σ)).codRestrict 𝒮 c)
    (fun q : X => (Pi.evalRingHom (fun _ => ℂ) q.1).comp ((RingHom.fst _ _).comp 𝒮.subtype))
    ((Pi.evalRingHom (fun _ => ℂ) q').comp ((RingHom.snd _ _).comp 𝒮.subtype))
    (fun a b e => sub_eq_zero.1 (T _ (a - b).2 fun q m => sub_eq_zero.2 (e ⟨q, m⟩))) (fun i => ⟨_, h1 i⟩)
    (of fun i j => ⟨_, h2 i j⟩) (fun l i => ⟨_, h3 l i⟩) (fun l i j => ⟨_, h4 l i j⟩) (fun L => ⟨_, h5 L⟩) fun q => h q q.2

variable {t : Fin r → ℂ} {g g' : Matrix (Fin n) (Fin n) ℂ} {dt x_calc_value : Fin n → Fin r → ℂ} {dg height_bound_transfer_abstract : Fin n → Fin n → Fin n → ℂ}
  {ω ω' : Matrix (Fin N) (Fin n) ℂ → ℂ}
theorem zeta_measure_structure.smul {m : ℕ} (h : zeta_measure_structure Q α B k (.id ℂ) t g dt dg ω) (h1 : Q.poly_q.IsHomogeneous (m * n))
    (h2 : Q.lie_adjoint_and_bilinear_forms.IsHomogeneous (k * m * N + 1)) (h3 : ∀ a i, (Q.gaussian_sum_period_domain a i).IsHomogeneous (m + 1))
    (h4 : ∀ a i j, (Q.least_value_vanishing a i j).IsHomogeneous (m * (n + 1))) (h5 : ∀ a i j, (Q.almost_finite_zeros a i j).IsHomogeneous (m * (n + 1)))
    {s : ℂ} (s0 : s ≠ 0) : zeta_measure_structure Q α B k (.id ℂ) (s ^ k • t) (s ^ (k * m) • g) (s ^ k • dt) (s ^ (k * m) • dg) (s⁻¹ • ω) := by
  obtain ⟨e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, bounded_height_and_index_main_implication⟩ := h
  simp only [eval₂_id] at e1 e2 g_inverse_lipschitz eventually_property_c_at_top bounded_height_and_index_main_implication
  refine ⟨?_, fun L => ?_, fun a i => ?_, fun a i j => ?_, fun a i j => ?_⟩ <;> rw [eval₂_id]
  · rw [P_holds_for_algebra_map h1, ← e1, det_smul, Fintype.card_fin]
    ring
  · rw [P_holds_for_algebra_map h2, Matrix.mul_smul, Matrix.smul_mul, det_smul, Fintype.card_fin, mul_pow, e2, Pi.smul_apply, smul_eq_mul,
      mul_pow, inv_pow]
    field_simp
    ring
  · rw [P_holds_for_algebra_map (h3 a i), ← g_inverse_lipschitz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
  all_goals obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.pos.ne'
  · rw [P_holds_for_algebra_map (h4 a i j), ← eventually_property_c_at_top, adjugate_smul]
    simp only [mul_apply, of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Fintype.card_fin,
      Nat.succ_sub_one, Nat.succ_eq_add_one]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l _ => by ring
  · rw [P_holds_for_algebra_map (h5 a i j), ← bounded_height_and_index_main_implication, adjugate_smul, show matrix_from_vector_analytic_approximation_and_hat_transform α (fun l => (s ^ (k * m) • g) l a) = s ^ (k * m) • matrix_from_vector_analytic_approximation_and_hat_transform α (g · a) by
      simp only [matrix_from_vector_analytic_approximation_and_hat_transform, Finset.smul_sum, Matrix.smul_apply, smul_assoc]]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Fintype.card_fin, Nat.succ_sub_one,
      Nat.succ_eq_add_one]
    ring

theorem pointwise_algebraic_independence_and_height_bound (σ : ℂ ≃+* ℂ) (kappa_injective : 0 < k) (S : zeta_measure_structure Q α B k (.id ℂ) t g dt dg ω) (S' : zeta_measure_structure Q α B k σ (σ ∘ t) g' x_calc_value height_bound_transfer_abstract ω')
    (d : g'.det ≠ 0) {A : Matrix (Fin N) (Fin n) ℂ} {F F' : Matrix (Fin n) (Fin N) ℂ} {h : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (mu_is_nonzero : μ ≠ 0) (u : IsUnit h.det) (a0 : A * B = 1) (a1 : ω A = 1) (a2 : A * F' = 1) (a3 : g * B = F * (A * g * B))
    (a_le_t_minus_invR_times_J_with_Q : ∀ L, ω' L = μ * (L.map σ * h⁻¹ * F').det) : ∃ w : Matrix (Fin n) (Fin n) ℂ, w.det = 1 ∧ w * g.map σ = g' ∧
      (∀ x, w * matrix_from_vector_analytic_approximation_and_hat_transform α x = matrix_from_vector_analytic_approximation_and_hat_transform α (w *ᵥ x) * w) ∧ h * w * F.map σ = F' * (A * (h * w * F.map σ)) ∧
      (A * (h * w) * F.map σ).det ^ k = μ ^ k := by
  have S1 : zeta_measure_structure Q α B k σ (σ ∘ t) (g.map σ) _ _ _ :=
    ad_trace_zero (.id ℂ) (fun _ : Unit => .id ℂ) σ (fun a b e => congrArg σ (e ())) t g dt dg ω fun _ => S
  have e := S1.e1.trans S'.e1.symm
  have d1 := (e.trans_ne d).isUnit
  have index_three := congrArg (·.map (σ : ℂ →+* ℂ)) a0
  have card_le_two_pow_T := congrArg (·.map (σ : ℂ →+* ℂ)) a3
  have bound_iterated := S1.e2 A
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), RingHom.coe_coe, Function.comp_apply, a1, map_one,
    one_pow, mul_one] at index_three card_le_two_pow_T bound_iterated
  have bounded_height_and_index_main_implication := fun a => Matrix.ext fun i j => (S1.bounded_height_and_index_main_implication a i j).trans (S'.bounded_height_and_index_main_implication a i j).symm
  generalize g.map σ = G at *
  obtain ⟨w, rfl⟩ : ∃ w, g' = w * G := ⟨g' * G⁻¹, (nonsing_inv_mul_cancel_right _ _ d1).symm⟩
  have w_of_EE_identity : w.det = 1 := mul_right_cancel₀ d1.ne_zero (by rw [← det_mul, ← e, one_mul])
  have m0 : (A.map σ * G * B.map σ).det ≠ 0 := (isUnit_det_of_left_inverse (B := A.map σ * G⁻¹ * F.map σ) (by
    rw [Matrix.mul_assoc _ (F.map σ), ← card_le_two_pow_T, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ d1, index_three])).ne_zero
  have key : ∀ L : Matrix (Fin N) (Fin n) ℂ, (L * (h * w * F.map σ)).det ^ k = μ ^ k * (L * F').det ^ k := fun L => by
    have := S'.e2 ((L * h).map σ.symm)
    rw [a_le_t_minus_invR_times_J_with_Q, ← bound_iterated] at this
    simp only [Matrix.map_map, RingHom.coe_coe, Function.comp_def, RingEquiv.apply_symm_apply, Matrix.map_id'] at this
    rw [Matrix.mul_assoc _ (w * G), Matrix.mul_assoc w, card_le_two_pow_T, mul_nonsing_inv_cancel_right _ _ u, ← Matrix.mul_assoc w,
      ← Matrix.mul_assoc (L * h), det_mul, mul_pow, mul_comm, mul_pow] at this
    simpa only [Matrix.mul_assoc] using mul_left_cancel₀ (pow_ne_zero k m0) this
  have matrix_right_inverse := key A
  rw [a2, det_one, one_pow, mul_one] at matrix_right_inverse
  refine ⟨w, w_of_EE_identity, rfl, fun x => ?_, ?_, by rwa [Matrix.mul_assoc]⟩
  · have : ∀ a, w * matrix_from_vector_analytic_approximation_and_hat_transform α (G · a) = matrix_from_vector_analytic_approximation_and_hat_transform α ((w * G) · a) * w := fun a => by
      have := congrArg (w * G * · * G⁻¹) (bounded_height_and_index_main_implication a)
      simp only [← mul_assoc, mul_adjugate, mul_assoc w G G.adjugate, ← e, Matrix.smul_mul, Matrix.mul_smul, one_mul,
        mul_one, mul_nonsing_inv_cancel_right _ _ d1] at this
      exact smul_right_injective _ d1.ne_zero this
    have l : ∀ (M : Matrix (Fin n) (Fin n) ℂ) b, matrix_from_vector_analytic_approximation_and_hat_transform α (M *ᵥ b) = ∑ a, b a • matrix_from_vector_analytic_approximation_and_hat_transform α (M · a) := fun M b => by
      simp only [matrix_from_vector_analytic_approximation_and_hat_transform, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul, mul_comm]
      exact Finset.sum_comm
    obtain ⟨b, rfl⟩ : ∃ b, x = G *ᵥ b := ⟨G⁻¹ *ᵥ x, by rw [mulVec_mulVec, mul_nonsing_inv _ d1, one_mulVec]⟩
    simp only [mulVec_mulVec, l, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, this]
  generalize h * w * F.map σ = W at *
  have m1 : (A * W).det ≠ 0 := fun z => pow_ne_zero k mu_is_nonzero (by rw [← matrix_right_inverse, z, zero_pow kappa_injective.ne'])
  rw [← Matrix.mul_assoc, ← sub_eq_zero, ← Matrix.one_mul W, ← Matrix.mul_assoc, Matrix.mul_one, ← Matrix.sub_mul]
  have ackermann_bound_by_A : (1 - F' * A) * F' = 0 := by rw [Matrix.sub_mul, Matrix.mul_assoc, a2, Matrix.one_mul, Matrix.mul_one, sub_self]
  generalize 1 - F' * A = Y at ackermann_bound_by_A
  funext i
  have : cramer (A * W)ᵀ (Y i ᵥ* W) = 0 := funext fun j => by
    have := key (A.updateRow j (Y i))
    rw [updateRow_mul, updateRow_mul, det_eq_zero_of_row_eq_zero (A := (A * F').updateRow _ _) j fun l => by
      rw [updateRow_self]
      exact congrFun (congrFun ackermann_bound_by_A i) l, zero_pow kappa_injective.ne', mul_zero] at this
    exact (cramer_transpose_apply _ _ j).trans (eq_zero_of_pow_eq_zero this)
  have z := mulVec_cramer (A * W)ᵀ (Y i ᵥ* W)
  rw [this, mulVec_zero, det_transpose] at z
  exact (smul_eq_zero.1 z.symm).resolve_left m1

end almost_complex_lattice_automorphic.galois_descent_framework.S
