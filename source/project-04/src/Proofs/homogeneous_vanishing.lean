import Proofs.kaehler_derivation_smoothness
import Proofs.homogeneous_vanishing_ideal

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

theorem algebraic_extension_from_vanishing (Y : presentation_data_descent_data_frobenius_lifting k K) {y : Fin (Y.M + 1) → ℂ}
    (hy : ∀ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e → aeval Y.x G = 0 →
      aeval y G = 0) {b : Fin (Y.M + 1)} (hb : y b ≠ 0) :
    ∃ φ : Y.invert_coordinate b →ₐ[k] ℂ, ∀ (P : MvPolynomial (Fin (Y.M + 1)) k) (w : Y.invert_coordinate b),
      (w : K) = aeval (fun i => Y.x i / Y.x b) P → φ w = aeval (fun i => y i / y b) P := by
  let π : MvPolynomial (Fin (Y.M + 1)) k →ₐ[k] Y.invert_coordinate b :=
    aeval fun i => ⟨Y.x i / Y.x b, div_x_b_mem_fractional_ideal Y b i⟩
  have h_pi_aeval : ∀ p, ((π p : Y.invert_coordinate b) : K) = aeval (fun i => Y.x i / Y.x b) p := by
    intro p
    change (Y.invert_coordinate b).val (π p) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hπ : Function.Surjective π := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ (aeval (R := k) fun i => Y.x i / Y.x b).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact ha
    obtain ⟨p, hp⟩ := ha'
    exact ⟨p, Subtype.ext ((h_pi_aeval p).trans hp)⟩
  set z : Fin (Y.M + 1) → ℂ := fun i => y i / y b with hz
  have hzy : z = (y b)⁻¹ • y := by
    funext i
    simp [z, div_eq_inv_mul]
  have hle : RingHom.ker π ≤ RingHom.ker (aeval (R := k) z) := by
    have h1 : RingHom.ker π = RingHom.ker (aeval (R := k) fun i => Y.x i / Y.x b) := by
      ext p
      simp only [RingHom.mem_ker, ← h_pi_aeval]
      exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
    rw [h1, formally_smooth_jacobian.kernel_normalized_eval_ideal _ _ (Y.x_ne b), Ideal.span_le]
    rintro G hG
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hG with rfl | ⟨⟨e, hG⟩, hx0⟩
    · simp [z, div_self hb]
    · rw [hzy, formally_smooth_jacobian.homogeneous_eval_scaling_formally_smooth_jacobian hG, hy G e hG hx0, mul_zero]
  let χ : Y.invert_coordinate b →ₐ[k] ℂ := (Ideal.Quotient.liftₐ _ (aeval z) hle).comp
    (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom
  have hχ : ∀ p, χ (π p) = aeval z p := by
    intro p
    have : (Ideal.quotientKerAlgEquivOfSurjective hπ).symm (π p) = Ideal.Quotient.mk _ p := by
      rw [AlgEquiv.symm_apply_eq]
      rfl
    change Ideal.Quotient.liftₐ _ (aeval z) hle
      ((Ideal.quotientKerAlgEquivOfSurjective hπ).symm (π p)) = _
    rw [this]
    rfl
  refine ⟨χ, fun P w hw => ?_⟩
  have : w = π P := Subtype.ext (hw.trans (h_pi_aeval P).symm)
  rw [this, hχ]

theorem homogeneous_eval_relation (Y : presentation_data_descent_data_frobenius_lifting k K) {y : Fin (Y.M + 1) → ℂ} {b : Fin (Y.M + 1)}
    (hb : y b ≠ 0) {φ : Y.invert_coordinate b →ₐ[k] ℂ}
    (hφ : ∀ (P : MvPolynomial (Fin (Y.M + 1)) k) (w : Y.invert_coordinate b),
      (w : K) = aeval (fun i => Y.x i / Y.x b) P → φ w = aeval (fun i => y i / y b) P)
    {F : MvPolynomial (Fin (Y.M + 1)) k} {e : ℕ} (hF : F.IsHomogeneous e) (w : Y.invert_coordinate b)
    (hw : (w : K) = aeval Y.x F / Y.x b ^ e) : aeval y F = y b ^ e * φ w := by
  have log_height_division_bound : ∀ {L : Type} [Field L] [Algebra k L] (v : Fin (Y.M + 1) → L),
      aeval (fun i => v i / v b) F = (v b)⁻¹ ^ e * aeval v F := by
    intro L _ _ v
    have : (fun i => v i / v b) = (v b)⁻¹ • v := by
      funext i
      simp [div_eq_inv_mul]
    rw [this, formally_smooth_jacobian.homogeneous_eval_scaling_formally_smooth_jacobian hF]
  have hw' : (w : K) = aeval (fun i => Y.x i / Y.x b) F := by
    rw [hw, log_height_division_bound, inv_pow, div_eq_inv_mul]
  rw [hφ F w hw', log_height_division_bound, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb, one_pow, one_mul]

theorem factor_through_prime_ideal (Y : presentation_data_descent_data_frobenius_lifting k K) {b : Fin (Y.M + 1)} (φ : Y.invert_coordinate b →ₐ[k] ℂ)
    (q : PrimeSpectrum (Y.invert_coordinate b)) (hq : RingHom.ker φ ≤ q.asIdeal) :
    ∃ ψ : localization_subring_at_prime Y b q →+* ℂ, ∀ w : Y.invert_coordinate b,
      ψ ⟨w, ring_element_in_localization Y b q w.2⟩ = φ w := by
  classical
  have kernel_nonzero : ∀ s : Y.invert_coordinate b, s ∉ q.asIdeal → φ s ≠ 0 := fun s hs h0 =>
    hs (hq ((RingHom.mem_ker).2 h0))
  have key : ∀ (v : K) (s s' a a' : Y.invert_coordinate b), s ∉ q.asIdeal → s' ∉ q.asIdeal →
      (s : K) * v = a → (s' : K) * v = a' → φ a / φ s = φ a' / φ s' := by
    intro v s s' a a' hs hs' ha ha'
    have h : a * s' = a' * s := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, ← ha, ← ha']
      ring
    rw [div_eq_div_iff (kernel_nonzero s hs) (kernel_nonzero s' hs'), ← map_mul, ← map_mul, h]
  have hmem : ∀ v : localization_subring_at_prime Y b q, ∃ s : Y.invert_coordinate b, s ∉ q.asIdeal ∧ (s : K) * v ∈ Y.invert_coordinate b :=
    fun v => v.2
  choose s hs ha using hmem
  have complex_sign_to_zmod2 : ∀ (v : localization_subring_at_prime Y b q) (t c : Y.invert_coordinate b), t ∉ q.asIdeal → (t : K) * v = c →
      φ ⟨_, ha v⟩ / φ (s v) = φ c / φ t := fun v t c ht hc =>
    key v (s v) t ⟨_, ha v⟩ c (hs v) ht rfl hc
  have h1 : (1 : Y.invert_coordinate b) ∉ q.asIdeal := q.asIdeal.ne_top_iff_one.mp q.isPrime.ne_top
  refine ⟨{ toFun := fun v => φ ⟨_, ha v⟩ / φ (s v)
            map_one' := ?_
            map_mul' := ?_
            map_zero' := ?_
            map_add' := ?_ }, ?_⟩
  · rw [complex_sign_to_zmod2 1 1 1 h1 (by simp), map_one, div_one]
  · intro v u
    have transcendence_basis_implies_intermediate_field_generation : s v * s u ∉ q.asIdeal := fun h =>
      (q.isPrime.mem_or_mem h).elim (hs v) (hs u)
    rw [complex_sign_to_zmod2 (v * u) (s v * s u) (⟨_, ha v⟩ * ⟨_, ha u⟩) transcendence_basis_implies_intermediate_field_generation (by
      simp only [Subalgebra.coe_mul, Subring.coe_mul]; ring)]
    rw [map_mul, map_mul, mul_div_mul_comm]
  · rw [complex_sign_to_zmod2 0 1 0 h1 (by simp), map_zero, zero_div]
  · intro v u
    have transcendence_basis_implies_intermediate_field_generation : s v * s u ∉ q.asIdeal := fun h =>
      (q.isPrime.mem_or_mem h).elim (hs v) (hs u)
    rw [complex_sign_to_zmod2 (v + u) (s v * s u) (s u * ⟨_, ha v⟩ + s v * ⟨_, ha u⟩) transcendence_basis_implies_intermediate_field_generation (by
      simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subring.coe_add]; ring)]
    rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ (kernel_nonzero _ (hs v)) (kernel_nonzero _ (hs u))]
    ring
  · intro w
    change φ ⟨_, ha _⟩ / φ (s _) = φ w
    rw [complex_sign_to_zmod2 _ 1 w h1 (by simp), map_one, div_one]

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule
