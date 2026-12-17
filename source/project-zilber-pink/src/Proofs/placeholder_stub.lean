import Proofs.analytic_convergence_rigidity
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.placeholder_stub
open Matrix
theorem trivial_placeholder_theorem_placeholder_stub : algebra_isomorphism_extension := by
  intro F K ι Λ _ _ _ n a a' l l' B matrix_from_element_and_half h1 h2 h3 h4
  let μ : sq_matrix n F →ₐ[F] sq_matrix n K := (Algebra.ofId F K).mapMatrix
  have tr : ∀ x, (μ x).trace = algebraMap F K x.trace := fun x => (map_sum (algebraMap F K) _ _).symm
  have m1 : ∀ b ∈ B, μ b ∈ matrix_from_element_and_half := Submodule.span_le (p := (matrix_from_element_and_half.restrictScalars F).comap μ.toLinearMap) |>.2 (by
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩)
  have k : ∀ φ : Module.Dual F B, ∃ t t' : sq_matrix n K →ₗ[K] K, (∀ b : B, t (μ b) = algebraMap F K (φ b)) ∧
      ∀ i j, t' (a' i) = t (μ (a i)) ∧ t' (a' i * a' j) = t (μ (a i * a j)) := fun φ => by
    induction FiniteDimensional.mem_span_of_iInf_ker_le_ker (K := φ)
      (L := fun m => traceLinearMap _ F F ∘ₗ LinearMap.mulLeft F (l m) ∘ₗ B.subtype) fun b m => by
        rw [show b = 0 from Subtype.ext (h2 _ b.2 ((Submodule.mem_iInf _).1 m))]
        exact zero_mem _ using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨m, rfl⟩ := h
      have e : ∀ x, (μ (l m) * μ x).trace = algebraMap F K (l m * x).trace := fun x => by rw [← map_mul, tr]
      exact ⟨traceLinearMap _ K K ∘ₗ LinearMap.mulLeft K (μ (l m)), traceLinearMap _ K K ∘ₗ LinearMap.mulLeft K (l' m),
        fun b => e b, fun i j => ⟨(h4 m i j).1.trans (e _).symm, (h4 m i j).2.trans (e _).symm⟩⟩
    | zero => exact ⟨0, 0, fun _ => (map_zero _).symm, fun _ _ => ⟨rfl, rfl⟩⟩
    | add _ _ _ _ p q =>
      obtain ⟨⟨t, t', p, p'⟩, s, s', q, q'⟩ := And.intro p q
      exact ⟨t + s, t' + s', fun b => by simp only [LinearMap.add_apply, p, q, map_add], fun i j => by
        simp only [LinearMap.add_apply, p' i j, q' i j, and_self]⟩
    | smul c _ _ p =>
      obtain ⟨t, t', p, p'⟩ := p
      exact ⟨algebraMap F K c • t, algebraMap F K c • t', fun b => by
        simp only [LinearMap.smul_apply, p, smul_eq_mul, map_mul], fun i j => by
          simp only [LinearMap.smul_apply, p' i j, and_self]⟩
  obtain ⟨P, Q, p1, p2, two_pow_le_ack_three⟩ : ∃ P Q : Module.End K (sq_matrix n K), (∀ x, P x ∈ matrix_from_element_and_half) ∧ (∀ b ∈ B, P (μ b) = μ b) ∧
      ∀ i j, Q (a' i) = P (μ (a i)) ∧ Q (a' i * a' j) = P (μ (a i * a j)) := by
    let β := Module.finBasis F B
    choose t t' t1 t2 using fun i => k (β.coord i)
    refine ⟨∑ i, (t i).smulRight (μ (β i)), ∑ i, (t' i).smulRight (μ (β i)), fun x => ?_, fun b m => ?_, fun i j => ?_⟩
    · rw [LinearMap.sum_apply]
      exact sum_mem fun i _ => matrix_from_element_and_half.smul_mem _ (m1 _ (β i).2)
    · have := congrArg (μ.toLinearMap ∘ₗ B.subtype) (β.sum_repr ⟨b, m⟩)
      rw [map_sum] at this
      rw [LinearMap.sum_apply]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans this
      rw [LinearMap.smulRight_apply, t1 i ⟨b, m⟩, algebraMap_smul, map_smul]
      rfl
    · simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, fun k => (t2 k i j).1, fun k => (t2 k i j).2, and_self]
  have a1 : ∀ i, a i ∈ B := fun i => Submodule.subset_span ⟨i, rfl⟩
  have pow_four_le_two_pow : ∀ x ∈ matrix_from_element_and_half, P x = x := Submodule.span_le (p := LinearMap.eqLocus P LinearMap.id) |>.2 (by
    rintro _ ⟨i, rfl⟩
    exact p2 _ (a1 i))
  have ad_H_is_diagonalizable : ∀ x ∈ matrix_from_element_and_half, (1 - P + Q * P) x = Q x := fun x m => by simp [pow_four_le_two_pow x m]
  have hecke_Hv_satisfies_condition : ∀ i, (1 - P + Q * P) (a' i) = μ (a i) := fun i => by rw [ad_H_is_diagonalizable _ (h3 i), (two_pow_le_ack_three i i).1, p2 _ (a1 i)]
  have trace_zero_sl2_subalgebra : Function.Surjective ⇑(1 - P + Q * P) := fun x => by
    obtain ⟨y, e⟩ := Submodule.span_le (p := LinearMap.range (1 - P + Q * P)) |>.2 (by
      rintro _ ⟨i, rfl⟩
      exact ⟨_, hecke_Hv_satisfies_condition i⟩) (p1 x)
    exact ⟨y + (x - P x), by rw [map_add, e]; simp [pow_four_le_two_pow _ (p1 x)]⟩
  have weight_div_mul_left : matrix_from_element_and_half * matrix_from_element_and_half ≤ matrix_from_element_and_half := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact (map_mul μ _ _ ▸ m1 _ (h1 i j) : μ (a i) * μ (a j) ∈ matrix_from_element_and_half)
  let ψ := (LinearEquiv.ofBijective _ ⟨OrzechProperty.injective_of_surjective_endomorphism _ trace_zero_sl2_subalgebra, trace_zero_sl2_subalgebra⟩).symm
  have q_bracket_bound : ∀ i, ψ (μ (a i)) = a' i := fun i => (LinearEquiv.symm_apply_eq _).2 (hecke_Hv_satisfies_condition i).symm
  refine ⟨ψ, q_bracket_bound, fun b m b' m' => ?_⟩
  induction m, m' using Submodule.span_induction₂ with
  | mem_mem _ _ p q =>
    obtain ⟨⟨i, rfl⟩, j, rfl⟩ := And.intro p q
    show ψ (μ _ * μ _) = ψ (μ _) * ψ (μ _)
    rw [q_bracket_bound, q_bracket_bound, ← map_mul]
    exact (LinearEquiv.symm_apply_eq _).2 (((ad_H_is_diagonalizable _ (weight_div_mul_left (Submodule.mul_mem_mul (h3 i) (h3 j)))).trans (two_pow_le_ack_three i j).2).trans
      (p2 _ (h1 i j))).symm
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ p q => simp only [add_mul, map_add, p, q]
  | add_right _ _ _ _ _ _ p q => simp only [mul_add, map_add, p, q]
  | smul_left _ _ _ _ _ p => simp only [smul_mul_assoc, map_smul, p]
  | smul_right _ _ _ _ _ p => simp only [mul_smul_comm, map_smul, p]
end almost_complex_lattice_automorphic.galois_descent_framework.placeholder_stub
