module
public import Proofs.alg_hom_nonvanishing

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.polynomial_height_finiteness

open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

theorem height_bound_via_algebraic_independence_polynomial_height_finiteness (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K)
    (T : Fin P.n → Fin (P.M + 1)) (hT : AlgebraicIndependent ℚ (P.x ∘ T))
    (q : MvPolynomial (Fin (P.M + 1)) ℤ) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ)
    (hq : aeval P.x q ≠ 0) (hp : ∀ i, aeval P.x q * f i = aeval P.x (p i)) (e : ℕ) :
    ∃ U : P.FinitelyGeneratedSubalgebra f, ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ),
      (∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), finrank ℚ F = d →
        zero_preserving_map P.x y → ¬ has_small_degree_annihilator e (y ∘ T) → logHeight (fun i => aeval y (p i)) / d ≤
          m * P.height_from_valuations y + (k + ε) * (logHeight y / d) + err (Real.log |(discr F : ℝ)|)) →
      P.height_bound_property m k U d ε err := by
  classical
  obtain ⟨U, tail_in_u, hU⟩ := pair_nonvanishing_and_avoidance P f T hT e hq
  refine ⟨U, fun d ε err H F _ _ hd φ => ?_⟩
  let g : Fin (P.M + 1) → U.A := fun i => ⟨P.x i, U.x_map_in_span_singleton i⟩
  have complex_sign_to_zmod2 (r : MvPolynomial (Fin (P.M + 1)) ℤ) : ((aeval g r : U.A) : P.K) = aeval P.x r := by
    simpa [g] using
      DFunLike.congr_fun (comp_aeval g (U.A.val : U.A →ₐ[ℚ] P.K).toRingHom.toIntAlgHom) r
  have hφ (r : MvPolynomial (Fin (P.M + 1)) ℤ) : aeval (fun i => φ (g i)) r = φ (aeval g r) := by
    simpa using (DFunLike.congr_fun (comp_aeval g (φ : U.A →+* F).toIntAlgHom) r).symm
  have aeval_scaling_homogeneous_norm_and_integral_dependence : (fun i => aeval (fun j => φ (g j)) (p i)) =
      φ ⟨aeval P.x q, tail_in_u⟩ • fun i => φ ⟨f i, U.curve_coeff_in_ring i⟩ := by
    funext i
    rw [hφ, Pi.smul_apply, smul_eq_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [complex_sign_to_zmod2, ← hp]
    rfl
  have hy := H F (fun j => φ (g j)) hd (pair_extension_preserves_property P U φ) (hU F φ).2
  rwa [aeval_scaling_homogeneous_norm_and_integral_dependence, logHeight_smul_eq_logHeight _ (hU F φ).1] at hy

end bounded_height_framework.height_bound_counting_lift.polynomial_height_finiteness
