import Proofs.binomial_poly_construction
import Proofs.bivariate_poly_equiv

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds.main_bivariate_statement
open NumberField Polynomial IntermediateField Module height_bound_transcendence D

def univariate_to_bivariate_eval_height_bound_transcendence {R : Type} [CommRing R] : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

theorem univariate_to_bivariate_roundtrip {R : Type} [CommRing R] (p : R[X][X]) : mv_to_univariate_eval_height_bound_transcendence (univariate_to_bivariate_eval_height_bound_transcendence p) = p := by
  have h : (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp C) ![C X, X]).comp univariate_to_bivariate_eval_height_bound_transcendence = RingHom.id _ := by
    refine ringHom_ext' (ringHom_ext (fun a ↦ ?_) ?_) ?_ <;> simp [univariate_to_bivariate_eval_height_bound_transcendence]
  exact DFunLike.congr_fun h p

variable {K : Type} [Field K] [NumberField K]

theorem aeval_eval2_commutes_diophantine_approximation_core {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (f : 𝓞 K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (g : (𝓞 K)[X][X]) (Q : Fin 2 → Ω) :
    MvPolynomial.aeval Q (univariate_to_bivariate_eval_height_bound_transcendence (g.map (mapRingHom f))) = g.eval₂ (eval₂RingHom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp f) (Q 0)) (Q 1) := by
  have h : (MvPolynomial.aeval Q).toRingHom.comp (univariate_to_bivariate_eval_height_bound_transcendence.comp (mapRingHom (mapRingHom f))) =
      eval₂RingHom (eval₂RingHom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp f) (Q 0)) (Q 1) := by
    refine ringHom_ext' (ringHom_ext (fun a ↦ ?_) ?_) ?_ <;> simp [univariate_to_bivariate_eval_height_bound_transcendence]
  exact DFunLike.congr_fun h g

def shear_alg_equiv_diophantine_approximation_core (κ : ℕ) (A : algebraic_closure_Q_galois_stabilizer_arithmetic) (hA : A ≠ 0) : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic ≃ₐ[algebraic_closure_Q_galois_stabilizer_arithmetic] MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic :=
  have exp_cancel : (MvPolynomial.C A * MvPolynomial.C A⁻¹ : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hA, map_one]
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.X 0 + (κ : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic) * MvPolynomial.C A⁻¹ * MvPolynomial.X 1,
      MvPolynomial.C A⁻¹ * MvPolynomial.X 1])
    (MvPolynomial.aeval ![MvPolynomial.X 0 - (κ : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic) * MvPolynomial.X 1,
      MvPolynomial.C A * MvPolynomial.X 1])
    (MvPolynomial.algHom_ext fun j ↦ by
      fin_cases j
      · simp
        ring
      · simp
        linear_combination (MvPolynomial.X 1 : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic) * exp_cancel)
    (MvPolynomial.algHom_ext fun j ↦ by
      fin_cases j
      · simp
        linear_combination ((κ : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic) * MvPolynomial.X 1) * exp_cancel
      · simp
        linear_combination (MvPolynomial.X 1 : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic) * exp_cancel)

theorem irreducibility_preserved_under_shear (f : 𝓞 K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (G₀ : MvPolynomial (Fin 2) (𝓞 K)) (N κ : ℕ) (hN : 1 ≤ N)
    (hG : G₀.totalDegree ≤ N) (hA : f ((homogeneous_part G₀ N).eval (κ : 𝓞 K)) ≠ 0)
    (hirr : Irreducible (MvPolynomial.map f G₀)) :
    Irreducible (univariate_to_bivariate_eval_height_bound_transcendence ((shear_map G₀ N ((homogeneous_part G₀ N).eval (κ : 𝓞 K)) κ).map (mapRingHom f))) := by
  set A := f ((homogeneous_part G₀ N).eval (κ : 𝓞 K)) with ha_def_2
  have heq : univariate_to_bivariate_eval_height_bound_transcendence ((shear_map G₀ N ((homogeneous_part G₀ N).eval (κ : 𝓞 K)) κ).map (mapRingHom f)) =
      MvPolynomial.C (A ^ (N - 1)) * shear_alg_equiv_diophantine_approximation_core κ A hA (MvPolynomial.map f G₀) := by
    refine MvPolynomial.funext fun P ↦ ?_
    have h1 : MvPolynomial.eval P (univariate_to_bivariate_eval_height_bound_transcendence ((shear_map G₀ N ((homogeneous_part G₀ N).eval (κ : 𝓞 K)) κ).map (mapRingHom f))) =
        (shear_map G₀ N ((homogeneous_part G₀ N).eval (κ : 𝓞 K)) κ).eval₂ (eval₂RingHom f (P 0)) (P 1) :=
      aeval_eval2_commutes_diophantine_approximation_core (Ω := algebraic_closure_Q_galois_stabilizer_arithmetic) f (shear_map G₀ N ((homogeneous_part G₀ N).eval (κ : 𝓞 K)) κ) P
    rw [h1, map_mul, MvPolynomial.eval_C]
    have h2 := eval_ring_homomorphism_identity f G₀ N (κ : 𝓞 K) hN hG (P 0) (A⁻¹ * P 1)
    rw [← ha_def_2, mul_inv_cancel_left₀ hA] at h2
    have h3 : MvPolynomial.eval P (shear_alg_equiv_diophantine_approximation_core κ A hA (MvPolynomial.map f G₀)) =
        MvPolynomial.eval₂ f ![P 0 + f (κ : 𝓞 K) * (A⁻¹ * P 1), A⁻¹ * P 1] G₀ := by
      have h4 : (MvPolynomial.eval P).comp (shear_alg_equiv_diophantine_approximation_core κ A hA : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[algebraic_closure_Q_galois_stabilizer_arithmetic] _).toRingHom =
          MvPolynomial.eval ![P 0 + f (κ : 𝓞 K) * (A⁻¹ * P 1), A⁻¹ * P 1] := by
        refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
        · simp [shear_alg_equiv_diophantine_approximation_core]
        · fin_cases j
          · simp [shear_alg_equiv_diophantine_approximation_core]
            ring
          · simp [shear_alg_equiv_diophantine_approximation_core]
      have h5 := DFunLike.congr_fun h4 (MvPolynomial.map f G₀)
      simp only [RingHom.coe_comp, Function.comp_apply] at h5
      rw [MvPolynomial.eval_map] at h5
      exact h5
    rw [h3]
    have hNN : A ^ N = A * A ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
    rw [hNN, mul_assoc] at h2
    exact mul_left_cancel₀ hA h2
  rw [heq]
  refine (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr (pow_ne_zero _ hA)).map MvPolynomial.C)).mpr ?_
  exact (MulEquiv.irreducible_iff (shear_alg_equiv_diophantine_approximation_core κ A hA)).mpr hirr

theorem transcendence_preserved_under_shear {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (f : 𝓞 K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (g : (𝓞 K)[X][X])
    (h_nat_degree_bound_2 : g.Monic) (x y : Ω) (A : algebraic_closure_Q_galois_stabilizer_arithmetic) (hA : A ≠ 0) (κ : ℕ) (hx : Transcendental algebraic_closure_Q_galois_stabilizer_arithmetic x)
    (complex_sign_to_zmod2 : g.eval₂ (eval₂RingHom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp f) (x - κ * y)) (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω A * y) = 0) :
    Transcendental algebraic_closure_Q_galois_stabilizer_arithmetic (x - κ * y) := by
  intro halg
  have hint : IsIntegral algebraic_closure_Q_galois_stabilizer_arithmetic (x - κ * y) := halg.isIntegral
  haveI := IntermediateField.isAlgebraic_adjoin_simple hint
  have hbot := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic algebraic_closure_Q_galois_stabilizer_arithmetic⟮x - κ * y⟯
  have hmem : x - κ * y ∈ (⊥ : IntermediateField algebraic_closure_Q_galois_stabilizer_arithmetic Ω) := hbot ▸ IntermediateField.mem_adjoin_simple_self algebraic_closure_Q_galois_stabilizer_arithmetic _
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp hmem
  have hcomp : ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp (evalRingHom b)).comp (mapRingHom f) =
      eval₂RingHom ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp f) (x - κ * y) := by
    refine ringHom_ext (fun r ↦ ?_) ?_ <;> simp [← hb]
  have hq : ((g.map (mapRingHom f)).map (evalRingHom b)).Monic := (h_nat_degree_bound_2.map _).map _
  have hqz : aeval (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω A * y) ((g.map (mapRingHom f)).map (evalRingHom b)) = 0 := by
    rw [aeval_def, eval₂_map, eval₂_map, hcomp]
    exact complex_sign_to_zmod2
  have h1 : IsAlgebraic algebraic_closure_Q_galois_stabilizer_arithmetic (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω A * y) := ⟨_, hq.ne_zero, hqz⟩
  have hy : IsIntegral algebraic_closure_Q_galois_stabilizer_arithmetic y := by
    have h := (isIntegral_algebraMap (R := algebraic_closure_Q_galois_stabilizer_arithmetic) (A := Ω) (x := A⁻¹)).mul h1.isIntegral
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hA, map_one, one_mul] at h
  apply hx
  have hxe : x = algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b + algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (κ : algebraic_closure_Q_galois_stabilizer_arithmetic) * y := by rw [hb, map_natCast]; ring
  rw [hxe]
  exact (isIntegral_algebraMap.add (isIntegral_algebraMap.mul hy)).isAlgebraic

theorem field_generation_under_shear {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (x y : Ω) (A : algebraic_closure_Q_galois_stabilizer_arithmetic) (hA : A ≠ 0) (κ : ℕ)
    (hgen : algebraic_closure_Q_galois_stabilizer_arithmetic⟮x, y⟯ = ⊤) : algebraic_closure_Q_galois_stabilizer_arithmetic⟮x - κ * y, algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω A * y⟯ = ⊤ := by
  set L := algebraic_closure_Q_galois_stabilizer_arithmetic⟮x - κ * y, algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω A * y⟯
  have ht : x - κ * y ∈ L := subset_adjoin _ _ (by simp)
  have hay : algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω A * y ∈ L := subset_adjoin _ _ (by simp)
  have hyL : y ∈ L := by
    have h := mul_mem (IntermediateField.algebraMap_mem L A⁻¹) hay
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hA, map_one, one_mul] at h
  have hxL : x ∈ L := by
    have h := add_mem ht (mul_mem (IntermediateField.natCast_mem L κ) hyL)
    rwa [sub_add_cancel] at h
  rw [eq_top_iff, ← hgen, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hxL, hyL⟩

end bounded_height_framework.irreducibility_height_bounds.main_bivariate_statement
