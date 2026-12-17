module
public import Proofs.height_bound_derivations
public import Proofs.matrix_submatrix_factorization

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial Matrix
open Fintype (card)

namespace valuation_and_derivation_properties

section Values
variable {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F)

theorem val_agrees_with_phi_valuation_filtration_derivatives {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [bounded_height_framework.V.pointed_stalk_hom.val, h]

theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations : z.val 0 = 0 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (zero_mem z.A)]
  exact map_zero z.φ

theorem add_preserves_val {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (add_mem hx hy), val_agrees_with_phi_valuation_filtration_derivatives z hx, val_agrees_with_phi_valuation_filtration_derivatives z hy]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (mul_mem hx hy), val_agrees_with_phi_valuation_filtration_derivatives z hx, val_agrees_with_phi_valuation_filtration_derivatives z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem valuation_preserves_finite_sum {σ : Type} (s : Finset σ) (g : σ → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  induction s using Finset.cons_induction with
  | empty => simp [valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_preserves_val z (h i) (sum_mem fun j _ => h j), ih]

theorem valuation_aeval_in_ring {σ : Type} (Y : σ → K) (hY : ∀ o, Y o ∈ z.A) (P : MvPolynomial σ ℤ) :
    aeval Y P ∈ z.A ∧ z.val (aeval Y P) = aeval (z.val ∘ Y) P := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    have hn : (n : K) ∈ z.A := intCast_mem z.A n
    refine ⟨by simp [hn], ?_⟩
    have : (⟨(n : K), hn⟩ : z.A) = (n : z.A) := Subtype.ext (by simp)
    simp [val_agrees_with_phi_valuation_filtration_derivatives z hn, this]
  | add p q hp hq =>
    rw [map_add, map_add, add_preserves_val z hp.1 hq.1, hp.2, hq.2]
    exact ⟨add_mem hp.1 hq.1, rfl⟩
  | mul_X p o hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hp.1 (hY o), hp.2]
    exact ⟨mul_mem hp.1 (hY o), rfl⟩

end Values

theorem derivative_of_aeval_degree_and_log_height_estimates {K σ : Type} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ] (d : Derivation ℚ K K)
    (Y : σ → K) (P : MvPolynomial σ ℤ) : d (aeval Y P) = ∑ o, aeval Y (pderiv o P) * d (Y o) := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p o hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, aeval_X, apply_ite (aeval Y),
      map_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [add_comm]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => by ring) rfl

theorem derivation_expansion_in_basis_valuation_and_derivation_properties (𝒢 : Germ ℚ) (exp_nilpotent_intertiner : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i)
    (d : Derivation ℚ 𝒢.K 𝒢.K) (y : 𝒢.K) : d y = ∑ i, d (𝒢.T i) * 𝒢.D i y := by
  conv_lhs => rw [exp_nilpotent_intertiner d]
  simp

theorem bounded_set_spans_full_space (𝒢 : Germ ℚ) (exp_nilpotent_intertiner : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i)
    (hD : LinearIndependent 𝒢.K 𝒢.D) {μ : Type} [Fintype μ] (w : μ → Derivation ℚ 𝒢.K 𝒢.K)
    (hw : LinearIndependent 𝒢.K w) (hcard : card μ = 𝒢.s) : Submodule.span 𝒢.K (Set.range w) = ⊤ := by
  let weighted_j_derivative : Module.Basis (Fin 𝒢.s) 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Basis.mk hD fun d _ => by
    rw [exp_nilpotent_intertiner d]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Finite.of_basis weighted_j_derivative
  exact Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hw, Module.finrank_eq_card_basis weighted_j_derivative, Fintype.card_fin, hcard])

end valuation_and_derivation_properties

open valuation_and_derivation_properties in
theorem germ_derivations_independent_holds : valuation_and_derivation_properties := by
  intro field_ext_intro _ h_intro_ctx 𝒢 a X L ι κ β _ _ _ _ f v u hR hU hB boolean_component_weight height_bound_bilinear
  have hr_applied := field_ext_intro ℚ 𝒢 a X L
  have exp_nilpotent_intertiner := hr_applied.2.2.1
  have linear_independent : LinearIndependent 𝒢.K 𝒢.D := (hr_applied.2.1 hR.2.2.1).1.1
  have hmem : ∀ b l, u b (f l) ∈ 𝒢.z.A := fun b l =>
    (hr_applied.2.2.2.2.2.1 (f l) (u b) hR (hU.2 l).1 fun i => hB.1.2 (Sum.inr b) i).1
  have hrank : (𝒢.prodLift_x u f)ᵀ.rank = card β := by
    rw [rank_transpose, rank_eq_finrank_span_row, finrank_span_eq_card height_bound_bilinear]
  obtain ⟨I, hI⟩ := main_sieve_estimate.matrix_factorization.nonsingular_submatrix_properties.full_rank_matrix_has_nonsingular_submatrix _ hrank
  have hInj := main_sieve_estimate.matrix_factorization.nonsingular_submatrix_properties.nonzero_det_implies_injective _ I hI
  have det_bound_divisibility : (Matrix.of fun b c => 𝒢.prodLift_x u f b (I c)).det ≠ 0 := by
    have : (Matrix.of fun b c => 𝒢.prodLift_x u f b (I c)) = ((𝒢.prodLift_x u f)ᵀ.submatrix I id)ᵀ := rfl
    rwa [this, det_transpose]
  let canonical_measure_existence_and_properties : Matrix β β 𝒢.z.A := Matrix.of fun b c => ⟨u b (f (I c)), hmem b (I c)⟩
  let integral_extension_automorphism : Matrix β β 𝒢.K := Matrix.of fun b c => u b (f (I c))
  have kt_bound : integral_extension_automorphism.det ≠ 0 := by
    intro h0
    have h1 : 𝒢.z.A.subtype canonical_measure_existence_and_properties.det = integral_extension_automorphism.det := by rw [RingHom.map_det]; rfl
    have h2 : canonical_measure_existence_and_properties.det = 0 := Subtype.ext (by simpa using h1.trans h0)
    apply det_bound_divisibility
    have h3 : 𝒢.z.φ canonical_measure_existence_and_properties.det = (Matrix.of fun b c => 𝒢.prodLift_x u f b (I c)).det := by
      rw [RingHom.map_det]
      congr 1
      ext b c
      simp [canonical_measure_existence_and_properties, Germ.prodLift_x, val_agrees_with_phi_valuation_filtration_derivatives _ (hmem b (I c))]
    rw [← h3, h2, map_zero]
  have hAI : AlgebraicIndependent ℚ (f ∘ I) := by
    refine (h_intro_ctx ℚ 𝒢 β (f ∘ I)).1.mpr (Fintype.linearIndependent_iff.mpr fun g hg => ?_)
    have hgi : ∀ i, ∑ c, g c * 𝒢.D i (f (I c)) = 0 := fun i => by
      simpa using congrFun hg i
    have hMg : integral_extension_automorphism *ᵥ g = 0 := by
      funext b
      calc (integral_extension_automorphism *ᵥ g) b = ∑ c, (∑ i, u b (𝒢.T i) * 𝒢.D i (f (I c))) * g c :=
            Finset.sum_congr rfl fun c _ => by rw [← derivation_expansion_in_basis_valuation_and_derivation_properties 𝒢 exp_nilpotent_intertiner (u b) (f (I c))]; rfl
        _ = ∑ i, u b (𝒢.T i) * ∑ c, g c * 𝒢.D i (f (I c)) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
        _ = 0 := by simp [hgi]
    exact congrFun (eq_zero_of_mulVec_eq_zero kt_bound hMg)
  have h_forall_b_y : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ c, d (f (I c)) = 0) → ∀ l, d (f l) = 0 := by
    intro d hd l
    have htop := bounded_set_spans_full_space 𝒢 exp_nilpotent_intertiner linear_independent (Sum.elim v u) hB.1.1 (by rw [Fintype.card_sum, hB.2])
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (htop ▸ Submodule.mem_top : d ∈ _)
    rw [Fintype.sum_sum_type] at hw
    have happ : ∀ y, (∀ k, v k y = 0) → d y = ∑ b, w (Sum.inr b) * u b y := fun y hy => by
      rw [← hw]
      simp [hy]
    have hw0 : (fun b => w (Sum.inr b)) = 0 := eq_zero_of_vecMul_eq_zero kt_bound (by
      funext c
      rw [Pi.zero_apply, ← hd c, happ _ fun k => boolean_component_weight k (I c)]
      rfl)
    rw [happ _ fun k => boolean_component_weight k l]
    simp [congrFun hw0]
  choose P hP using fun l => (h_intro_ctx ℚ 𝒢 β (f ∘ I)).2 a X L (f l) hR hAI (fun c => (hU.2 (I c)).1) (hU.2 l).1
    fun d hd => h_forall_b_y d hd l
  refine ⟨I, P, hInj, det_bound_divisibility, hAI, fun l => ?_⟩
  obtain ⟨Y, h_y_def_4⟩ : ∃ Y : Option β → 𝒢.K, Y = fun o => o.elim (f l) (f ∘ I) := ⟨_, rfl⟩
  have h_strict_witness : Y none = f l := by rw [h_y_def_4]; rfl
  have h_im_symm : ∀ c, Y (some c) = f (I c) := fun c => by rw [h_y_def_4]; rfl
  have hY : ∀ o, Y o ∈ 𝒢.z.A := fun o => by
    cases o with
    | none => rw [h_strict_witness]; exact (hU.2 l).1.1
    | some c => rw [h_im_symm]; exact (hU.2 (I c)).1.1
  have h_aeval_eq_y : (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I)) = 𝒢.z.val ∘ Y := by
    rw [h_y_def_4]
    funext o
    cases o <;> rfl
  obtain ⟨hS, h0, hd⟩ := hP l
  rw [← h_y_def_4] at h0
  rw [h_aeval_eq_y]
  refine ⟨hS, ?_, by rw [h_y_def_4]; exact hd, fun b => ?_⟩
  · rw [← (valuation_aeval_in_ring 𝒢.z Y hY (P l)).2, h0, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
  · have hc := derivative_of_aeval_degree_and_log_height_estimates (u b) Y (P l)
    rw [h0, map_zero, Fintype.sum_option, h_strict_witness] at hc
    simp only [h_im_symm] at hc
    have hm : ∀ o, aeval Y (pderiv o (P l)) ∈ 𝒢.z.A := fun o => (valuation_aeval_in_ring 𝒢.z Y hY _).1
    have hv' := congrArg 𝒢.z.val hc
    rw [valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations, add_preserves_val _ (mul_mem (hm _) (hmem b l)) (sum_mem fun c _ => mul_mem (hm _) (hmem b (I c))),
      valuation_preserves_multiplication_valuation_ring_hom_and_derivations _ (hm _) (hmem b l), valuation_preserves_finite_sum _ _ _ fun c => mul_mem (hm _) (hmem b (I c))] at hv'
    simp only [valuation_preserves_multiplication_valuation_ring_hom_and_derivations _ (hm _) (hmem _ _), (valuation_aeval_in_ring 𝒢.z Y hY _).2] at hv'
    exact hv'.symm

end bounded_height_framework.V.height_bound_roth_theorem
