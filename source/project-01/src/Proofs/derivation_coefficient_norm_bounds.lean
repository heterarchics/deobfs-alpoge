import Proofs.irreducibility_framework
import Proofs.derivation_lift_norm
import Proofs.saturation_localization
import Proofs.derivation_subalgebra_lift

set_option autoImplicit false
namespace ideal_saturation_main_theorems.derivation_coefficient_norm_bounds
open Filter Topology Metric MvPolynomial derivation_frame_existence

theorem commutator_N_d {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {n : ℕ} (D : Derivation k A A) (F : MvPolynomial (Fin n) A) (α) :
    (extend_derivation_to_poly D F).coeff α = D (F.coeff α) := by
  rw [extend_derivation_to_poly, coeff_sum, Finset.sum_eq_single α (fun β _ h => by rw [coeff_monomial, if_neg h])
    (fun h => by rw [coeff_monomial, if_pos rfl, notMem_support_iff.1 h, map_zero]), coeff_monomial, if_pos rfl]

theorem evaluation_coefficient_formula {k A J : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {N p : ℕ} (δ : Fin p → Derivation k A A)
    (G : J → exponential_map_posdef N A) (φ : A →ₐ[k] ℂ) (v : Fin p → ℂ) (j α) : (one_point_from_gamma δ G φ v j).coeff α = ∑ a, v a * φ (δ a ((G j).coeff α)) := by
  rw [one_point_from_gamma, Finset.sum_apply, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, coeff_smul, span_2, coeff_map, commutator_N_d, smul_eq_mul]
  rfl

theorem bound (fl : derivation_frame_existence.local_extension_map) (co : triviality_implies_triviality) (swap_flag : ideal_saturation_main_theorems.norm_bound_on_ball) {N n d : ℕ} {J : Type} [Fintype J] {c : ℝ} {θ : V_sum N J} {k A' A ι : Type}
    [Field k] [Algebra k ℂ] [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] [Algebra A' A] [IsScalarTower k A' A] [Finite ι]
    (y : ι → A') (e u : A') [IsLocalization.Away e A] (D' : Derivation k A' A') (D : Derivation k A A) (G : J → exponential_map_posdef N A)
    (m : admissible_form_structure n d 0 0 c θ) (hy : Algebra.adjoin k (Set.range y) = ⊤) (he : D' e = e * u)
    (hD : ∀ x, D (algebraMap A' A x) = algebraMap A' A (D' x)) (hF : homogeneous_effective_property n d 0 0 G) :
    ∃ (r : ℕ) (B : ℝ), ∀ (φ : A →ₐ[k] ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖φ (algebraMap A' A (y i))‖ ≤ R) →
      ‖θ (span_2 (φ : A →+* ℂ) G) (one_point_from_gamma (fun _ : Fin 1 => D) G φ fun _ => 1)‖ ≤ B * R ^ r := by
  obtain ⟨r, B, e_base_sequence, h⟩ := fl k A' ι y D' hy
  refine ⟨r, √(2 / c) * B, fun φ R good_pair_condition_algebraic_independence_heights_3 hR => ?_⟩
  obtain ⟨Φ, h0, h1⟩ := h (φ.comp (IsScalarTower.toAlgHom k A' A)) R good_pair_condition_algebraic_independence_heights_3 hR
  obtain ⟨Ψ, rfl, h2⟩ := field_extension_approximation.lift e hD φ Φ isOpen_ball (fun s hs => ⟨(h1 s hs).1, (h1 s hs).2 e u he
    ((IsLocalization.Away.algebraMap_isUnit e).map φ).ne_zero⟩) fun a => by rw [h0]; rfl
  have p : 0 < B * R ^ r := by positivity
  obtain ⟨-, fg_implies_finite_span, pointwise_eq_of_family_eq⟩ := (co 1 k A J J (ball 0 (B * R ^ r)⁻¹) (fun z => Ψ (z 0)) isOpen_ball fun x z hz =>
    AnalyticAt.comp (g := fun t => Ψ t x) (f := fun z : Fin 1 → ℂ => z 0) (DifferentiableOn.analyticOnNhd (fun t ht => (h2 t ht x).differentiableAt.differentiableWithinAt)
      isOpen_ball _ (mem_ball_zero_iff.2 ((norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.1 hz)))) ((ContinuousLinearMap.proj (R := ℂ) 0).analyticAt z)).1
    N n d 0 0 G hF
  have := swap_flag N n d 0 0 _ c _ θ _ m (inv_pos.2 p) fg_implies_finite_span
  rw [coefficient_true_branch, pointwise_eq_of_family_eq 1 (fun _ => D) (fun _ => 1) 0 _ fun x => by
    have := ((h2 0 (mem_ball_self (inv_pos.2 p)) x).comp_hasFDerivAt (0 : Fin 1 → ℂ) (hasFDerivAt_apply (𝕜 := ℂ) 0 0)).fderiv
    rw [Function.comp_def] at this
    simp [this], inv_pow, div_inv_eq_mul] at this
  have c0 := m.pos
  rw [mul_assoc]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀' c0]
  exact this

theorem sq_bound_via_sum {p q : ℕ} (a : Fin p → ℕ) (B : Fin p → ℝ) (y : Fin (q + 1) → ℂ) (residual_vector : y 0 = 1) (b : Fin p) (v : ℝ) (v0 : 0 ≤ v)
    (ratio_le_sum_cross : ∀ R : ℝ, 1 ≤ R → (∀ i, ‖y i‖ ≤ R) → v ≤ B b * R ^ a b) : v ^ 2 ≤ (∑ b, |B b|) ^ 2 * ∑ i, ‖y i ^ (∑ b, a b)‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖y i‖
  have good_pair_condition_algebraic_independence_heights_3 : 1 ≤ ‖y i‖ := by simpa [residual_vector] using hi 0
  have e_base_sequence : 0 ≤ ∑ b, |B b| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have : v ≤ (∑ b, |B b|) * ‖y i‖ ^ ∑ b, a b := (ratio_le_sum_cross _ good_pair_condition_algebraic_independence_heights_3 hi).trans
    (mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun b => |B b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ b))) (pow_le_pow_right₀ good_pair_condition_algebraic_independence_heights_3 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)))
      (by positivity) e_base_sequence)
  refine (pow_le_pow_left₀ v0 this 2).trans ?_
  rw [mul_pow, ← norm_pow]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => ‖y i ^ (∑ b, a b)‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ i)) (by positivity)

theorem c_smul_formula {k A' A : Type} [Field k] [Algebra k ℂ] [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] {p q : ℕ} (a : Fin p → ℕ)
    (B : Fin p → ℝ) (i : A' →ₐ[k] A) (φ : A →ₐ[k] ℂ) (y : Fin (q + 1) → A') (residual_vector : y 0 = 1) (b : Fin p) (v : ℝ)
    (ratio_le_sum_cross : ∀ R : ℝ, 1 ≤ R → (∀ t, ‖φ (i (y t))‖ ≤ R) → v ≤ B b * R ^ a b) (v0 : 0 ≤ v) :
    v ^ 2 ≤ (∑ b, |B b|) ^ 2 * ∑ t, ‖φ (i (y t ^ ∑ b, a b))‖ ^ 2 := by
  simp only [map_pow]
  exact sq_bound_via_sum a B (fun t => φ (i (y t))) (by rw [residual_vector, map_one, map_one]) b v v0 ratio_le_sum_cross

theorem sqrt_eight_lambda_eta {k A' A J : Type} [Field k] [Algebra k ℂ] [CommRing A'] [CommRing A] [Algebra k A'] [Algebra k A] {N p : ℕ} (θ : V_sum N J)
    (i : A' →ₐ[k] A) (G : J → exponential_map_posdef N A') (F : J → exponential_map_posdef N A) (h : ∀ j α, i ((G j).coeff α) = (F j).coeff α) (D : Derivation k A' A')
    (δ : Fin p → Derivation k A A) (v : Fin p → A) (hD : ∀ x, i (D x) = ∑ a, v a * δ a (i x)) (φ : A →ₐ[k] ℂ) :
    ‖θ (span_2 (φ.comp i : A' →+* ℂ) G) (one_point_from_gamma (fun _ : Fin 1 => D) G (φ.comp i) fun _ => 1)‖ =
      ‖θ (span_2 (φ : A →+* ℂ) F) (one_point_from_gamma δ F φ fun a => φ (v a))‖ := by
  have h1 : span_2 (φ.comp i : A' →+* ℂ) G = span_2 (φ : A →+* ℂ) F :=
    _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [span_2, span_2, coeff_map, coeff_map, ← h]
      rfl
  have h2 : (one_point_from_gamma (fun _ : Fin 1 => D) G (φ.comp i) fun _ => 1) = one_point_from_gamma δ F φ fun a => φ (v a) :=
    _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [evaluation_coefficient_formula, evaluation_coefficient_formula, Fin.sum_univ_one, one_mul, AlgHom.comp_apply, hD, h, map_sum]
      exact Finset.sum_congr rfl fun a _ => map_mul φ _ _
  rw [h1, h2]
end ideal_saturation_main_theorems.derivation_coefficient_norm_bounds

namespace ideal_saturation_main_theorems
open derivation_frame_existence.field_extension_approximation MvPolynomial

theorem implies_main : auxiliary_data_spectral_sl2_analytic → triviality_implies_triviality → finite_witness_bound := by
  intro o co N n d p J _ c θ k E _ _ _ _ G₀ hθ hF
  obtain ⟨T, fin, hT⟩ := o.prop_finite_descent N n d 0 0 E _ _ hF
  refine ⟨(⋃ j, Set.range fun α => (G₀ j).coeff α) ∪ T, (Set.finite_iUnion fun j => mv_polynomial_coefficients_finite _).union fin, ?_⟩
  rintro A' A e D δ M F ⟨fg, eA, e0, hA, hD⟩ le hi h_le_hi hM
  have mem : ∀ t, e * t ∈ A' → t ∈ saturation_subalgebra.adjoin_inverse_eval A' eA := fun t h => ⟨1, by rwa [pow_one]⟩
  choose G hG using fun j => alg_indep_elim (saturation_subalgebra.adjoin_inverse_eval A' eA) (G₀ j) fun α => mem _ (hA _ (Or.inl (Set.mem_iUnion.2 ⟨j, α, rfl⟩)))
  have cG : ∀ j α, (G₀ j).coeff α = (((G j).coeff α : saturation_subalgebra.adjoin_inverse_eval A' eA) : E) := fun j α => by rw [← hG, coeff_map]; rfl
  have cF : ∀ j α, (G₀ j).coeff α = (((F j).coeff α : A) : E) := fun j α => by rw [← h_le_hi, span_2, coeff_map]; rfl
  have fg_implies_finite_span := hT (saturation_subalgebra.adjoin_inverse_eval A' eA) (saturation_subalgebra.adjoin_inverse_eval A' eA).val.toRingHom G Subtype.val_injective (fun t ht => ⟨⟨t, mem _ (hA _ (Or.inr ht))⟩, rfl⟩)
    (_root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [span_2, coeff_map, cG]; rfl)
  obtain ⟨q, y, residual_vector, hy⟩ := coeff_invert_map A' fg
  let _ := (Subalgebra.inclusion (saturation_subalgebra.le A' eA)).toRingHom.toAlgebra
  have : IsScalarTower k A' (saturation_subalgebra.adjoin_inverse_eval A' eA) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := saturation_subalgebra.implies_loc A' eA e0
  choose m B hB using fun j => derivation_coefficient_norm_bounds.bound o.flow co o.differentiable_function_lipschitz_bound (A := saturation_subalgebra.adjoin_inverse_eval A' eA) y ⟨e, eA⟩ ⟨_, (hD j).2⟩ (project_x A' (D j) (hD j).1)
    (project_x _ (D j) (saturation_subalgebra.E_element_sum_zero A' eA e0 _ (hD j).1 (hD j).2)) G hθ hy (Subtype.ext (mul_div_cancel₀ (D j e) e0).symm) (fun _ => rfl) fg_implies_finite_span
  refine ⟨q + 1, fun i => Subalgebra.inclusion le (y i ^ (∑ j, m j)), (∑ j, |B j|) ^ 2, fun i => (y i ^ (∑ j, m j)).2, fun φ b => ?_⟩
  have le' := saturation_subalgebra.upper_tail_sup A' eA le e0 hi
  have h1 := derivation_coefficient_norm_bounds.sqrt_eight_lambda_eta θ (Subalgebra.inclusion le') G F (fun β α => Subtype.ext ((cG β α).symm.trans (cF β α)))
    (project_x _ (D b) (saturation_subalgebra.E_element_sum_zero A' eA e0 _ (hD b).1 (hD b).2)) δ (M b) (fun x => Subtype.ext (by
      refine (hM b (Subalgebra.inclusion le' x)).trans ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl)) φ
  exact derivation_coefficient_norm_bounds.c_smul_formula m B (Subalgebra.inclusion le) φ y residual_vector b _
    (fun R hR hy => h1.ge.trans (hB b (φ.comp (Subalgebra.inclusion le')) R hR hy)) (norm_nonneg _)

end ideal_saturation_main_theorems
