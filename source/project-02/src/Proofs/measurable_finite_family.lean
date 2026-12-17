import Proofs.algebraic_family_closure
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.polynomial_height_and_algebraicity
open bounded_height_framework.algebraic_independence_bounding MvPolynomial
open scoped Classical

def finset_of_finite {α : Type} (h : Finite α) : Finset α := @Finset.univ _ (@Fintype.ofFinite _ h)

variable (schanuel_style_algebraicity : V.algebraic_independence_bounding.polynomial_l1_norm_height) (D : forcing_relation_axioms) {Γ : reduction_problem_data}
include schanuel_style_algebraicity D

theorem measurable_sum_finite_family {K : Γ.P → Type} (s : ∀ π, Finset (K π)) (hs : admissible_growth fun π => (s π).card)
    {φ : ∀ π, Γ.X π → K π → ℂ} (h : is_section_with_fiber Γ K φ) : is_section_transcendence_main_implications Γ fun π x => ∑ k ∈ s π, φ π x k :=
  (aeval_preserves_bounded_coefficient_sum schanuel_style_algebraicity D (fun π => ∑ k ∈ s π, X k) (degree_function_is_well_founded (g := fun π => 1 + (s π).card) ((admissible_growth.const 1).add hs)
    fun π => height_of_finset_sum_polynomial_height_and_algebraicity schanuel_style_algebraicity _ _ fun k _ => X_is_unit schanuel_style_algebraicity k) h).congr fun _ _ => by simp

theorem measurable_prod_finite_family {K : Γ.P → Type} (s : ∀ π, Finset (K π)) (hs : admissible_growth fun π => (s π).card)
    {φ : ∀ π, Γ.X π → K π → ℂ} (h : is_section_with_fiber Γ K φ) : is_section_transcendence_main_implications Γ fun π x => ∏ k ∈ s π, φ π x k :=
  (aeval_preserves_bounded_coefficient_sum schanuel_style_algebraicity D (fun π => ∏ k ∈ s π, X k) (degree_function_is_well_founded (g := fun π => (s π).card * 1) (hs.mul (.const 1))
    fun π => height_of_finset_prod schanuel_style_algebraicity _ _ fun k _ => X_is_unit schanuel_style_algebraicity k) h).congr fun _ _ => by simp

theorem measurable_sum_under_homomorphism {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} (hs : admissible_growth fun π => (s π).card)
    (h : ∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      is_section_transcendence_main_implications Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : is_section_transcendence_main_implications Γ fun π x => ∑ j ∈ s π, φ π x j :=
  (measurable_sum_finite_family schanuel_style_algebraicity D (K := fun π => s π) (fun _ => Finset.univ) (hs.weight_dominate fun _ => by simp)
    (φ := fun π x k => φ π x k.1) (is_section_with_fiber.intro fun Γ' ρ k => h Γ' ρ (fun π => (k π).1) fun π => (k π).2)).congr
    fun π x => (Finset.sum_coe_sort (s π) (φ π x)).symm

theorem measurable_prod_under_homomorphism {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} (hs : admissible_growth fun π => (s π).card)
    (h : ∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      is_section_transcendence_main_implications Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : is_section_transcendence_main_implications Γ fun π x => ∏ j ∈ s π, φ π x j :=
  (measurable_prod_finite_family schanuel_style_algebraicity D (K := fun π => s π) (fun _ => Finset.univ) (hs.weight_dominate fun _ => by simp)
    (φ := fun π x k => φ π x k.1) (is_section_with_fiber.intro fun Γ' ρ k => h Γ' ρ (fun π => (k π).1) fun π => (k π).2)).congr
    fun π x => (Finset.prod_coe_sort (s π) (φ π x)).symm

theorem measurable_det_matrix_family {n : Γ.P → ℕ} {M : ∀ π, Γ.X π → Matrix (Fin (n π)) (Fin (n π)) ℂ} (hn : admissible_growth n)
    (h : is_section_with_fiber Γ (fun π => Fin (n π) × Fin (n π)) fun π x j => M π x j.1 j.2) : is_section_transcendence_main_implications Γ fun π x => (M π x).det :=
  (aeval_preserves_bounded_coefficient_sum schanuel_style_algebraicity D (fun π => (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin (n π) × Fin (n π)) ℤ)).det)
    (degree_function_is_well_founded (g := fun π => n π * (1 + n π)) (hn.mul ((admissible_growth.const 1).add hn)) fun π => by
      simpa using height_of_matrix_det schanuel_style_algebraicity (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin (n π) × Fin (n π)) ℤ))
        fun i j => by simpa using X_is_unit schanuel_style_algebraicity (i, j)) h).congr fun π x => by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp

theorem measurable_sum_finite_type_family {K : Γ.P → Type} (hK : uniform_measure_bound K) {φ : ∀ π, Γ.X π → K π → ℂ} (h : is_section_with_fiber Γ K φ) :
    is_section_transcendence_main_implications Γ fun π x => ∑ k ∈ finset_of_finite (hK.1 π), φ π x k :=
  measurable_sum_finite_family schanuel_style_algebraicity D _ (hK.2.weight_dominate fun π => by
    letI := hK.1 π
    letI : Fintype (K π) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact le_of_eq Finset.card_univ) h

theorem measurable_linear_independence_family {I J : Γ.P → Type} {a : ∀ π, Γ.X π → I π → J π → ℂ} (hI : uniform_measure_bound I) (left_kernel_of_one_minus_eps : uniform_measure_bound J)
    (ha : is_section_with_fiber Γ (fun π => I π × J π) fun π x j => a π x j.1 j.2) :
    norm_decomposition Γ fun π x => LinearIndependent ℂ (a π x) := by
  refine (D.h_wide_submodule (W := I)
    (R := fun π x g => (∀ j, ∑ i ∈ finset_of_finite (hI.1 π), g i * a π x i j = 0) → ∀ i, g i = 0)
    fun Γ' ρ c hc => D.imp (D.h_defs_field (left_kernel_of_one_minus_eps.comp ρ.chain_from_atTop_convergence) fun Γ'' ρ' j =>
      bounded_extensionality D (measurable_sum_finite_type_family schanuel_style_algebraicity D (hI.comp (ρ'.trans ρ).chain_from_atTop_convergence) (is_section_with_fiber.intro fun fiber_intro t_aux i =>
        mul_is_algebraic schanuel_style_algebraicity D (hc.forget_2 (t_aux.trans ρ') i) (ha.forget_2 ((t_aux.trans ρ').trans ρ) fun π => (i π, j (t_aux.par π)))))
        (zero_family_is_algebraic schanuel_style_algebraicity D))
      (D.h_defs_field (hI.comp ρ.chain_from_atTop_convergence) fun Γ'' ρ' i => bounded_extensionality D (hc.forget_2 ρ' i) (zero_family_is_algebraic schanuel_style_algebraicity D))).congr fun π x => ?_
  letI := hI.1 π
  letI : Fintype (I π) := Fintype.ofFinite _
  rw [Fintype.linearIndependent_iff]
  refine forall_congr' fun g => imp_congr ?_ Iff.rfl
  simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rfl

end bounded_height_framework.algebraic_independence_bounding.polynomial_height_and_algebraicity
