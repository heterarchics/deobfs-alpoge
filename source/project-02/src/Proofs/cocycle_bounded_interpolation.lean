import Proofs.transcendence_main_implications
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
namespace multiplicative_families_and_complexity
open MvPolynomial reduced_basis_valuation
open scoped Classical

theorem field_pow_int_decomposition {K : Type} [Field K] (a : K) (n : ℤ) : a ^ n = a ^ n.toNat * (a ^ (-n).toNat)⁻¹ := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simp
  · simp [zpow_neg]

section
variable (hD : forcing_relation_axioms) (hT : definable_complex_functions_axioms) (hK : defining_structure)
variable {Γ : reduction_problem_data} {C : ∀ π, Γ.X π → two_generator_field_structure}

theorem bounded_valuation_exists_multiplicative_families_and_complexity (h_product_bound_6 : transcendence_degree_bound_transcendence_main_implications_2) (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) : ∃ g : Γ.P → ℕ, admissible_growth g ∧ ∀ π x, genus_2 ℂ (C π x).K ≤ g π := by
  obtain ⟨n, pairwise_sup_bound, hn⟩ := hC.1
  refine ⟨fun π => n π ^ 2, pairwise_sup_bound.pow (admissible_growth.const 2), fun π x => ?_⟩
  obtain ⟨G, hG, hd, hz⟩ := hn π x
  exact (h_product_bound_6 ℂ (C π x).K (C π x).z G (n π) (C π x).top hG hd hz).2.1

include hT hK

theorem zero_is_cohomologous (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) : bounded_and_interpolates Γ C fun _ _ => 0 :=
  bounded_and_interpolates.congr (hK.const hC hT.zero) fun _ _ => (map_zero _).symm

theorem one_is_cohomologous (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) : bounded_and_interpolates Γ C fun _ _ => 1 :=
  bounded_and_interpolates.congr (hK.const hC hT.one) fun _ _ => (map_one _).symm

theorem nat_valued_function_is_cocycle (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {n : Γ.P → ℕ} (pairwise_sup_bound : admissible_growth n) : bounded_and_interpolates Γ C fun π _ => (n π : (C π _).K) :=
  bounded_and_interpolates.congr (hK.const hC (hT.nat pairwise_sup_bound)) fun _ _ => (map_natCast _ _).symm

theorem cocycle_sub_is_cocycle (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : bounded_and_interpolates Γ C φ) (hψ : bounded_and_interpolates Γ C ψ) :
    bounded_and_interpolates Γ C fun π x => φ π x - ψ π x :=
  bounded_and_interpolates.congr (hK.add hC hφ (hK.mul hC (hK.const hC (hT.neg hT.one)) hψ)) fun _ _ => by simp [sub_eq_add_neg]

theorem cocycle_div_is_cocycle (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : bounded_and_interpolates Γ C φ) (hψ : bounded_and_interpolates Γ C ψ) :
    bounded_and_interpolates Γ C fun π x => φ π x / ψ π x :=
  bounded_and_interpolates.congr (hK.mul hC hφ (hK.inv hC hψ)) fun _ _ => div_eq_mul_inv _ _

theorem scalar_mul_cocycle_is_cocycle (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {a : ∀ π, Γ.X π → ℂ} {φ : ∀ π x, (C π x).K} (ha : is_section_transcendence_main_implications Γ a) (hφ : bounded_and_interpolates Γ C φ) :
    bounded_and_interpolates Γ C fun π x => a π x • φ π x :=
  bounded_and_interpolates.congr (hK.mul hC (hK.const hC ha) hφ) fun _ _ => Algebra.smul_def _ _

omit hT in
theorem existence_transfer_principle {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (cartan_element_bracket_action : admissible_growth e)
    (hb : ∀ π x f, R π x f → ∃ f', element_degree_as_nat ℂ f' ≤ e π ∧ R π x f') (hR : ∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) f,
      bounded_and_interpolates Γ' (ρ.pull_2 C) f → norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) : norm_decomposition Γ fun π x => ∃ f, R π x f :=
  norm_decomposition.congr (hK.ex (W := fun _ => Unit) (R := fun π x f => R π x (f ())) e hC cartan_element_bracket_action
    (fun π x f h => let ⟨f', h1, h2⟩ := hb π x _ h; ⟨fun _ => f', fun _ => h1, h2⟩)
    fun Γ' ρ f hf => hR Γ' ρ (fun π x => f π x ()) (bounded_and_interpolates_with_type.forget_2 hf (Hom.id_2 Γ') fun _ => ()))
    fun _ _ => ⟨fun ⟨f, h⟩ => ⟨fun _ => f, h⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩

omit hT in
include hD in
theorem universal_transfer_principle {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (cartan_element_bracket_action : admissible_growth e)
    (hb : ∀ π x, (∀ f, element_degree_as_nat ℂ f ≤ e π → R π x f) → ∀ f, R π x f) (hR : ∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) f,
      bounded_and_interpolates Γ' (ρ.pull_2 C) f → norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) : norm_decomposition Γ fun π x => ∀ f, R π x f :=
  norm_decomposition.congr (hD.not (existence_transfer_principle hK (R := fun π x f => ¬R π x f) e hC cartan_element_bracket_action
    (fun π x f h => by_contra fun hn => h (hb π x (fun f' hf' => by_contra fun h' => hn ⟨f', hf', h'⟩) f))
    fun Γ' ρ f hf => hD.not (hR Γ' ρ f hf))) fun _ _ => not_exists_not.symm

end
end multiplicative_families_and_complexity
end bounded_height_framework.algebraic_independence_bounding

