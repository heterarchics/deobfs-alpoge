import Proofs.cocycle_bounded_interpolation
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
namespace multiplicative_families_and_complexity
open MvPolynomial reduced_basis_valuation
open scoped Classical

theorem complexity_sum_bound_multiplicative_families_and_complexity (h_divides : height_axioms_hold_transcendence_main_implications) {K : Type} [Field K] [Algebra ℂ K] [alg_closed_char_zero_with_transcendental_ext ℂ K] {ι : Type} (s : Finset ι)
    (f : ι → K) (c : ℕ) (h : ∀ i, element_degree_as_nat ℂ (f i) ≤ c) : element_degree_as_nat ℂ (∑ i ∈ s, f i) ≤ s.card * c := by
  induction s using Finset.induction_on with
  | empty => simpa using (h_divides ℂ K).const 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    exact ((h_divides ℂ K).add _ _).trans (by linarith [h j])

theorem complexity_product_bound (h_divides : height_axioms_hold_transcendence_main_implications) {K : Type} [Field K] [Algebra ℂ K] [alg_closed_char_zero_with_transcendental_ext ℂ K] {ι : Type} (s : Finset ι)
    (f : ι → K) (c : ℕ) (h : ∀ i, element_degree_as_nat ℂ (f i) ≤ c) : element_degree_as_nat ℂ (∏ i ∈ s, f i) ≤ s.card * c := by
  induction s using Finset.induction_on with
  | empty => simpa using (h_divides ℂ K).const 1
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    exact ((h_divides ℂ K).mul _ _).trans (by linarith [h j])

theorem recursive_function_uniqueness {ι K : Type} (S f : Finset ι → K) (op : K → K → K) (g : ι → K) (h0 : f ∅ = S ∅)
    (hS : ∀ s j, j ∉ s → S (insert j s) = op (S s) (g j)) (hf : ∀ s j, j ∉ s → f (insert j s) = op (f s) (g j)) :
    f = S := by
  funext s
  induction s using Finset.induction_on with
  | empty => exact h0
  | insert j s hj ih => rw [hf _ _ hj, ih, hS _ _ hj]

section
variable (hD : forcing_relation_axioms) (hT : definable_complex_functions_axioms) (hK : defining_structure)
variable {Γ : reduction_problem_data} {C : ∀ π, Γ.X π → two_generator_field_structure}
include hD hT hK

omit hT in
theorem complexity_bound_via_recursive_finset (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (left_kernel_of_one_minus_eps : uniform_measure_bound J) {φ : ∀ π x, J π → (C π x).K}
    (hφ : bounded_and_interpolates_with_type Γ C J φ) (S : ∀ π x, Finset (J π) → (C π x).K) (op : ∀ π x, (C π x).K → (C π x).K → (C π x).K)
    (base_result_concludes_main_package : ∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) a b, bounded_and_interpolates Γ' (ρ.pull_2 C) a → bounded_and_interpolates Γ' (ρ.pull_2 C) b →
      bounded_and_interpolates Γ' (ρ.pull_2 C) fun π x => op (ρ.par π) (ρ.pt x) (a π x) (b π x))
    (hu : ∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ), bounded_and_interpolates Γ' (ρ.pull_2 C) fun π x => S (ρ.par π) (ρ.pt x) ∅)
    (hs : ∀ π x s j, j ∉ s → S π x (insert j s) = op π x (S π x s) (φ π x j))
    {e : Γ.P → ℕ} (cartan_element_bracket_action : admissible_growth e) (hb : ∀ π x s, element_degree_as_nat ℂ (S π x s) ≤ e π) :
    bounded_and_interpolates Γ C fun π x => S π x Finset.univ := by
  refine hK.graph hC cartan_element_bracket_action (fun π x => hb π x _) fun Γ' ρ ψ hψ => ?_
  refine norm_decomposition.congr (hK.ex (W := fun π => Finset (J (ρ.par π)))
    (R := fun π x f => f ∅ = S (ρ.par π) (ρ.pt x) ∅ ∧ (∀ sj : Finset (J (ρ.par π)) × J (ρ.par π), sj.2 ∉ sj.1 →
      f (insert sj.2 sj.1) = op (ρ.par π) (ρ.pt x) (f sj.1) (φ (ρ.par π) (ρ.pt x) sj.2)) ∧ ψ π x = f Finset.univ)
    (fun π => e (ρ.par π)) (hC.pull ρ) (cartan_element_bracket_action.comp ρ.chain_from_atTop_convergence) (fun π x f hf => ⟨f, fun s => ?_, hf⟩)
      fun Γ'' ρ' f hf => ?_)
    fun π x => ⟨fun h => ⟨S (ρ.par π) (ρ.pt x), rfl, fun sj hj => hs _ _ _ _ hj, h⟩, fun ⟨f, h0, h1, h2⟩ => ?_⟩
  · rw [recursive_function_uniqueness (S (ρ.par π) (ρ.pt x)) f _ _ hf.1 (fun s j hj => hs _ _ s j hj) fun s j hj => hf.2.1 (s, j) hj]
    exact hb _ _ s
  · have A : norm_decomposition Γ'' fun π x => f π x ∅ = S (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)) ∅ :=
      hK.eq (hC.pull (ρ'.trans ρ)) (bounded_and_interpolates_with_type.forget_2 hf (Hom.id_2 Γ'') fun _ => ∅) (hu Γ'' (ρ'.trans ρ))
    have B : norm_decomposition Γ'' fun π x => ∀ sj : Finset (J (ρ.par (ρ'.par π))) × J (ρ.par (ρ'.par π)), sj.2 ∉ sj.1 →
        f π x (insert sj.2 sj.1) = op (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)) (f π x sj.1)
          (φ (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)) sj.2) :=
      hD.h_defs_field (uniform_measure_bound.finprod_2 (uniform_measure_bound.finite_witness_for_adjoin (left_kernel_of_one_minus_eps.comp (ρ'.trans ρ).chain_from_atTop_convergence)) (left_kernel_of_one_minus_eps.comp (ρ'.trans ρ).chain_from_atTop_convergence)) fun h_45 h_rho_properties sj =>
        norm_decomposition.congr (hD.imp (hD.pure (Γ := h_45) fun π => (sj π).2 ∉ (sj π).1)
          (hK.eq (hC.pull (h_rho_properties.trans (ρ'.trans ρ))) (bounded_and_interpolates_with_type.forget_2 hf h_rho_properties fun π => insert (sj π).2 (sj π).1)
            (base_result_concludes_main_package h_45 (h_rho_properties.trans (ρ'.trans ρ)) _ _ (bounded_and_interpolates_with_type.forget_2 hf h_rho_properties fun π => (sj π).1)
              (bounded_and_interpolates_with_type.forget_2 hφ (h_rho_properties.trans (ρ'.trans ρ)) fun π => (sj π).2)))) fun _ _ => Iff.rfl
    have integral_valuation_lift : norm_decomposition Γ'' fun π x => ψ (ρ'.par π) (ρ'.pt x) = f π x Finset.univ :=
      hK.eq (hC.pull (ρ'.trans ρ)) (hψ.pull ρ') (bounded_and_interpolates_with_type.forget_2 hf (Hom.id_2 Γ'') fun _ => Finset.univ)
    exact norm_decomposition.congr (hD.and A (hD.and B integral_valuation_lift)) fun _ _ => Iff.rfl
  · rw [h2, recursive_function_uniqueness (S (ρ.par π) (ρ.pt x)) f _ _ h0 (fun s j hj => hs _ _ s j hj) fun s j hj => h1 (s, j) hj]

theorem sum_of_multiplicative_family (h_divides : height_axioms_hold_transcendence_main_implications) (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (left_kernel_of_one_minus_eps : uniform_measure_bound J)
    {φ : ∀ π x, J π → (C π x).K} (hφ : bounded_and_interpolates_with_type Γ C J φ) : bounded_and_interpolates Γ C fun π x => ∑ j, φ π x j := by
  obtain ⟨c, matrix_product_identity_implication, hc⟩ := hφ.1
  obtain ⟨c', h_matrix_product, hc'⟩ := matrix_product_identity_implication.exists_bound_on_sigma
  exact complexity_bound_via_recursive_finset hD hK hC left_kernel_of_one_minus_eps hφ (fun π x s => ∑ j ∈ s, φ π x j) (fun _ _ a b => a + b)
    (fun _ ρ _ _ ha hb => hK.add (hC.pull ρ) ha hb)
    (fun _ ρ => bounded_and_interpolates.congr (zero_is_cohomologous hT hK (hC.pull ρ)) fun _ _ => Finset.sum_empty)
    (fun π x s j hj => by rw [Finset.sum_insert hj, add_comm]) (left_kernel_of_one_minus_eps.2.mul h_matrix_product) fun π x s =>
      (complexity_sum_bound_multiplicative_families_and_complexity h_divides s _ _ fun j => (hc ⟨π, j⟩ x).trans (hc' π j)).trans
        (Nat.mul_le_mul_right _ ((Finset.card_le_univ s).trans Nat.card_eq_fintype_card.ge))

theorem prod_of_multiplicative_family (h_divides : height_axioms_hold_transcendence_main_implications) (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (left_kernel_of_one_minus_eps : uniform_measure_bound J)
    {φ : ∀ π x, J π → (C π x).K} (hφ : bounded_and_interpolates_with_type Γ C J φ) : bounded_and_interpolates Γ C fun π x => ∏ j, φ π x j := by
  obtain ⟨c, matrix_product_identity_implication, hc⟩ := hφ.1
  obtain ⟨c', h_matrix_product, hc'⟩ := matrix_product_identity_implication.exists_bound_on_sigma
  exact complexity_bound_via_recursive_finset hD hK hC left_kernel_of_one_minus_eps hφ (fun π x s => ∏ j ∈ s, φ π x j) (fun _ _ a b => a * b)
    (fun _ ρ _ _ ha hb => hK.mul (hC.pull ρ) ha hb)
    (fun _ ρ => bounded_and_interpolates.congr (one_is_cohomologous hT hK (hC.pull ρ)) fun _ _ => Finset.prod_empty)
    (fun π x s j hj => by rw [Finset.prod_insert hj, mul_comm]) (left_kernel_of_one_minus_eps.2.mul h_matrix_product) fun π x s =>
      (complexity_product_bound h_divides s _ _ fun j => (hc ⟨π, j⟩ x).trans (hc' π j)).trans
        (Nat.mul_le_mul_right _ ((Finset.card_le_univ s).trans Nat.card_eq_fintype_card.ge))

theorem pow_nat_of_multiplicative (h_divides : height_axioms_hold_transcendence_main_implications) (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {φ : ∀ π x, (C π x).K} (hφ : bounded_and_interpolates Γ C φ) {n : Γ.P → ℕ}
    (pairwise_sup_bound : admissible_growth n) : bounded_and_interpolates Γ C fun π x => φ π x ^ n π :=
  bounded_and_interpolates.congr (prod_of_multiplicative_family hD hT hK h_divides hC (uniform_measure_bound.fin pairwise_sup_bound) (φ := fun π x _ => φ π x) (bounded_and_interpolates_with_type.intro fun _ ρ _ => hφ.pull ρ))
    fun _ _ => (Fin.prod_const _ _).symm

theorem pow_int_of_multiplicative (h_divides : height_axioms_hold_transcendence_main_implications) (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {φ : ∀ π x, (C π x).K} (hφ : bounded_and_interpolates Γ C φ) {n : Γ.P → ℤ}
    (pairwise_sup_bound : admissible_growth n) : bounded_and_interpolates Γ C fun π x => φ π x ^ n π :=
  bounded_and_interpolates.congr (hK.mul hC (pow_nat_of_multiplicative hD hT hK h_divides hC hφ (pairwise_sup_bound.int_nat_abs.weight_dominate fun π => by omega))
    (hK.inv hC (pow_nat_of_multiplicative hD hT hK h_divides hC hφ (pairwise_sup_bound.int_nat_abs.weight_dominate fun π => by omega)))) fun _ _ => field_pow_int_decomposition _ _

theorem aeval_of_multiplicative_pair (h_divides : height_axioms_hold_transcendence_main_implications) (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {φ ψ : ∀ π x, (C π x).K} {y : ∀ π, Γ.X π → ℕ × ℕ → ℂ}
    {D : Γ.P → ℕ} (cubic_expansion_param : admissible_growth D) (hφ : bounded_and_interpolates Γ C φ) (hψ : bounded_and_interpolates Γ C ψ) (hy : is_section_with_fiber Γ (fun _ => ℕ × ℕ) y) :
    bounded_and_interpolates Γ C fun π x => aeval ![φ π x, ψ π x] (q_cross_term (D π) (y π x)) := by
  have left_kernel_of_one_minus_eps : uniform_measure_bound fun π => Fin (D π + 1) × Fin (D π + 1) :=
    (uniform_measure_bound.fin (cubic_expansion_param.add (admissible_growth.const 1))).finprod_2 (uniform_measure_bound.fin (cubic_expansion_param.add (admissible_growth.const 1)))
  refine bounded_and_interpolates.congr (sum_of_multiplicative_family hD hT hK h_divides hC left_kernel_of_one_minus_eps (φ := fun π x j => algebraMap ℂ _ (y π x ((j.1 : ℕ), (j.2 : ℕ))) *
    φ π x ^ (j.1 : ℕ) * ψ π x ^ (j.2 : ℕ)) (bounded_and_interpolates_with_type.intro fun Γ' ρ j => ?_)) fun π x => ?_
  · have t1 : admissible_growth fun π => ((j π).1 : ℕ) := (cubic_expansion_param.comp ρ.chain_from_atTop_convergence).weight_dominate fun π => Nat.lt_succ_iff.mp (j π).1.isLt
    have t2 : admissible_growth fun π => ((j π).2 : ℕ) := (cubic_expansion_param.comp ρ.chain_from_atTop_convergence).weight_dominate fun π => Nat.lt_succ_iff.mp (j π).2.isLt
    exact hK.mul (hC.pull ρ) (hK.mul (hC.pull ρ) (hK.const (hC.pull ρ)
      (is_section_with_fiber.forget_2 hy ρ fun π => (((j π).1 : ℕ), ((j π).2 : ℕ)))) (pow_nat_of_multiplicative hD hT hK h_divides (hC.pull ρ) (hφ.pull ρ) t1))
        (pow_nat_of_multiplicative hD hT hK h_divides (hC.pull ρ) (hψ.pull ρ) t2)
  · simp only [q_cross_term, map_sum, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    rw [Finset.sum_product, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]

end
end multiplicative_families_and_complexity
end bounded_height_framework.algebraic_independence_bounding

