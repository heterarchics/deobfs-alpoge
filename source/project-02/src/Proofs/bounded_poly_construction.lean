import Proofs.dual_module_truncation
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.bounded_poly_construction
open MvPolynomial
open scoped Classical

theorem pair_count_is_bounded {P : Type} [has_nat_size P] {D : P → ℕ} (hD : admissible_growth D) :
    admissible_growth fun π => (Finset.range (D π + 1) ×ˢ Finset.range (D π + 1)).card := by
  simp only [Finset.card_product, Finset.card_range]
  exact (hD.add (admissible_growth.const 1)).mul (hD.add (admissible_growth.const 1))

theorem finite_pair_type_is_bounded {P : Type} [has_nat_size P] {D : P → ℕ} (hD : admissible_growth D) :
    uniform_measure_bound fun π => Fin (D π + 1) × Fin (D π + 1) := by
  refine ⟨fun _ => inferInstance, ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  exact (hD.add (admissible_growth.const 1)).mul (hD.add (admissible_growth.const 1))

theorem eval_of_pair_is_bounded_family (hT : definable_complex_functions_axioms) {Γ : reduction_problem_data} {D : Γ.P → ℕ} {y a} (hD : admissible_growth D)
    (hy : is_section_with_fiber Γ (fun _ => ℕ × ℕ) y) (ha : is_section_with_fiber Γ (fun _ => Fin 2) a) :
    is_section_transcendence_main_implications Γ fun π x => eval (a π x) (q_cross_term (D π) (y π x)) := by
  refine is_section_transcendence_main_implications.congr (hT.sum (s := fun π => Finset.range (D π + 1) ×ˢ Finset.range (D π + 1))
    (φ := fun π x m => y π x m * a π x 0 ^ m.1 * a π x 1 ^ m.2) (pair_count_is_bounded hD) ?_)
    (fun π x => eval_truncation_as_sum _ _ _)
  intro Γ' ρ j hj
  have hj1 : admissible_growth fun π => (j π).1 := (hD.comp ρ.chain_from_atTop_convergence).weight_dominate fun π => by
    have := hj π; simp only [Finset.mem_product, Finset.mem_range] at this; omega
  have hj2 : admissible_growth fun π => (j π).2 := (hD.comp ρ.chain_from_atTop_convergence).weight_dominate fun π => by
    have := hj π; simp only [Finset.mem_product, Finset.mem_range] at this; omega
  exact hT.mul (hT.mul (hy.forget_2 ρ j) (hT.pow (ha.forget_2 ρ fun _ => 0) hj1)) (hT.pow (ha.forget_2 ρ fun _ => 1) hj2)

theorem ext_of_bounded_is_bounded (hL : forcing_relation_axioms) (hT : definable_complex_functions_axioms) {Γ : reduction_problem_data} {D : Γ.P → ℕ}
    {u : ∀ π, Γ.X π → Fin (D π + 1) × Fin (D π + 1) → ℂ}
    (hu : is_section_with_fiber Γ (fun π => Fin (D π + 1) × Fin (D π + 1)) u) :
    is_section_with_fiber Γ (fun _ => ℕ × ℕ) fun π x => ext (D π) (u π x) := by
  apply is_section_with_fiber.intro
  intro Γ' ρ j
  exact hT.ite (hL.pure fun π => (j π).1 ≤ D (ρ.par π) ∧ (j π).2 ≤ D (ρ.par π))
    (hu.forget_2 ρ fun π => (⟨(j π).1 % (D (ρ.par π) + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
      ⟨(j π).2 % (D (ρ.par π) + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)) hT.zero

theorem zero_family_is_bounded (hT : definable_complex_functions_axioms) {Γ : reduction_problem_data} : is_section_with_fiber Γ (fun _ => Fin 2) fun _ _ _ => 0 :=
  is_section_with_fiber.intro fun _ _ _ => hT.zero

theorem nonzero_evaluation_exists_bounded_poly_construction (hL : forcing_relation_axioms) (hT : definable_complex_functions_axioms) {Γ : reduction_problem_data} {D : Γ.P → ℕ} {y} (hD : admissible_growth D)
    (hy : is_section_with_fiber Γ (fun _ => ℕ × ℕ) y) :
    norm_decomposition Γ fun π x => ∃ t : Fin 2 → ℂ, eval t (q_cross_term (D π) (y π x)) ≠ eval 0 (q_cross_term (D π) (y π x)) := by
  refine hL.h_congr_2 fun Γ' ρ a ha => ?_
  exact hT.ne (eval_of_pair_is_bounded_family hT (hD.comp ρ.chain_from_atTop_convergence) (hy.pull ρ) ha) (eval_of_pair_is_bounded_family hT (hD.comp ρ.chain_from_atTop_convergence) (hy.pull ρ) (zero_family_is_bounded hT))

theorem constructed_poly_degree_bound_bounded_poly_construction (hL : forcing_relation_axioms) (hT : definable_complex_functions_axioms) {Γ : reduction_problem_data} {D : Γ.P → ℕ} {y} (hD : admissible_growth D)
    (hy : is_section_with_fiber Γ (fun _ => ℕ × ℕ) y) : norm_decomposition Γ fun π x => (q_cross_term (D π) (y π x)).totalDegree ≤ D π := by
  refine norm_decomposition.congr (hL.h_defs_field (R := fun π x w => D π < (w.1 : ℕ) + w.2 → y π x ((w.1 : ℕ), (w.2 : ℕ)) = 0)
    (finite_pair_type_is_bounded hD) fun Γ' ρ j => hL.imp
    (hL.pure fun π => D (ρ.par π) < ((j π).1 : ℕ) + (j π).2)
    (hT.eq (hy.forget_2 ρ fun π => (((j π).1 : ℕ), ((j π).2 : ℕ))) hT.zero)) fun π x => ?_
  rw [truncation_totalDegree_le_iff_vanishing, Prod.forall]

theorem constructed_poly_irreducible_with_degree_bound (hL : forcing_relation_axioms) (hT : definable_complex_functions_axioms) {Γ : reduction_problem_data} {D : Γ.P → ℕ} {y} (hD : admissible_growth D)
    (hy : is_section_with_fiber Γ (fun _ => ℕ × ℕ) y) :
    norm_decomposition Γ fun π x => Irreducible (q_cross_term (D π) (y π x)) ∧ (q_cross_term (D π) (y π x)).totalDegree ≤ D π := by
  have hfac : norm_decomposition Γ fun π x => ∃ u v : Fin (D π + 1) × Fin (D π + 1) → ℂ,
      (∃ t, eval t (q_cross_term (D π) (ext (D π) u)) ≠ eval 0 (q_cross_term (D π) (ext (D π) u))) ∧
      (∃ t, eval t (q_cross_term (D π) (ext (D π) v)) ≠ eval 0 (q_cross_term (D π) (ext (D π) v))) ∧
      ∀ t, eval t (q_cross_term (D π) (y π x)) = eval t (q_cross_term (D π) (ext (D π) u)) * eval t (q_cross_term (D π) (ext (D π) v)) := by
    refine hL.h_congr_2 fun Γ' ρ u hu => ?_
    refine hL.h_congr_2 fun Γ'' ρ' v frame_derivative_formula => ?_
    have hD' := (hD.comp ρ.chain_from_atTop_convergence).comp ρ'.chain_from_atTop_convergence
    have hu' := ext_of_bounded_is_bounded hL hT (hu.pull ρ')
    have hv' := ext_of_bounded_is_bounded hL hT frame_derivative_formula
    have hy' := (hy.pull ρ).pull ρ'
    refine hL.and (nonzero_evaluation_exists_bounded_poly_construction hL hT hD' hu') (hL.and (nonzero_evaluation_exists_bounded_poly_construction hL hT hD' hv') ?_)
    refine hL.h_wide_submodule fun fiber_intro t_aux t ht => ?_
    have size_l_bound := hD'.comp t_aux.chain_from_atTop_convergence
    exact hT.eq (eval_of_pair_is_bounded_family hT size_l_bound (hy'.pull t_aux) ht)
      (hT.mul (eval_of_pair_is_bounded_family hT size_l_bound (hu'.pull t_aux) ht) (eval_of_pair_is_bounded_family hT size_l_bound (hv'.pull t_aux) ht))
  refine norm_decomposition.congr (hL.and (constructed_poly_degree_bound_bounded_poly_construction hL hT hD hy) (hL.and (nonzero_evaluation_exists_bounded_poly_construction hL hT hD hy) (hL.not hfac)))
    fun π x => ?_
  constructor
  · rintro ⟨hi, hd⟩; exact ⟨hd, (bivariate_poly_irreducible_iff_grid_factorization hd).1 hi⟩
  · rintro ⟨hd, hi⟩; exact ⟨(bivariate_poly_irreducible_iff_grid_factorization hd).2 hi, hd⟩

end bounded_height_framework.algebraic_independence_bounding.bounded_poly_construction
