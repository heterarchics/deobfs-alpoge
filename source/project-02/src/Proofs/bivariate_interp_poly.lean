import Proofs.transcendence_hypotheses_bundle
import Proofs.frame_weight_bounds

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding.interp_poly_box_grid

open Module reduced_basis_valuation IntermediateField special_subvariety_dynamical_conjectures scheme_height_bounds scheme_height_bounds.matrix_step_function_data_structure scheme_height_bounds.ultraproduct_transfer_framework MvPolynomial
open scoped Classical

abbrev Box (n : ℕ) : Type := Fin (n + 1) × Fin (n + 1)

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem box_injective_x : Function.Injective (box (n := n)) := fun s t h => by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp only [box, Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

def product_ball (a : Box n → k) : MvPolynomial (Fin 2) k := ∑ t, monomial (box t) (a t)

theorem coeff_of_mvpoly_from_finsupp (a : Box n → k) (t : Box n) : (product_ball a).coeff (box t) = a t := by
  simp [product_ball, coeff_monomial, box_injective_x.eq_iff]

theorem interp_poly_eval (a : Box n → k) (z : Fin 2 → K) :
    aeval z (product_ball a) = ∑ t, a t • (z 0 ^ (t.1 : ℕ) * z 1 ^ (t.2 : ℕ)) := by
  simp [product_ball, aeval_monomial, Finsupp.prod_fintype, box, Algebra.smul_def]

theorem interp_poly_ne_zero {a : Box n → k} (h : a ≠ 0) : product_ball a ≠ 0 := fun e =>
  h (funext fun t => by rw [← coeff_of_mvpoly_from_finsupp a t, e]; rfl)

theorem make_instance {z : Fin 2 → K} {G : MvPolynomial (Fin 2) k} (h : smooth_proper_integral_curve.quadratic_extension_data n z G) :
    auxiliary_polynomial_system_height_bound_transcendence (fun t : Box n => G.coeff (box t)) z := by
  have e : product_ball (fun t : Box n => G.coeff (box t)) = G := by
    ext m
    by_cases hm : ∃ t : Box n, box t = m
    · obtain ⟨t, rfl⟩ := hm
      exact coeff_of_mvpoly_from_finsupp _ t
    · have : G.coeff m = 0 := by
        by_contra h0
        have le (i) : m i ≤ n :=
          ((monomial_le_degreeOf i (mem_support_iff.2 h0)).trans (degreeOf_le_totalDegree _ _)).trans h.2.2.2
        exact hm (box_surjective m (le 0) (le 1))
      rw [this, product_ball, coeff_sum]
      exact Finset.sum_eq_zero fun t _ => by rw [coeff_monomial, ite_eq_right fun e => hm ⟨t, e⟩]
  refine ⟨fun h0 => h.2.1 ?_, by rw [← interp_poly_eval, e]; exact h.2.2.1⟩
  rw [← e, h0]
  simp [product_ball]

def frame_point_condition (X : Frame k K) {s M : ℕ} (b : Fin s → k) (L : ℕ) (ξ : Fin M → k) (Q : Fin M → valuation_subring_data_reduced_basis_valuation k K) : Prop :=
  Set.range Q = clamped_quantized_step X b L ∧ ∀ j, ξ j = (Q j).val X.x

end

theorem rational_function {α β : Type} {T : Set β} (hT : T.Countable) {r : α → β → Prop} (h : ∀ b, {a | r a b}.Countable)
    (hr : ∀ a b, r a b → b ∈ T) : {a | ∃ b, r a b}.Countable :=
  (hT.biUnion fun b _ => h b).mono fun a ⟨b, hb⟩ => Set.mem_biUnion (hr a b hb) hb

theorem product_card_le_n {α : Type} (G : Set α) (M : ℕ) : {Q : Fin M → α | Set.range Q = G}.Countable := by
  by_cases h : G.Finite
  · refine (Set.Finite.pi' fun _ : Fin M => h).countable.mono ?_
    rintro Q rfl j
    exact ⟨j, rfl⟩
  · exact Set.countable_empty.mono fun Q hQ => h (by rw [← show Set.range Q = G from hQ]; exact Set.finite_range Q)

variable {Γ Γ' : reduction_problem_data}

theorem sub_2 {W W' : Γ.P → Type} {y} (h : is_section_with_fiber Γ W y) (e : ∀ π, W' π → W π) :
    is_section_with_fiber Γ W' fun π x j => y π x (e π j) := is_section_with_fiber.intro fun _ ρ j => h.forget_2 ρ fun π => e _ (j π)

theorem pull {C X s b} (h : frame_data_structure_transcendence_main_implications Γ C X s b) (ρ : Hom Γ' Γ) : frame_data_structure_transcendence_main_implications Γ' (ρ.pull_2 C)
    (fun π x => X (ρ.par π) (ρ.pt x)) (fun π => s (ρ.par π)) fun π x => b (ρ.par π) (ρ.pt x) :=
  ⟨h.cur.pull ρ, h.x.pull ρ, h.card.comp ρ.chain_from_atTop_convergence, h.adjoin_element_of_sequence.pull ρ⟩

theorem finite_pair_type_is_bounded {P : Type} [has_nat_size P] {n : P → ℕ} (h : admissible_growth n) : uniform_measure_bound fun π => Box (n π) :=
  (uniform_measure_bound.fin (h.add (.const 1))).finprod_2 (uniform_measure_bound.fin (h.add (.const 1)))

variable (perturbation_weight : main_hypotheses_bundle_transcendence_main_implications)
include perturbation_weight

theorem bounded_evaluation_composition (wl : main_transfer_properties) {C X s b} {L M : Γ.P → ℕ} {ξ Q} (h : frame_data_structure_transcendence_main_implications Γ C X s b) (hL : admissible_growth L) (hM : admissible_growth M)
    (hξ : is_section_with_fiber Γ (fun π => Fin (M π)) ξ) (hQ : vanishes_with_type Γ C (fun π => Fin (M π)) Q) :
    norm_decomposition Γ fun π x => frame_point_condition (X π x) (b π x) (L π) (ξ π x) (Q π x) :=
  perturbation_weight.defs.and (wl.clamped_quantized_step h hL hM hQ) (perturbation_weight.defs.h_defs_field (R := fun π x j => ξ π x j = (Q π x j).val (X π x).x) (.fin hM)
    fun _ ρ j => perturbation_weight.cutoff_function_def.eq (hξ.forget_2 ρ j) (perturbation_weight.pl.val (h.cur.pull ρ) (hQ.forget_2 ρ j) (h.x.pull ρ)))

theorem product_type_evaluation_identity {C} {I J : Γ.P → Type} {A Q f} (h : transcendental_extension_transcendental_valuation_approximation_2 Γ C) (hI : uniform_measure_bound I) (left_kernel_of_one_minus_eps : uniform_measure_bound J)
    (hA : is_section_with_fiber Γ (fun π => I π × J π) A) (hQ : vanishes_with_type Γ C J Q) (hf : bounded_and_interpolates_with_type Γ C I f) :
    norm_decomposition Γ fun π x => ∀ t : I π × J π, A π x t = (Q π x t.2).val (f π x t.1) :=
  perturbation_weight.defs.h_defs_field (R := fun π x (t : I π × J π) => A π x t = (Q π x t.2).val (f π x t.1)) (hI.finprod_2 left_kernel_of_one_minus_eps)
    fun _ ρ j => perturbation_weight.cutoff_function_def.eq (hA.forget_2 ρ j)
      (perturbation_weight.pl.val (h.pull ρ) (hQ.forget_2 ρ fun π => (j π).2) (hf.forget_2 ρ fun π => (j π).1))

theorem exists_frame_bound (wl : main_transfer_properties) {P : Type} [has_nat_size P] {V κ : P → Type} {n : P → ℕ} (hn : admissible_growth n) (a : ∀ π, κ π → V π)
    (co : ∀ π, Box (n π) → κ π) (S : ∀ π, (V π → ℂ) → two_generator_field_structure → Prop)
    (hS : ∀ (Γ : reduction_problem_data) (ρ : Γ.P → P) (y : ∀ π, Γ.X π → V (ρ π) → ℂ) C, admissible_growth ρ → is_section_with_fiber Γ (fun π => V (ρ π)) y →
      transcendental_extension_transcendental_valuation_approximation_2 Γ C → norm_decomposition Γ fun π x => S (ρ π) (y π x) (C π x))
    (hc : ∀ π C, thin_condition (a π) fun y => S π y C) :
    bundle_section_predicate V (fun π y => ∃ C : two_generator_field_structure, C.filtered_ring_structure_witt_verschiebung_filtration (2 * n π) ∧ auxiliary_polynomial_system_height_bound_transcendence (fun t => y (a π (co π t))) C.z ∧ S π y C) ∧
      ∀ π, thin_condition (a π) fun y => ∃ C : two_generator_field_structure, C.filtered_ring_structure_witt_verschiebung_filtration (2 * n π) ∧ auxiliary_polynomial_system_height_bound_transcendence (fun t => y (a π (co π t))) C.z ∧ S π y C := by
  have d : uniformly_definable ((reduction_problem_data.lift_to_extended_index P).color_count V) fun π x C => S π x.2 C := fun Γ ρ C hC =>
    hS Γ ρ.par _ C ρ.chain_from_atTop_convergence ((perturbation_weight.defs.var (Γ := .lift_to_extended_index P) V).pull ρ) hC
  refine ⟨perturbation_weight.cur.ex (Γ := (reduction_problem_data.lift_to_extended_index P).color_count V)
    (R := fun π x C => auxiliary_polynomial_system_height_bound_transcendence (fun t => x.2 (a π (co π t))) C.z ∧ S π x.2 C) ((admissible_growth.const 2).mul hn)
    fun Γ ρ C hC => perturbation_weight.defs.and (wl.model hC (hn.comp ρ.chain_from_atTop_convergence)
      (sub_2 ((perturbation_weight.defs.var (Γ := .lift_to_extended_index P) V).pull ρ) fun π t => a _ (co _ t))) (d Γ ρ C hC), fun π c => ?_⟩
  by_cases h0 : (fun t => c (co π t)) = 0
  · refine Set.countable_empty.mono ?_
    rintro y ⟨⟨C, -, h, -⟩, rfl⟩
    exact h.1 h0
  obtain ⟨m, T, hT⟩ := perturbation_weight.cur.list _ (interp_poly_ne_zero h0)
  refine (Set.countable_iUnion fun i => hc π (T i) c).mono ?_
  rintro y ⟨⟨C, -, h, h'⟩, rfl⟩
  obtain ⟨i, hi⟩ := hT C ((interp_poly_eval _ _).trans h.2)
  exact Set.mem_iUnion.2 ⟨i, (hi _ _ d π (PUnit.unit, y)).1 h', rfl⟩

end bounded_height_framework.algebraic_independence_bounding.interp_poly_box_grid
