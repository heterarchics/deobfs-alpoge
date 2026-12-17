module
public import Proofs.global_covering_bounds
public import Proofs.bounded_section_basis
public import Proofs.injective_avoidance_core
public import Proofs.index_type_convenience
import Proofs.conductor_discriminant_bound

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {s : graph_data_with_weight_condition} {d : ℕ}

structure admissible_family_structure (s : graph_data_with_weight_condition) (d : ℕ) (Ω : Type) : Type 1 where
  clamped_quantized_step : s.σ.Γ → bounded_by_Q s.σ.g d
  X : Ω → geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d
  J : Ω → ℝ
  e : ∀ o, Fin (basis_count_formula s.σ.g d) → (X o).K
  C : ∀ o, global_covering_structure clamped_quantized_step (X o) (e o)
  size_le : ∀ o, (X o).size ≤ J o
  admissible : ∀ o, (X o).generating_condition_with_local (J o) (e o)
  aeval_mem_iff_coeff_mem : ∀ i, (fun o => (C o).π.coeff i) ∈ bounded_subring_linear_recurrence_and_polynomial_bounds (fun o => (X o).F) J
  scaled_element_in_ring : ∀ i, (fun o => (C o).a i) ∈ bounded_subring_linear_recurrence_and_polynomial_bounds (fun o => (X o).F) J

abbrev admissible_family_structure.admissible_family_coefficient_space {Ω : Type} (V : admissible_family_structure s d Ω) : Type := bounded_subring_linear_recurrence_and_polynomial_bounds (fun o => (V.X o).F) V.J

abbrev admissible_family_structure.gen_element_of_index_schanuel_main_existence {Ω : Type} (V : admissible_family_structure s d Ω) (o : Ω) : V.admissible_family_coefficient_space →+* (V.X o).F :=
  bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o

structure reduced_family_structure (hT : combined_properties_bundle_structure) (s : graph_data_with_weight_condition) (d : ℕ) (Ω : Type) : Type 1 extends admissible_family_structure s d Ω where
  f : ∀ o, fiber_index_type s.σ.g → (X o).K
  lam : Ω → fiber_index_type s.σ.g → ℝ
  lift_scale_factor : ℕ
  lift_to_QD : ℝ
  reduced : ∀ o (k : valuation_subring_structure s.σ.g), reduced_basis_structure ((X o).core_K_indexed k.1) (((C o).build_covering_data hT).kahler_span ((X o).core_K_indexed k.1) k.1)
    (((C o).build_covering_data hT).norm s.local_height_error_bound k.1) (lift_scale_factor * ((discr (X o).F).natAbs : ℝ) ^ lift_scale_factor) (fun a => f o ⟨k, a⟩)
    fun a => lam o ⟨k, a⟩
  bounded : ∀ i, bounded_section_structure X J e (clamped_quantized_step s.σ.base_point_of_sigma) i.1.1 fun o => f o i
  lam_pos_parameter_bounds_inequalities : ∀ o i, 0 < lam o i
  log_lam_le_T : ∀ o i, |Real.log (lam o i)| ≤ lift_to_QD * J o

theorem geometric_setup_linear_recurrence_and_polynomial_bounds.size_L_at_least_one {g : ℕ} (X : geometric_setup_linear_recurrence_and_polynomial_bounds g d) : 1 ≤ X.size :=
  conductor_lower_bound_one _

theorem geometric_setup_linear_recurrence_and_polynomial_bounds.degree_le_size {g : ℕ} (X : geometric_setup_linear_recurrence_and_polynomial_bounds g d) : bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system X.F ≤ X.size :=
  conductor_lower_bound_discriminant _

theorem admissible_family_structure.lam_ge_1 {Ω : Type} (V : admissible_family_structure s d Ω) (o : Ω) : 1 ≤ V.J o :=
  (V.X o).size_L_at_least_one.trans (V.size_le o)

theorem le_one_max_one_self (a : ℝ) : a ≤ 1 * max 1 a := by
  rw [one_mul]
  exact le_max_right _ _

private def bounded_subring_linear_recurrence_and_polynomial_bounds.ring_hom_of_height_bound {Ω Ω' : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)]
    {H : Ω → ℝ} (φ : Ω' → Ω) {H' : Ω' → ℝ} (C : ℝ) (hH : ∀ o, H (φ o) ≤ C * max 1 (H' o)) :
    bounded_subring_linear_recurrence_and_polynomial_bounds F H →+* bounded_subring_linear_recurrence_and_polynomial_bounds (fun o => F (φ o)) H' where
  toFun x := ⟨fun o => x.1 (φ o), bounded_subring_linear_recurrence_and_polynomial_bounds.pullback_bounded φ C hH x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem localized_ring_of_ratios.pullback_bounded {Ω Ω' : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)]
    {H : Ω → ℝ} {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o}
    (φ : Ω' → Ω) {H' : Ω' → ℝ} (C : ℝ) (hH : ∀ o, H (φ o) ≤ C * max 1 (H' o)) {w : ∀ o, K o}
    (hw : w ∈ localized_ring_of_ratios F H x y) :
    (fun o => w (φ o)) ∈ localized_ring_of_ratios (fun o => F (φ o)) H' (fun o => x (φ o)) (fun o => y (φ o)) := by
  obtain ⟨P, Q, h⟩ := hw
  set ψ := bounded_subring_linear_recurrence_and_polynomial_bounds.ring_hom_of_height_bound (F := F) φ C hH
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ (R : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X][Y]) o, eval_ring_hom_linear_recurrence_and_polynomial_bounds (fun o => x (φ o)) (fun o => y (φ o)) o
      (R.map (mapRingHom ψ)) = eval_ring_hom_linear_recurrence_and_polynomial_bounds x y (φ o) R := fun R o => by
    simp only [eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds, Polynomial.map_map, Polynomial.mapRingHom_comp]
    rfl
  exact ⟨P.map (mapRingHom ψ), Q.map (mapRingHom ψ), fun o => by rw [homogeneous_form_eval_diophantine_approximation_main_2, homogeneous_form_eval_diophantine_approximation_main_2]; exact h (φ o)⟩
theorem bounded_section_structure.reindex_T {g : ℕ} {Ω Ω' : Type} {X : Ω → geometric_setup_linear_recurrence_and_polynomial_bounds g d} {J : Ω → ℝ}
    {e : ∀ o, Fin (basis_count_formula g d) → (X o).K} {c : ℕ} {la : Fin 3 → Fin (basis_count_formula g d) → Fin (c + 1)} {k : ℕ}
    {t : ∀ o, (X o).K} (h : bounded_section_structure X J e la k t) (φ : Ω' → Ω) :
    bounded_section_structure (fun o => X (φ o)) (fun o => J (φ o)) (fun o => e (φ o)) la k fun o => t (φ o) :=
  ⟨fun o => h.mem (φ o), localized_ring_of_ratios.pullback_bounded φ 1 (fun _ => le_one_max_one_self _) h.bounded⟩

def admissible_family_structure.reindex_T {Ω Ω' : Type} (V : admissible_family_structure s d Ω) (φ : Ω' → Ω) : admissible_family_structure s d Ω' where
  clamped_quantized_step := V.clamped_quantized_step
  X o := V.X (φ o)
  J o := V.J (φ o)
  e o := V.e (φ o)
  C o := V.C (φ o)
  size_le o := V.size_le (φ o)
  admissible o := V.admissible (φ o)
  aeval_mem_iff_coeff_mem i := bounded_subring_linear_recurrence_and_polynomial_bounds.pullback_bounded (F := fun o => (V.X o).F) (H' := fun o => V.J (φ o))
    (x := fun o => (V.C o).π.coeff i) φ 1 (fun _ => le_one_max_one_self _) (V.aeval_mem_iff_coeff_mem i)
  scaled_element_in_ring i := bounded_subring_linear_recurrence_and_polynomial_bounds.pullback_bounded (F := fun o => (V.X o).F) (H' := fun o => V.J (φ o))
    (x := fun o => (V.C o).a i) φ 1 (fun _ => le_one_max_one_self _) (V.scaled_element_in_ring i)

def reduced_family_structure.reindex_T {hT : combined_properties_bundle_structure} {Ω Ω' : Type} (V : reduced_family_structure hT s d Ω) (φ : Ω' → Ω) :
    reduced_family_structure hT s d Ω' where
  toadmissible_family_structure := V.toadmissible_family_structure.reindex_T φ
  f o := V.f (φ o)
  lam o := V.lam (φ o)
  lift_scale_factor := V.lift_scale_factor
  lift_to_QD := V.lift_to_QD
  reduced o := V.reduced (φ o)
  bounded i := (V.bounded i).reindex_T φ
  lam_pos_parameter_bounds_inequalities o := V.lam_pos_parameter_bounds_inequalities (φ o)
  log_lam_le_T o := V.log_lam_le_T (φ o)

structure graph_data_with_weight_condition.admissible_data_condition_linear_recurrence_and_polynomial_bounds (s : graph_data_with_weight_condition) : Prop where
  cubic_growth_dominance : s.β.tree_data_validity
  exists_independent_single_family : s.β.injective_avoidance_condition
  injective : Function.Injective (Sum.elim (fun multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 : s.σ.Γ × Fin 3 => s.σ.s multilinear_expansion_multilinear_expansion_and_weighted_bounds_2.1 multilinear_expansion_multilinear_expansion_and_weighted_bounds_2.2) s.basis)
  ne : ∀ l i, s.β.index_to_element_map l ≠ s.basis i

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
