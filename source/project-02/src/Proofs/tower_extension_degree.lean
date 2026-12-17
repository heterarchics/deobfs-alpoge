module
public import Proofs.bounded_poly_approximation_mono
public import Proofs.bounded_model_cocycle
public import Proofs.iterate_bound_computability
public import Proofs.monotone_bound_tower_ext
public import Proofs.diophantine_approximation_existence
public import Proofs.bounded_approximation_structure
public import Proofs.pointwise_to_global_section

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {G : ℕ → ℕ} {s : graph_data_with_weight_condition} {d b : ℕ} {Ω : Type}

theorem admissible_family_structure.model_bounded.tower_extension_exists (hG : good_function_structure_probabilistic_independence_bounds G) (hT : combined_properties_bundle_structure) (hs : s.model_bounded b) (hd : d ≤ b)
    {V : admissible_family_structure s d Ω} (hV : V.model_bounded b) :
    ∃ W : reduced_family_structure hT s d Ω, W.toadmissible_family_structure = V ∧ W.model_bounded (iterated_99_composition^[6] G b) := by
  have h_place_height_2 : b ≤ iterated_99_composition^[5] G b := hG.base_bound_implies_iterate_bound 5 le_rfl
  have key : ∀ (k : valuation_subring_structure s.σ.g) (o : Ω), ∃ (f : Fin (fiber_dim_formula s.σ.g k.1) → (V.X o).K)
      (lam : Fin (fiber_dim_formula s.σ.g k.1) → ℝ),
      reduced_basis_structure ((V.X o).core_K_indexed k.1) (((V.C o).build_covering_data hT).kahler_span ((V.X o).core_K_indexed k.1) k.1)
        (((V.C o).build_covering_data hT).norm s.local_height_error_bound k.1)
        ((iterated_99_composition^[5] G (iterated_99_composition^[5] G b) : ℕ) * ((discr (V.X o).F).natAbs : ℝ) ^ iterated_99_composition^[5] G (iterated_99_composition^[5] G b)) f lam ∧
      ∀ a, (V.X o).membership_with_approximation (V.J o) (V.e o) (V.clamped_quantized_step s.σ.base_point_of_sigma) k.1 (iterated_99_composition^[5] G (iterated_99_composition^[5] G b)) (f a) ∧
        0 < lam a ∧ |Real.log (lam a)| ≤ (iterated_99_composition^[5] G (iterated_99_composition^[5] G b) : ℕ) * V.J o := fun k o =>
    (hV.main_approximation_bound_linear_recurrence_and_polynomial_bounds hG hs hd o).existence_lattice_point_bound hG (hs.mono h_place_height_2) hT (hd.trans h_place_height_2) (V.fiber_property_J o)
      (V.size_le o) k
  choose f lam hf using key
  have hL : iterated_99_composition^[5] G (iterated_99_composition^[5] G b) ≤ iterated_99_composition^[6] G b := by
    have h1 := hG.iterate_composition_bound_fast_growing_iterate_bounds_3 (i := 1) (k := 5) (l := 5) (b := b)
      (x := iterated_99_composition^[5] G ((iterated_99_composition^[5] G)^[1] b)) le_rfl le_rfl
    rw [Function.iterate_one] at h1
    exact hG.bounded_composite_iterate_bound (k := 5) (n := 1 + 1) (by norm_num) h1
  generalize iterated_99_composition^[5] G (iterated_99_composition^[5] G b) = L at hf hL
  refine ⟨{ toadmissible_family_structure := V
            f := fun o i => f i.1 o i.2
            lam := fun o i => lam i.1 o i.2
            lift_scale_factor := L
            lift_to_QD := (L : ℝ)
            reduced := fun o k => (hf k o).1
            bounded := fun i => pointwise_condition_implies_global fun o => ((hf i.1 o).2 i.2).1
            lam_pos_parameter_bounds_inequalities := fun o i => ((hf i.1 o).2 i.2).2.1
            log_lam_le_T := fun o i => ((hf i.1 o).2 i.2).2.2 }, rfl, ?_⟩
  exact ⟨hV.mono (hG.base_bound_implies_iterate_bound 6 le_rfl), fun o i => ((hf i.1 o).2 i.2).1.mono hL, hL, Nat.cast_le.2 hL⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
