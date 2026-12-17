import Proofs.height_bound_statements
import Proofs.projective_nullstellensatz

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.jacobi_extension_height
open MvPolynomial effective_nullstellensatz_projective

theorem map_preserves_weighted_homogeneity_jacobi_extension_height {R S σ σ' : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {p : MvPolynomial (σ ⊕ σ') R} {M m : ℕ}
    (hp : p.IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) (M, m)) :
    (map f p).IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (1, 1))
      (M + m, m) := by
  have key : ∀ d : σ ⊕ σ' →₀ ℕ,
      Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (1, 1)) d =
        ((Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) d).1 +
          (Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) d).2,
          (Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) d).2) := by
    intro d
    refine Prod.ext ?_ ?_ <;>
      simp only [Finsupp.weight_apply, Finsupp.sum, Prod.fst_sum, Prod.snd_sum,
        ← Finset.sum_add_distrib] <;>
      refine Finset.sum_congr rfl fun i _ => ?_ <;> rcases i with i | i <;> simp
  intro d hd
  rw [coeff_map] at hd
  rw [key, hp fun h => hd (by rw [h, map_zero])]

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

def extend_system_to_field (s : auxiliary_polynomial_data_height_bound_growth_functions ρ) (F : Type) [Field F] [Algebra k F] :
    decomposition_data_divisor_weight_renamings.auxiliary_polynomial_data_height_bound_growth_functions F (∅ : Set (Fin (r + 1))) where
  m := s.m
  W := s.M + s.m
  k := 1
  N := s.N
  σ p := map (algebraMap k F) (s.σ p.1 p.2)
  pos := s.pos
  homogeneous p := by
    convert map_preserves_weighted_homogeneity_jacobi_extension_height (algebraMap k F) (s.homogeneous p.1 p.2) using 2
    funext l
    cases l
    all_goals simp

theorem extended_eval_equals_aeval (s : auxiliary_polynomial_data_height_bound_growth_functions ρ) (F : Type) [Field F] [Algebra k F] {L : Type}
    [Field L] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (a : Fin s.N) (b : Fin (r + 1))
    (x y : Fin (r + 1) → L) :
    (extend_system_to_field s F).tensor_table_evaluate a b x y = aeval (Sum.elim x y) (s.σ a b) := by
  simp only [decomposition_data_divisor_weight_renamings.auxiliary_polynomial_data_height_bound_growth_functions.tensor_table_evaluate, extend_system_to_field, Set.mem_empty_iff_false, ite_false]
  exact aeval_map_algebraMap F _ _

theorem jacobi_criterion_iff_partial_derivatives {F L : Type} [Field F] [Algebra k F] [Field L] [Algebra F L] [Algebra k L]
    [IsScalarTower k F L] (x y : Fin (r + 1) → L) :
    decomposition_data_divisor_weight_renamings.busemann_retraction_structure (fun i => map (algebraMap k F) (ρ i)) x y ↔
      ∀ i, ∑ l, y l * aeval x (pderiv l (ρ i)) = 0 := by
  simp only [decomposition_data_divisor_weight_renamings.busemann_retraction_structure, pderiv_map, aeval_map_algebraMap]

theorem nonvanishing_under_extension (s : auxiliary_polynomial_data_height_bound_growth_functions ρ) {g : MvPolynomial (Fin (r + 1)) k}
    (hs : s.auxiliary_system_proves_collinearity g) {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (hz : z ≠ 0)
    (hρ : ∀ i, aeval z (ρ i) = 0)
    (hg : aeval z g ≠ 0) : (extend_system_to_field s F).auxiliary_polynomial_properties (fun i => map (algebraMap k F) (ρ i)) z := by
  have tan : ∀ y, decomposition_data_divisor_weight_renamings.busemann_retraction_structure (fun i => map (algebraMap k F) (ρ i)) z y →
      effective_nullstellensatz_projective.trivial_square_zero_spec ρ z y :=
    fun y hy => ⟨hz, fun i => ⟨hρ i, (jacobi_criterion_iff_partial_derivatives z y).1 hy i⟩⟩
  refine ⟨fun y hy a b c => ?_, fun y hy a b t => ?_, fun y hy h => ?_⟩
  · rw [extended_eval_equals_aeval s F a, extended_eval_equals_aeval s F a]
    exact s.glue F z y (tan y hy) a b c
  · rw [extended_eval_equals_aeval s F a, extended_eval_equals_aeval s F a]
    exact s.kind_one_indicator F z y (tan y hy) a b t
  · have hz' : algebraMap F (AlgebraicClosure F) ∘ z ≠ 0 := fun h =>
      hz (funext fun i =>
        (algebraMap F (AlgebraicClosure F)).injective (by simpa using congrFun h i))
    refine hs (AlgebraicClosure F) _ y
      ⟨hz', fun i =>
        ⟨by rw [aeval_algebraMap_apply, hρ i, map_zero], (jacobi_criterion_iff_partial_derivatives _ y).1 hy i⟩⟩
      (by rwa [aeval_algebraMap_apply, ne_eq, map_eq_zero]) fun a b => ?_
    rw [← extended_eval_equals_aeval s F]
    exact h a b

theorem extended_system_is_good (s : auxiliary_polynomial_data_height_bound_growth_functions ρ) (F : Type) [Field F] [Algebra k F] :
    height_bound_statements.good_section_condition_height_bound_statements (extend_system_to_field s F) (fun i => map (algebraMap k F) (ρ i)) := by
  intro x y hx _ hρ hy
  have tan : effective_nullstellensatz_projective.trivial_square_zero_spec ρ x y :=
    ⟨hx, fun i => ⟨by simpa [aeval_map_algebraMap] using hρ i, (jacobi_criterion_iff_partial_derivatives x y).1 hy i⟩⟩
  refine ⟨fun a b c => ?_, fun a b t => ?_⟩
  · rw [extended_eval_equals_aeval s F a, extended_eval_equals_aeval s F a]
    exact s.glue _ x y tan a b c
  · rw [extended_eval_equals_aeval s F a, extended_eval_equals_aeval s F a]
    exact s.kind_one_indicator _ x y tan a b t

end bounded_height_framework.height_bound_counting_lift.jacobi_extension_height
