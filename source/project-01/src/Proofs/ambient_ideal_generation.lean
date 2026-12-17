import Proofs.good_valuation_transfer
import Proofs.valuation_subring_hom
import Proofs.bounded_integral_element
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module derivation_frame_existence ideal_saturation_main_theorems.E.bounded_degree_and_evaluation_matrix
namespace ideal_saturation_main_theorems.B
open matrix_product_vector in
theorem ambient_hypotheses_imply_ideal_generation_bound : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → ideal_generation_bound := by
  refine fun _ N d r => ⟨Fintype.card (monomial_map_structure N d) * r + 1, fun K _ _ hr I => ?_⟩
  obtain ⟨m, l, b, box_power, box_scalar_multiple⟩ := coeff_invert_map (I.toAddSubgroup.comap (prime_subgroup (Subtype.val : monomial_map_structure N d → _) (algebraMap (𝓞 K) K)))
  obtain ⟨y, parameter_y_at_least_one, y2⟩ := finite_set_enumerable (c := Fintype.card (monomial_map_structure N d) * r + 1) b (by rw [Fintype.card_fin, ← hr]; exact l.trans le_self_add)
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  refine ⟨1, fun i => prime_subgroup Subtype.val (algebraMap (𝓞 K) K) (y i), one_pos, (Nat.cast_le.2 le_add_self).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ D1)),
    fun O _ => ?_⟩
  obtain ⟨ψ, h, k⟩ := implies_loc O
  have e : ∀ v : monomial_map_structure N d → 𝓞 K, map O.subtype (prime_subgroup Subtype.val ψ v) = prime_subgroup Subtype.val (algebraMap (𝓞 K) K) v := fun v =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun β _ => (map_monomial _ _ _).trans (congrArg _ (h _)))
  refine ⟨fun i => prime_subgroup Subtype.val ψ (y i), funext fun i => e _, fun f => ⟨fun q => ?_, fun q => ?_⟩⟩
  · induction q using Submodule.span_induction with
    | mem f q =>
      obtain ⟨i, rfl⟩ := q
      refine ⟨?_, quadratic_limit_function fun β => ψ (y i β)⟩
      rw [e]
      obtain z | ⟨j, z⟩ := y2 i
      · rw [z, map_zero]
        exact I.zero_mem
      · exact z ▸ box_power j
    | zero => exact ⟨map_zero (map O.subtype : exponential_map_posdef N O →+* _) ▸ I.zero_mem, isHomogeneous_zero _ _ _⟩
    | add f g _ _ p q => exact ⟨map_add (map O.subtype) f g ▸ I.add_mem p.1 q.1, p.2.add q.2⟩
    | smul a f _ p =>
      rw [smul_eq_C_mul, map_mul]
      exact ⟨I.mul_mem_left _ p.1, p.2.C_mul a⟩
  choose s x u p using fun β : monomial_map_structure N d => k (f.coeff β.1)
  choose t ht using fun β : monomial_map_structure N d => Finset.dvd_prod_of_mem s (Finset.mem_univ β)
  have g : ψ (∏ β, s β) • f = prime_subgroup Subtype.val ψ fun β => t β * x β := by
    rw [height_finite_sum_bound q.2, Finset.smul_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [smul_monomial, ht β, map_mul, map_mul, ← p, smul_eq_mul, mul_comm (ψ (s β)), mul_assoc]
  obtain ⟨a, ha⟩ := box_scalar_multiple (fun β => t β * x β) (by
    rw [AddSubgroup.mem_comap, ← e, ← g, smul_eq_C_mul, map_mul]
    exact I.mul_mem_left _ q.1)
  refine (Submodule.smul_mem_iff_of_isUnit _ (r := ψ (∏ β, s β)) (by rw [map_prod]; exact IsUnit.prod_univ_iff.2 u)).1 ?_
  rw [g, ha, map_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨j, z⟩ := parameter_y_at_least_one i
  rw [map_zsmul, ← z]
  exact zsmul_mem (Submodule.subset_span (Set.mem_range_self j)) _
end ideal_saturation_main_theorems.B
