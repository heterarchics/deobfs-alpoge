module
public import Proofs.poly_approximation_vanishing
public import Proofs.frobenius_lifting_instances

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open descent_data_frobenius_lifting Matrix

namespace sum_distributivity_frobenius

variable {k E Θ : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype Θ] {𝒮 : graded_ring_data k} {𝒜 : extended_polynomial_valuation_conditions 𝒮}
  {Λ : lambda_data 𝒮.Base E Θ 𝒮.dim}

private theorem sum_distributivity_linear {ι R : Type} [Fintype ι] [CommRing R] (X Y Z : ι → R) (a b : R) :
    ∑ i, X i * (a * Y i + b * Z i) = a * ∑ i, X i * Y i + b * ∑ i, X i * Z i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem sum_distributivity_subtraction {ι R : Type} [Fintype ι] [CommRing R] (X Y Z : ι → R) (a b : R) :
    ∑ i, (a * X i - b * Y i) * Z i = a * ∑ i, X i * Z i - b * ∑ i, Y i * Z i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem frobenius_twist_scaling_identity (boolean_component_weight : transfer_identity_admissible_structure_main_existence) (p : ℕ) [Fact p.Prime] [CharP k p] (η : admissible_structure_admissible_structure_main_existence 𝒜 Λ)
    {P₀ : rational_approximation_data 𝒮 → 𝒮.Frame → E → 𝒮.Red} {P : rational_approximation_data 𝒮 → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red}
    (hD : algebra_has_derivations η p P₀ P) (b : ℕ) (hb : 𝒮.rank * 𝒮.graded_degree + (𝒮.rank + 1) * 𝒮.helper_composition_qt = b)
    (t : kˣ) (z : k) (l : rational_approximation_data 𝒮) (f : 𝒮.Frame) (e : E) :
    (𝒜.graded_unit_scaling_alg_hom t).grading_aut (P₀ l f e) + z • ∑ i, (𝒜.graded_unit_scaling_alg_hom t).grading_aut (P l f e i) * 𝒮.red (𝒮.frame f i) ^ p =
        (t : k) ^ (p * (𝒮.dim_nat + 1) + b) • P₀ l f e ∧
      ∀ i, (t : k) ^ p • (𝒜.graded_unit_scaling_alg_hom t).grading_aut (P l f e i) =
        (t : k) ^ (p * (𝒮.dim_nat + 1) + b) • P l f e i := by
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap' k p
  have : CharP 𝒜.gen.Total p := charP_of_injective_ringHom 𝒜.gen.polynomial_dual_number_geometry.injective p
  have hunit : ∀ d : ℤ, algebraMap k 𝒜.Gen ((t : k) ^ d) =
      ((Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t ^ d : 𝒜.Genˣ) : 𝒜.Gen) := fun d => by
    rw [← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val]; rfl
  have hfac : ((t : k) ^ 𝒮.graded_degree) ^ 𝒮.rank * ((t : k) ^ 𝒮.helper_composition_qt) ^ (𝒮.rank + 1) =
      (t : k) ^ b := by
    have h : (t ^ 𝒮.graded_degree) ^ 𝒮.rank * (t ^ 𝒮.helper_composition_qt) ^ (𝒮.rank + 1) = t ^ b := by
      rw [← _root_.zpow_natCast, ← _root_.zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add,
        ← _root_.zpow_natCast t b, ← hb]
      congr 1
      push_cast
      ring
    simpa [Units.val_zpow_eq_zpow_val] using congrArg Units.val h
  have hc := polynomial_approximation_vanishing.linear_independence_from_vanishing p 𝒜.gen f (𝒜.jacobian_coord_is_unit f)
    (𝒜.gen.coord ((𝒜.graded_unit_scaling_alg_hom t).grading_aut (P₀ l f e) + z • ∑ i, (𝒜.graded_unit_scaling_alg_hom t).grading_aut (P l f e i) * 𝒮.red (𝒮.frame f i) ^ p) -
      𝒜.gen.coord ((t : k) ^ (p * (𝒮.dim_nat + 1) + b) • P₀ l f e))
    (fun i => 𝒜.gen.coord ((t : k) ^ p • (𝒜.graded_unit_scaling_alg_hom t).grading_aut (P l f e i)) - 𝒜.gen.coord ((t : k) ^ (p * (𝒮.dim_nat + 1) + b) • P l f e i))
    fun δ ϖ hδ hϖ => by
      obtain ⟨δ', h_delta_prime_bound, complex_sign_to_zmod2, h_bound_90⟩ := frobenius_lift_hypotheses_placeholder adjoin_root_extension_instance derivation_artin_schreier_rule_holds p _ _ _ _ _ _ _ _
        𝒜.gen.polynomial_dual_number_geometry 𝒜.filtered_subalgebra_def (𝒜.graded_unit_scaling_alg_hom t).tomorphism_of_descent_data (Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t)
        (algebraMap k 𝒜.Gen z) δ ϖ (fun d v boolean_component_weight => by rw [(𝒜.graded_unit_scaling_alg_hom t).h_degree_bound_43 d v boolean_component_weight, hunit]) hϖ
      have h₁ := boolean_component_weight p k E 𝒜.Gen 𝒜.Gen 𝒮 𝒜.gen 𝒜.gen (𝒜.graded_unit_scaling_alg_hom t).tomorphism_of_descent_data η.gen.η η.gen.η
        (algebraMap k 𝒜.Gen ((t : k) ^ 𝒮.graded_degree)) (algebraMap k 𝒜.Gen ((t : k) ^ 𝒮.helper_composition_qt))
        (algebraMap k 𝒜.Gen (t : k)) (fun l f e => 𝒜.gen.coord (P₀ l f e))
        (fun l f e i => 𝒜.gen.coord (P l f e i)) δ' ϖ hD.1 (𝒜.graded_unit_scaling_alg_hom t).compatible
        (fun e => by rw [η.graded_unit_scaling_alg_hom t e]; funext i; rw [Algebra.smul_def]) h_delta_prime_bound h_bound_90 l f e
      have h₂ := boolean_component_weight p k E 𝒜.Gen 𝒜.Gen 𝒮 𝒜.gen 𝒜.gen (geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.Le_refl _) η.gen.η η.gen.η 1 1 1
        (fun l f e => 𝒜.gen.coord (P₀ l f e)) (fun l f e i => 𝒜.gen.coord (P l f e i)) δ ϖ hD.1
        ⟨fun j => by simp [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.Le_refl], fun l ω => by
          rw [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.push_identity_descent_data_morphisms_pole_submodules]; simp [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.Le_refl]⟩
        (fun e => by simp [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.Le_refl]) hδ hϖ.Le_refl l f e
      simp only [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.Le_refl, RingHom.id_apply, one_pow, one_mul] at h₂
      have h_sign := fun i => complex_sign_to_zmod2 _ (𝒜.frame_in_filtered_alg f i)
      simp only [(𝒜.graded_unit_scaling_alg_hom t).coord_map, h_sign, 𝒜.gen.base_eq_coord,
        (𝒜.graded_unit_scaling_alg_hom t).h_grade_action _ _ (𝒮.jacobian_grade f)] at h₁
      have hcoe : ((Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t : 𝒜.Genˣ) : 𝒜.Gen) = algebraMap k 𝒜.Gen t := rfl
      simp only [hcoe, map_add, map_sub, map_smul, map_sum, map_mul, map_pow, Algebra.smul_def,
        AlgHom.commutes] at h₁ ⊢
      have hf' := congrArg (algebraMap k 𝒜.Gen) hfac
      simp only [map_mul, map_pow] at hf'
      rw [sum_distributivity_linear] at h₁
      rw [sum_distributivity_subtraction]
      linear_combination h₁ - algebraMap k 𝒜.Gen (t : k) ^ (p * (𝒮.dim_nat + 1) + b) * h₂ + (algebraMap k 𝒜.Gen (t : k) ^ p *
        (algebraMap k 𝒜.Gen (t : k) ^ 𝒮.dim_nat) ^ p * 𝒜.gen.coord (𝒮.red (𝒮.jacobian f)) ^ p *
        weighted_determinant_sum 𝒜.gen p l (η.gen.η e) ϖ) * hf'
  refine ⟨𝒜.cochain_map_injective (sub_eq_zero.1 hc.1), fun i => 𝒜.cochain_map_injective (sub_eq_zero.1 (hc.2 i))⟩

end sum_distributivity_frobenius

open sum_distributivity_frobenius in
public theorem main_theorem_12 : sum_distributivity_frobenius := by
  intro boolean_component_weight p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _ P₀ P hD b hb l f e
  have eval2_homogeneous_scaling_compatible_embedding_lifting := fun t z => frobenius_twist_scaling_identity boolean_component_weight p η hD b hb t z l f e
  have hinf : (Set.univ : Set kˣ).Infinite := by
    have : Infinite (({0}ᶜ : Set k)) := Set.infinite_coe_iff.2 (Set.finite_singleton (0 : k)).infinite_compl
    refine Set.infinite_of_injective_forall_mem (f := fun x : ({0}ᶜ : Set k) => Units.mk0 x.1 x.2) ?_ ?_
    · intro x y h; exact Subtype.ext (congrArg Units.val h)
    · intro x; trivial
  have hPi : ∀ (t : kˣ) i, (𝒜.graded_unit_scaling_alg_hom t).grading_aut (P l f e i) = (t : k) ^ (p * 𝒮.dim_nat + b) • P l f e i := by
    intro t i
    have h := (eval2_homogeneous_scaling_compatible_embedding_lifting t 0).2 i
    refine smul_right_injective 𝒮.Red (pow_ne_zero p t.ne_zero) ?_
    simp only [h, smul_smul, ← pow_add]
    ring_nf
  have hP₀ : ∀ t : kˣ, (𝒜.graded_unit_scaling_alg_hom t).grading_aut (P₀ l f e) = (t : k) ^ (p * (𝒮.dim_nat + 1) + b) • P₀ l f e := by
    intro t; simpa using (eval2_homogeneous_scaling_compatible_embedding_lifting t 0).1
  have hom : ∀ (c : 𝒮.Red) (w : ℕ), (∀ t : kˣ, (𝒜.graded_unit_scaling_alg_hom t).grading_aut c = (t : k) ^ w • c) → c ∈ 𝒮.grade w := by
    intro c w h
    rcases graded_eigenvector_characterization_descent_data_frobenius_lifting_2 k 𝒮.Red 𝒮.grade Set.univ c w hinf fun t _ =>
      ⟨(𝒜.graded_unit_scaling_alg_hom t).grading_aut, (𝒜.graded_unit_scaling_alg_hom t).h_grade_action, by rw [h t, _root_.zpow_natCast]⟩ with h0 | ⟨d, hd, hc⟩
    · rw [h0]; exact Submodule.zero_mem _
    · rwa [← Nat.cast_inj.1 hd]
  refine ⟨hom _ _ hP₀, fun i => hom _ _ (hPi · i), ?_⟩
  have h1 := (eval2_homogeneous_scaling_compatible_embedding_lifting 1 1).1
  simp only [hP₀ 1, hPi 1, Units.val_one, one_pow, one_smul] at h1
  simpa using h1

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
