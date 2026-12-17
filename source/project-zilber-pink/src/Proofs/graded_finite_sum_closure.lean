module
public import Proofs.localized_ring_degree_bounds
public import Proofs.residue_integral_transform

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework.ring_localization_derivation

theorem closure_under_algebraic_operations {M : ℕ} {p : localized_ring_gaussian_theta_transformations g → Prop}
    (root : p (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (root_of_unity_exponential M))) (rat : ∀ q : ℚ, p (algebraMap ℚ (localized_ring_gaussian_theta_transformations g) q))
    (theta : ∀ c, p (scaled_matrix_function M c)) (gradient : ∀ E, p (frame_determinant_element M E))
    (add : ∀ F G, F ∈ generated_subalgebra_closure g M → G ∈ generated_subalgebra_closure g M → p F → p G → p (F + G))
    (mul : ∀ F G, F ∈ generated_subalgebra_closure g M → G ∈ generated_subalgebra_closure g M → p F → p G → p (F * G))
    (jacobian : ∀ F, F ∈ generated_subalgebra_closure g M → p F → ∀ (f : Frame g M) (i : extended_domain_as_option g),
      p (residue_integral_transform (Function.update (fun s => scaled_matrix_function M (f s)) i F))) :
    ∀ F ∈ generated_subalgebra_closure g M, p F := by
  let S : Subalgebra ℚ (localized_ring_gaussian_theta_transformations g) :=
    { carrier := {F | F ∈ generated_subalgebra_closure g M ∧ p F}
      mul_mem' := fun {F G} hF hG => ⟨mul_mem hF.1 hG.1, mul F G hF.1 hG.1 hF.2 hG.2⟩
      add_mem' := fun {F G} hF hG => ⟨add_mem hF.1 hG.1, add F G hF.1 hG.1 hF.2 hG.2⟩
      algebraMap_mem' := fun q => ⟨Subalgebra.algebraMap_mem _ q, rat q⟩ }
  have hS : generated_subalgebra_closure g M ≤ S := by
    refine sInf_le ⟨⟨constant_in_lattice M, root⟩, fun c => ⟨eisenstein_series_in_lattice M c, theta c⟩,
      fun E => ⟨multi_eisenstein_in_lattice M E, gradient E⟩, fun F hF f i => ?_⟩
    exact ⟨update_preserves_lattice hF.1 f i, jacobian F hF.1 hF.2 f i⟩
  exact fun F hF => (hS hF).2

private def is_finite_sum_of_graded (g M : ℕ) (F : localized_ring_gaussian_theta_transformations g) : Prop :=
  ∃ (D : ℕ) (G : ℕ → localized_ring_gaussian_theta_transformations g),
    (∀ d, G d ∈ generated_subalgebra_closure g M ∧ is_polynomial_of_degree d (G d)) ∧ F = ∑ d ∈ Finset.range D, G d

private theorem graded_element_is_finite_sum {M k : ℕ} {H : localized_ring_gaussian_theta_transformations g} (hH : H ∈ generated_subalgebra_closure g M)
    (hk : is_polynomial_of_degree k H) : is_finite_sum_of_graded g M H := by
  refine ⟨k + 1, fun j => if j = k then H else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs with hj
    · exact ⟨hH, hj ▸ hk⟩
    · exact ⟨zero_mem _, zero_element_has_degree_zero_in_localized_ring j⟩
  · rw [Finset.sum_ite_eq']
    simp

private theorem zero_is_finite_sum (M : ℕ) : is_finite_sum_of_graded g M 0 :=
  graded_element_is_finite_sum (zero_mem _) (zero_element_has_degree_zero_in_localized_ring 0)

private theorem sum_truncation_identity (D E : ℕ) (G : ℕ → localized_ring_gaussian_theta_transformations g) :
    ∑ d ∈ Finset.range (D + E), (if d < D then G d else 0) = ∑ d ∈ Finset.range D, G d := by
  rw [Finset.sum_range_add]
  have h : ∑ x ∈ Finset.range E, (if D + x < D then G (D + x) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [h, add_zero]
  exact Finset.sum_congr rfl fun d hd => by simp [Finset.mem_range.mp hd]

private theorem conditional_preserves_graded_membership {M D : ℕ} {G : ℕ → localized_ring_gaussian_theta_transformations g}
    (h : ∀ d, G d ∈ generated_subalgebra_closure g M ∧ is_polynomial_of_degree d (G d)) (d : ℕ) :
    (if d < D then G d else 0) ∈ generated_subalgebra_closure g M ∧ is_polynomial_of_degree d (if d < D then G d else 0) := by
  split_ifs
  · exact h d
  · exact ⟨zero_mem _, zero_element_has_degree_zero_in_localized_ring d⟩

private theorem is_finite_sum_of_graded.add {M : ℕ} {F G : localized_ring_gaussian_theta_transformations g} (hF : is_finite_sum_of_graded g M F) (hG : is_finite_sum_of_graded g M G) :
    is_finite_sum_of_graded g M (F + G) := by
  obtain ⟨D, A, hA, rfl⟩ := hF
  obtain ⟨E, B, hB, rfl⟩ := hG
  refine ⟨D + E, fun d => (if d < D then A d else 0) + (if d < E then B d else 0), fun d => ?_, ?_⟩
  · exact ⟨add_mem (conditional_preserves_graded_membership hA d).1 (conditional_preserves_graded_membership hB d).1, (conditional_preserves_graded_membership hA d).2.add (conditional_preserves_graded_membership hB d).2⟩
  · rw [Finset.sum_add_distrib, sum_truncation_identity, add_comm D E, sum_truncation_identity]

private theorem finite_sum_closed_under_finset_sum {M : ℕ} {ι : Type*} (s : Finset ι) (f : ι → localized_ring_gaussian_theta_transformations g)
    (h : ∀ i ∈ s, is_finite_sum_of_graded g M (f i)) : is_finite_sum_of_graded g M (∑ i ∈ s, f i) :=
  Finset.sum_induction f (is_finite_sum_of_graded g M) (fun _ _ => is_finite_sum_of_graded.add) (zero_is_finite_sum M) h

private theorem jacobian_additive_in_update (v : extended_domain_as_option g → localized_ring_gaussian_theta_transformations g) (i : extended_domain_as_option g)
    (F G : localized_ring_gaussian_theta_transformations g) : residue_integral_transform (Function.update v i (F + G)) =
      residue_integral_transform (Function.update v i F) + residue_integral_transform (Function.update v i G) := by
  have key : ∀ H : localized_ring_gaussian_theta_transformations g, smooth_function_subalgebra_ring_localization_derivation.det_ratio_def (Function.update v i H) =
      (Matrix.updateRow (Matrix.of fun s t : extended_domain_as_option g => smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) (v s))
        i (fun t => smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) H)).det := by
    intro H
    unfold smooth_function_subalgebra_ring_localization_derivation.det_ratio_def
    congr 1
    ext s t
    rcases eq_or_ne s i with rfl | hs
    · simp
    · simp [Matrix.updateRow_ne hs, Function.update_of_ne hs]
  have height_bound_bilinear : (fun t => smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) (F + G)) =
      (fun t => smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) F) +
        fun t => smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) G := by
    ext1 t
    simp
  unfold residue_integral_transform
  rw [key, key, key, height_bound_bilinear, Matrix.det_updateRow_add, mul_add, smul_add]

private theorem jacobian_distributes_over_finset_sum (v : extended_domain_as_option g → localized_ring_gaussian_theta_transformations g) (i : extended_domain_as_option g) {ι : Type*}
    (s : Finset ι) (A : ι → localized_ring_gaussian_theta_transformations g) : residue_integral_transform (Function.update v i (∑ d ∈ s, A d)) =
      ∑ d ∈ s, residue_integral_transform (Function.update v i (A d)) :=
  map_sum (AddMonoidHom.mk' (fun F => residue_integral_transform (Function.update v i F))
    (jacobian_additive_in_update v i)) A s

private theorem algebra_map_preserves_degree_bound (q : ℚ) : is_polynomial_of_degree 0 (algebraMap ℚ (localized_ring_gaussian_theta_transformations g) q) := by
  rw [IsScalarTower.algebraMap_apply ℚ ℂ (localized_ring_gaussian_theta_transformations g)]
  exact degree_algebraMap_eq_zero _

theorem existence_of_degree_bound_gaussian_theta_transformations (g M : ℕ) : decomposition_property_gaussian_theta_transformations_3 g M := by
  intro F hF
  refine closure_under_algebraic_operations (p := is_finite_sum_of_graded g M)
    (graded_element_is_finite_sum (constant_in_lattice M) (degree_algebraMap_eq_zero _))
    (fun q => graded_element_is_finite_sum (Subalgebra.algebraMap_mem _ q) (algebra_map_preserves_degree_bound q))
    (fun c => graded_element_is_finite_sum (eisenstein_series_in_lattice M c) (degree_of_generator M c))
    (fun E => graded_element_is_finite_sum (multi_eisenstein_in_lattice M E) (degree_of_relation_element M E))
    (fun _ _ _ _ hF hG => hF.add hG) ?_ ?_ F hF
  · rintro _ _ _ _ ⟨D, A, hA, rfl⟩ ⟨E, B, hB, rfl⟩
    rw [Finset.sum_mul_sum]
    exact finite_sum_closed_under_finset_sum _ _ fun d _ => finite_sum_closed_under_finset_sum _ _ fun e _ =>
      graded_element_is_finite_sum (mul_mem (hA d).1 (hB e).1) ((hA d).2.mul (hB e).2)
  · rintro _ _ ⟨D, A, hA, rfl⟩ f i
    rw [jacobian_distributes_over_finset_sum]
    refine finite_sum_closed_under_finset_sum _ _ fun d _ => graded_element_is_finite_sum (update_preserves_lattice (hA d).1 f i)
      (composite_homogeneity_degree_bound (d := Function.update (fun _ => 1) i d) fun s => ?_)
    rcases eq_or_ne s i with rfl | hs
    · simpa using (hA d).2
    · simpa [Function.update_of_ne hs] using degree_of_generator M (f s)

def span_of_bounded_degree_elements (g M d : ℕ) : Submodule ℂ (localized_ring_gaussian_theta_transformations g) :=
  Submodule.span ℂ {F | F ∈ generated_subalgebra_closure g M ∧ is_polynomial_of_degree d F}

end bounded_height_framework.gaussian_theta_transformations
