import Proofs.height_proportionality_relation
import Proofs.character_torsion_finiteness
import Proofs.exponential_map_surjectivity
import Proofs.local_to_global_loc

namespace matrix_quadratic_forms_2.height_approximation_main.hermitian_kernel_lattice_decomposition

open ring_automorphism_lifting.K galois_stabilizer_spec Matrix CategoryTheory AlgebraicGeometry
open scoped ComplexOrder

variable {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {σ : K →+* ℂ} {m g : ℕ} {U : A.X.left.Opens}

theorem kernel_is_lattice {t : Fin (dim A) → Γ(A.X.left, U)} {u : (Fin (dim A) → ℂ) →+ valuation_ring_structure A σ} (hu : schematization_data t u) :
    group_action_lifting.T.lattice_relation_data u.ker :=
  axiom_bundle.tangent_space_surjectivity_main_result K (lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) U t σ u ⟨hu.1, hu.2, hu.3, hu.4⟩

theorem nonvanishing_auxiliary_polynomial {t : Fin g → Γ(A.X.left, U)} {u : (Fin g → ℂ) →+ valuation_ring_structure A σ} (c : affine_cover_data_matrix_quadratic_forms A.X (Fin m))
    (hu : schematization_data t u) (hΛ : group_action_lifting.T.lattice_relation_data u.ker) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (ϑ : (Fin g → ℂ) → Fin m → ℂ), group_action_lifting.T.theta_function_transformation_theta_function_analytic_lattice u.ker H ϑ ∧
      ∀ z, c.lifts_to (u z).additive_spec_hom_left_component (ϑ z) := by
  classical
  have ev_preserves_one : ∀ z j, ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ c.domain j → ev (u z).additive_spec_hom_left_component (c.domain j) (c.ratio j j) = 1 := by
    intro z j h
    rw [c.chosen_section_at_j_is_one j]
    simp [ev, h]
  let R : Set (Fin g → ℂ) → ((Fin g → ℂ) → Fin m → ℂ) → Prop := fun W q => ∃ j,
    W = {z | ⊤ ≤ (u z).additive_spec_hom_left_component ⁻¹ᵁ c.domain j} ∧ q = fun z i => ev (u z).additive_spec_hom_left_component (c.domain j) (c.ratio j i)
  let co : vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  have h_top_le_preimage : ∀ x, ∃ j, ⊤ ≤ (u x).additive_spec_hom_left_component ⁻¹ᵁ c.domain j := fun x => by
    obtain ⟨y, j, hj, -⟩ := co.local_ring_point_factorization_exists (u x).additive_spec_hom_left_component
    exact ⟨j, hj⟩
  have bound_card_product_function_space : group_action_lifting.T.theta_character_structure u.ker R := by
    refine ⟨fun x => ?_, fun W q k => ?_, fun W q W' q' k k' => ?_, fun l hl W q k => ?_⟩
    · obtain ⟨j, hj⟩ := h_top_le_preimage x
      exact ⟨_, _, hj, j, rfl, rfl⟩
    · obtain ⟨j, rfl, rfl⟩ := k
      refine ⟨(hu.c_prime_is_valid _ (c.ratio j j)).1, differentiableOn_pi.2 fun i => (hu.c_prime_is_valid _ (c.ratio j i)).2,
        fun z hz => Filter.Eventually.frequently ?_⟩
      filter_upwards [(hu.c_prime_is_valid _ (c.ratio j j)).1.mem_nhds hz] with y hy e
      have := congrFun e j
      rw [ev_preserves_one y j hy] at this
      exact one_ne_zero this
    · obtain ⟨j, rfl, rfl⟩ := k
      obtain ⟨j', rfl, rfl⟩ := k'
      refine ⟨fun z => ev (u z).additive_spec_hom_left_component (c.domain j') (c.ratio j' j),
        (hu.c_prime_is_valid _ (c.ratio j' j)).2.mono Set.inter_subset_right, fun z hz => funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul]
      exact c.ratio_mul ℂ (u z).additive_spec_hom_left_component j j' i hz.1 hz.2
    · obtain ⟨j, rfl, rfl⟩ := k
      have e : ∀ z, u (z + l) = u z := fun z => by
        rw [map_add, (AddMonoidHom.mem_ker).1 hl, add_zero]
      exact ⟨j, by ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, e], by funext z; simp only [e]⟩
  obtain ⟨H, ϑ, fin_measurable, h_threshold_pos⟩ := bound_card_product_function_space.root_element hΛ
  refine ⟨H, ϑ, fin_measurable, fun z => ?_⟩
  obtain ⟨j, hj⟩ := h_top_le_preimage z
  obtain ⟨d, d0, hd⟩ := h_threshold_pos _ _ ⟨j, rfl, rfl⟩ z hj
  have e : ϑ z j = d := by
    rw [hd, Pi.smul_apply, smul_eq_mul, ev_preserves_one z j hj, mul_one]
  refine ⟨j, hj, e ▸ d0.isUnit, fun i => ?_⟩
  rw [e, hd, Pi.smul_apply, smul_eq_mul]

end matrix_quadratic_forms_2.height_approximation_main.hermitian_kernel_lattice_decomposition
