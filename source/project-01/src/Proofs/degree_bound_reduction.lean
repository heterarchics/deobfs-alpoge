module
public import Proofs.cone_approximation_bounds
public import Proofs.cone_extension_construction
public import Proofs.bounded_twist_complex
public import Proofs.cone_witt_vector_condition
public import Proofs.cone_proliferation
public import Proofs.nonvanishing_linear_combination
public import Proofs.weighted_homogeneous_reduction
public import Proofs.weighted_homog_component
public import Proofs.weighted_substitution_vanishing
public import Proofs.cone_weight_factorization
public import Proofs.weight_positive_vanishing
public import Proofs.linear_poly_weighted_homogeneous
public import Proofs.witt_vector_aeval

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure

open MvPolynomial descent_data_frobenius_lifting

def constant_auxiliary_function (s p₁ b : ℕ) : ℕ → ℕ := fun _ => max_p1_b_plus_s_squared p₁ b s

theorem constant_aux_primrec :
    Primrec fun x : ℕ × ℕ × ℕ × ℕ => constant_auxiliary_function x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  triple_fn_b_is_primitive_recursive.comp ((Primrec.fst.comp Primrec.snd).pair
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair Primrec.fst))

theorem constant_aux_computable :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => constant_auxiliary_function x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  constant_aux_primrec.to_comp

theorem cone_monopoly_property {𝒞 : Cone} {s : ℕ} (hη : Fintype.card 𝒞.η ≤ s)
    (hq : ∀ y, ∃ q : Polynomial (MvPolynomial 𝒞.θ ℤ), q.Monic ∧ q.natDegree ≤ s ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I) : 𝒞.cone_bounded_degree_monic_family (s * s) := by
  choose q hq using hq
  refine ⟨q, fun y _ => ⟨(hq y).1, (hq y).2.2⟩, ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ s fun y _ => (hq y).2.1).trans ?_
  exact Nat.mul_le_mul_right s ((Finset.card_le_univ _).trans hη)

theorem degree_bound_reduction_proof : degree_bound_reduction :=
  up_embedding_equals_lift_of_equiv weighted_homogeneous_reduction_holds constant_coefficient_vanishing_graded_kernel_cone_2

theorem weighted_homogeneous_nonvanishing_proof : weighted_homogeneous_nonvanishing_graded_kernel_cone := weight_positive_vanishing_implies_nonvanishing weight_positive_vanishing_main

theorem degree_increment_proof : degree_increment := nonvanishing_implies_degree_increment nonvanishing_linear_combination_exists_descent_data_frobenius_lifting

theorem bound_prop_with_constant_c_relation : bound_prop_with_constant_c max_p1_b_plus_c :=
  opaque_fn_a_satisfies_opaque_property_under_hypotheses cone_proliferation_infinite_field_proof dual_separable_root_solution_result degree_bound_reduction_proof weighted_homogeneous_nonvanishing_proof
    degree_increment_proof

theorem bound_prop_with_parameter_s_relation : bound_prop_with_parameter_s max_p1_b_plus_s_squared :=
  opaque_fn_b_satisfies_opaque_property2_from_opaque_property bound_prop_with_constant_c_relation

theorem bound_prop_composition_relation : bound_prop_composition max_p1_b_plus_c :=
  opaque_fn_a_satisfies_opaque_property2_under_hypotheses degree_bound_reduction_proof weighted_homogeneous_nonvanishing_proof degree_increment_proof

theorem cone_property_transfer_graded_kernel_cone (𝒞 : Cone) (g e b p₁ s : ℕ) (hg : 0 < g)
    (hη : Fintype.card 𝒞.η ≤ s)
    (hq : ∀ y, ∃ q : Polynomial (MvPolynomial 𝒞.θ ℤ), q.Monic ∧ q.natDegree ≤ s ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I)
    (hA : 𝒞.cone_weighted_homogeneous_root_separable g e b p₁) : 𝒞.cone_witt_vector_condition g e b (constant_auxiliary_function s p₁ b) :=
  bound_prop_with_constant_c_relation 𝒞 g e b b p₁ (s * s) hg hA
    (cone_monopoly_property hη hq) le_rfl (.inl rfl)

theorem cone_property_monotone_graded_kernel_cone {𝒞 : Cone} {g b b' p₁ c : ℕ} (hg : 0 < g)
    (hA : 𝒞.cone_weighted_homogeneous_root_separable g (g * dimension_formula_g g - 2) b p₁) (hc : 𝒞.cone_bounded_degree_monic_family c)
    (hb : b ≤ b') : 𝒞.cone_witt_vector_condition g (g * dimension_formula_g g - 2) b' fun _ => max_p1_b_plus_c p₁ b' c :=
  bound_prop_with_constant_c_relation 𝒞 g _ b b' p₁ c hg hA hc hb
    (.inr (.inr (g_strictly_less_than_g_times_f_minus_two hg)))

theorem cone_membership_bound {𝒞 : Cone} (E : 𝒞.cone_extension_data)
    {g b b' p₁ s N : ℕ} (hg : 0 < g) (hN : 0 < N)
    (h_t_mem_invariant : ∀ G ∈ E.I, ∃ n : ℕ, (N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) ^ n * G ∈ 𝒞.I)
    (hΔ : ∀ α, ∃ n : ℕ, E.Δ α ∣ ((N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) * 𝒞.Δ α) ^ n)
    (hA : E.span_set.cone_weighted_homogeneous_root_separable g (g * dimension_formula_g g - 2) b p₁) (hs : 𝒞.bounded_size_condition s)
    (hb : b ≤ b') :
    𝒞.cone_witt_vector_condition g (g * dimension_formula_g g - 2) b' fun _ => max_p1_b_plus_s_squared (max p₁ N) b' s := by
  refine cone_approx_seq_monotone (fun _ => ?_) (cone_subcone_bound_upgrade E hN h_t_mem_invariant hΔ
    (cone_property_monotone_graded_kernel_cone hg hA
      (cone_subcone_inherits_property E (cone_property_from_square hs)) hb))
  unfold max_p1_b_plus_s_squared max_p1_b_plus_c
  omega

end bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure
