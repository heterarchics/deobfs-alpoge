import Proofs.quotient_orbit_existence
import Proofs.algebraic_closure_countability

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure.automorphic_torus_weight
open Set matrix_quadratic_form_bounds.F automorphic_forms.complex_factorization matrix_quadratic_form_bounds.algebraic_closure_countability
open MvPolynomial (C eval isHomogeneous_X isHomogeneous_C_mul_X)

variable {A κ B : Type} {Y V : Set A} {θ : A → κ → ℂ} {c δ w : ℕ}
theorem few_optimal_unfold (h : bounded_separated_set_def θ c V) (f : A → B) (k : ∀ p ∈ V, ∀ q ∈ V, matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (θ p) (θ q) → f p = f q) : (f '' V).encard ≤ c := by
  obtain ⟨s, l, b⟩ := exists_subset_bijOn V f
  rw [← b.image_eq, b.injOn.encard_image]
  by_contra n
  obtain ⟨t, u, e⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.1 n))
  lift t to Finset A using finite_of_encard_eq_coe (k := c + 1) e
  have := h t (u.trans l) fun p a q d r => b.injOn (u a) (u d) (k p (l (u a)) q (l (u d)) r)
  rw [encard_coe_eq_coe_finsetCard] at e
  norm_cast at e; omega
theorem box_sum_over_finite_set (ne : ∀ x ∈ Y, θ x ≠ 0) (h : involutive_structure Y θ δ V) (c₀ : κ) (j : Fin w → κ) (t : Fin w → ℂ) :
    involutive_structure Y θ (δ + 1) {x ∈ V | ∀ i, θ x (j i) = t i * θ x c₀} := by
  obtain ⟨T, h, rfl⟩ := h
  refine ⟨{Q | ∃ o, (∃ P ∈ T, Q = P * .X o) ∨ ∃ i, Q = .X o ^ δ * (.X (j i) - C (t i) * .X c₀)}, ?_, Subset.antisymm ?_ fun x ⟨m, u⟩ => ?_⟩
  · rintro _ ⟨o, ⟨P, m, rfl⟩ | ⟨i, rfl⟩⟩
    exacts [(h P m).mul (isHomogeneous_X ℂ o), (MvPolynomial.isHomogeneous_X_pow o δ).mul ((isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _))]
  · rintro x ⟨⟨m, u⟩, v⟩
    refine ⟨m, ?_⟩
    rintro _ ⟨o, ⟨P, m, rfl⟩ | ⟨i, rfl⟩⟩
    exacts [by simp [u P m], by simp [v i]]
  obtain ⟨o, (z : θ x o ≠ 0)⟩ := Function.ne_iff.1 (ne x m)
  exact ⟨⟨m, fun P k => by simpa [z] using u _ ⟨o, .inl ⟨P, k, rfl⟩⟩⟩, fun i => by simpa [z, sub_eq_zero] using u _ ⟨o, .inr ⟨i, rfl⟩⟩⟩

theorem rescaled_function : finite_components_implication := fun aut one_plus_ad_L_real n1 proj_second_component unit_shift_lemma p2 two_pow_le_ack_three hecke_Hv_satisfies_condition A κ _ X θ 𝒯 is_toric_image_set sp bound_predicate ζ M S h δ => by
  classical
  obtain ⟨c, h⟩ := h (δ + 1)
  refine ⟨Fintype.card (Σ w : Fin (matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) X + 1), κ × (Fin w → κ)) * c, fun V v => ?_⟩
  obtain ⟨-, -, -, monomial_to_poly, N⟩ := n1 A X (theta_specialization θ) (proj_second_component A κ X θ 𝒯 M).1
  have matrix_map_subtype : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X (theta_specialization θ) V := let ⟨T, a, e⟩ := v; ⟨(fun P x => eval (θ x) P) '' T, by
    rintro _ ⟨P, m, rfl⟩; exact ⟨δ, P, a P m, fun _ => trivial, rfl⟩, by simp only [e, forall_mem_image]⟩
  obtain ⟨s, T, hT, e⟩ := ((unit_shift_lemma A κ X θ).1 V matrix_map_subtype).1
  obtain ⟨K, derivation_vanishes_on_k0, preserves_mem, alg_closed_subfield, global_lift_condition⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ ζ ∈ K ∧ Subfield.closure (s : Set ℂ) ≤ K := by
    have := subfield_closure_countable_algebraic_closure_countability_3 (insert ζ s)
    have l : ∀ x ∈ insert ζ s, x ∈ (algebraicClosure (Subfield.closure ((insert ζ s : Finset ℂ) : Set ℂ)) ℂ).toSubfield := fun x u =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, Subfield.subset_closure u⟩ : Subfield.closure _))
    exact ⟨_, algebraic_closure_countable_algebraic_closure_countability_3 _, algebraic_closure_is_alg_closed_algebraic_closure_countability_3 _, l ζ (Finset.mem_insert_self _ _),
      Subfield.closure_le.2 fun x u => l x (Finset.mem_insert_of_mem u)⟩
  replace hT : T ⊆ homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K := fun f u => let ⟨k, P, a, b, d⟩ := hT u; ⟨k, P, a, fun m => global_lift_condition (b m), d⟩
  obtain ⟨-, a3, card_le_two_pow_T⟩ := two_pow_le_ack_three A κ X θ 𝒯 is_toric_image_set sp bound_predicate ζ M S
  have k_leq_R_bound := (p2 A κ X θ 𝒯 M).2 (S.sub X S.top).2 K preserves_mem
  have weight_div_mul_left : ∀ p ∈ X, p ∈ matrix_quadratic_form_bounds.F.unit_avoidance_subset X θ K p := fun p u => ⟨u, fun _ _ h => h⟩
  choose t ht using (aut K derivation_vanishes_on_k0).2
  refine finsupp_of_tuple (S := fun i => matrix_quadratic_form_bounds.F.unit_avoidance_subset X θ K '' {p ∈ {x ∈ V | ∀ l, θ x (i.2.2 l) = t i.1 l * θ x i.2.1} |
    ¬ matrix_quadratic_form_bounds.F.level_relation X θ sp {x ∈ V | ∀ l, θ x (i.2.2 l) = t i.1 l * θ x i.2.1} p}) (fun i => few_optimal_unfold (h _ (box_sum_over_finite_set M.ne v _ _ _)) _ fun p a q b r =>
      (((card_le_two_pow_T (.refl ℂ) rfl).2 p q ⟨filter_set_subset_of_base matrix_map_subtype a.1.1, filter_set_subset_of_base matrix_map_subtype b.1.1, r⟩).2 K fun _ _ => rfl).1.symm) fun W w => ?_
  obtain ⟨p, m, l⟩ := (p2 A κ X θ 𝒯 M).1 W K w.1 (countable_coe_iff.1 derivation_vanishes_on_k0)
  have one_point_to_k := filter_set_subset_of_base w.1.1 m
  have lw : matrix_quadratic_form_bounds.F.unit_avoidance_subset X θ K p = W := by_contra fun n => by
    have lt : W ⊂ matrix_quadratic_form_bounds.F.unit_avoidance_subset X θ K p := lt_of_le_of_ne l (Ne.symm n)
    have h1 := w.2.2 _ (k_leq_R_bound p one_point_to_k).1 lt fun x u => e.superset ⟨u.1, fun f k => u.2 f (hT k) ((e.subset (w.2.1 m)).2 f k)⟩
    have h4 := (N W w.1).2 _ (k_leq_R_bound p one_point_to_k).1 lt
    rw [(a3 K preserves_mem p one_point_to_k).2 W m l, (a3 K preserves_mem p one_point_to_k).2 _ (weight_div_mul_left p one_point_to_k) subset_rfl] at h1
    omega
  obtain ⟨c₀, (c0 : θ p c₀ ≠ 0)⟩ := Function.ne_iff.1 (M.ne p one_point_to_k)
  obtain ⟨j, hj⟩ := (((k_leq_R_bound p one_point_to_k).2 c₀ c0).2 (matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) W)).1 (by rw [lw])
  obtain ⟨σ, alg_closure_automorphism, h_sigma_property_3⟩ := (one_plus_ad_L_real K derivation_vanishes_on_k0).1 _ _ _ hj (ht _)
  obtain ⟨q, matrix_conjugate, -⟩ := S.p_adic_main_theorem σ (alg_closure_automorphism ζ alg_closed_subfield) p one_point_to_k
  obtain ⟨a, a0, pr⟩ := matrix_conjugate.2.2
  have hθ : ∀ c, θ q c = a * σ (θ p c) := fun c => by simpa using congrFun pr c
  have c1 : θ q c₀ ≠ 0 := by rw [hθ]; exact mul_ne_zero a0 ((map_ne_zero σ).2 c0)
  have sc_inv_lam_pow_c : ∀ i, matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ q (j i) = t _ i := fun i => Eq.trans (by
    simp only [Function.comp, matrix_quadratic_form_bounds.F.proportional_entries_from, hθ, map_div₀]; exact mul_div_mul_left _ _ a0) (h_sigma_property_3 i)
  obtain rfl : matrix_quadratic_form_bounds.F.unit_avoidance_subset X θ K q = W := (((card_le_two_pow_T σ (alg_closure_automorphism ζ alg_closed_subfield)).2 p q matrix_conjugate).2 K alg_closure_automorphism).1.trans lw
  have excluded_index := hecke_Hv_satisfies_condition A κ X θ 𝒯 is_toric_image_set sp bound_predicate ζ M S K derivation_vanishes_on_k0 preserves_mem V ⟨T, hT, e⟩ q matrix_conjugate.2.1 w c₀ j c1 ((funext sc_inv_lam_pow_c : matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ q ∘ j = _) ▸ ht _)
  simp only [sc_inv_lam_pow_c] at excluded_index
  exact ⟨⟨⟨_, Nat.lt_succ_of_le (monomial_to_poly _ X (filter_set_subset_of_base w.1.1))⟩, c₀, j⟩, q, ⟨⟨w.2.1 (weight_div_mul_left q matrix_conjugate.2.1), fun i =>
    sc_inv_lam_pow_c i ▸ (div_mul_cancel₀ _ c1).symm⟩, excluded_index⟩, rfl⟩

end almost_complex_lattice_automorphic.derivation_basis_structure.automorphic_torus_weight
