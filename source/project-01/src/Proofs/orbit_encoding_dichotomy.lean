import Proofs.diophantine_implication_chains
import Proofs.valuation_approx_galois
import Proofs.homogeneous_valuation_transfer
import Proofs.integral_closure_valuation_2
set_option autoImplicit false

namespace ideal_saturation_main_theorems.D
open MvPolynomial derivation_frame_existence ideal_saturation_main_theorems.B Set
namespace form_preservation_diophantine
variable {N q D : ℕ} {K : Type} [Field K] {I : Ideal (exponential_map_posdef N K)} {G : Fin q → exponential_map_posdef N K}

theorem move_composition_preserves_property (o : extended_hypotheses_bundle) {g : GL (Fin N) K} (s : span_equals_homogeneous_ideal_element D (move g I) G) (h : GL (Fin N) K) :
    span_equals_homogeneous_ideal_element D (move (g * h) I) fun j => subst h.val (G j) := fun f => by
  have c : ∀ (a b : GL (Fin N) K) (f : exponential_map_posdef N K), a * b = 1 → subst b.val (subst a.val f) = f := fun a b f e => by
    rw [(o.subst N K f).2.1, ← Units.val_mul, e, Units.val_one, (o.subst N K f).1]
  obtain ⟨f, rfl⟩ : ∃ f', subst h.val f' = f := ⟨_, c h⁻¹ h f (inv_mul_cancel h)⟩
  have l : Function.LeftInverse (subst (h⁻¹).val) (subst h.val) := fun f => c h h⁻¹ f (mul_inv_cancel h)
  have e := Submodule.apply_mem_span_image_iff_mem_span (s := range G) (x := f)
    (f := (aeval fun i => ∑ j, C (h.val i j) * X j : exponential_map_posdef N K →ₐ[K] exponential_map_posdef N K).toLinearMap) l.injective
  rw [← range_comp] at e
  rw [← (o.move N K I g).2.2.1 h, (o.move N K (move g I) h).2.1 f]
  exact (e.trans (s f)).trans (and_congr_right fun _ => ⟨(o.subst N K f).2.2.1 _ D, fun u =>
    (congrArg (·.IsHomogeneous D) (l f)).mp ((o.subst N K _).2.2.1 _ D u)⟩)

theorem existence_transcendence_basis_solution (s : span_equals_homogeneous_ideal_element D I G) (m : GL (Fin q) K) : span_equals_homogeneous_ideal_element D I fun j => ∑ i, C (m.val j i) * G i := fun f => by
  refine Iff.trans (SetLike.ext_iff.1 (le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun j => ?_))
    (Submodule.span_le.2 (range_subset_iff.2 fun j => ?_))) f) (s f)
  · exact (Submodule.mem_span_range_iff_exists_fun K).2 ⟨m.val j, Finset.sum_congr rfl fun i _ => smul_eq_C_mul _ _⟩
  · refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨(m⁻¹).val j, ?_⟩
    simp only [← smul_eq_C_mul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, Units.inv_mul, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]

variable [CharZero K]
theorem gl_integral_lift {g : Matrix (Fin N) (Fin N) ℚ} (h : half_integer_inverse_matrix g) : ∃ u : GL (Fin N) K, u.val = Matrix.of fun i j => (g i j : K) := by
  obtain ⟨g', e, -⟩ := h
  exact ⟨⟨(Rat.castHom K).mapMatrix g, (Rat.castHom K).mapMatrix g', by rw [← map_mul, e, map_one],
    by rw [← map_mul, mul_eq_one_comm.1 e, map_one]⟩, rfl⟩

theorem inj {y y' : Fin q × bounded_multi_indices N D → K} (h : ef (coordinate_variable_embedding N D q) y = ef (coordinate_variable_embedding N D q) y') : y = y' := by
  have e : ∀ (y : Fin q × bounded_multi_indices N D → K) i, (ef (coordinate_variable_embedding N D q) y i.1).coeff i.2.1 = y i := fun y i =>
    (congrArg (·.coeff i.2.1) (gl_lift_degree_bounds.map_commutes_with_homogeneous_extraction (aeval y : _ →ₐ[ℚ] K).toRingHom fun α => X (i.1, α))).trans ((completion_lipschitz_norm_bounds.eval_tuple _ i.2).trans (aeval_X y i))
  funext i
  rw [← e y i, h, e]

variable {ι : Type} {n s : ℕ} {U : Fin q → exponential_map_posdef N (MvPolynomial ι ℚ)} {ψ : Fin s → MvPolynomial ι ℚ} (o : extended_hypotheses_bundle)
include o
theorem hensel_derivative_val_one_factorization [Fintype ι] (fb : transcendence_degree_valuation_existence_ambient_hypotheses_valuation_transfer) (prod_type_decidable : height_bound_via) (lo : transcendence_criterion_statement) (proper_subgroup_existence : specialization_nonvanishing_condition) (hom : ∀ j, (U j).IsHomogeneous D) {E : Type} [Field E]
    [CharZero E] {y : ι → E} (top : IntermediateField.adjoin ℚ (range y) = ⊤) (ha : ∀ O, good_basis_data ψ O y ↔ exists_lift_with_bounded_coeff (N - (n + 1)) O (ef U y)) :
    (∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ y' : ι → K, weight_data_structure_analytic_structural_axioms y y' → aeval y' u ≠ 0 → ¬ existence_good_point_of_degree_n n D (ef U y')) ∨ ∃ (p : ℕ) (τ : Fin p → E),
      transcendence_finiteness_condition y ψ τ ∧ ∀ (u₀ : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), (∀ i, aeval y (w i) = aeval y u₀ * τ i) →
        ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ v : Fin p → K, ∃ c : Finset (exponential_map_posdef (n + 1) K), ∀ y' : ι → K, weight_data_structure_analytic_structural_axioms y y' →
          aeval y' (u * u₀) ≠ 0 → existence_good_point_of_degree_n n D (ef U y') → (∀ i, v i = aeval y' (w i) / aeval y' u₀) →
            ∃ z ∈ c, nonzero_chi_with_trdeg_witness (saturation_2 (gen (ef U y'))) z := by
  by_cases one_point_to_k : existence_good_point_of_degree_n n D (ef U y)
  swap
  · obtain ⟨u, u0, h⟩ := o.spec_transfer N n D E (Fin q) _ y _ top hom
    exact .inl ⟨u, u0, fun y' k ne p => one_point_to_k (h K y' k ne p)⟩
  obtain ⟨fa, R, _, _, x, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := one_point_to_k
  obtain ⟨pt, -, -, up⟩ := o.valuation_divisibility_axioms N D E R (Fin q) _ x fa.1 g1
  obtain ⟨⟨R', _, _, j, det_valuation⟩, up⟩ := up (AlgebraicClosure E) (algebraMap E _)
  obtain ⟨p, m, τ, π, ind, pi_ne_zero_3, rel_iff_char_equiv, fr⟩ := fb N n D E R R' (Fin q) _ y _ x j top fa pt g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result det_valuation
  refine .inr ⟨p, τ, lo E _ s p y ψ τ top (prod_type_decidable E _ s p m y ψ τ π top ind pi_ne_zero_3 fun O v => ?_), fun u₀ w hw => ?_⟩
  · have t : ((∀ i, y i ∈ O) ∧ exists_lift_with_bounded_coeff (N - (n + 1)) O (ef U y)) ↔
        (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1 :=
      ⟨fun h => (ha O).2 h.2, fun h => ⟨h.1, (ha O).1 h⟩⟩
    have := fr O v
    rwa [t] at this
  · obtain ⟨u, χ, u0, h⟩ := proper_subgroup_existence N n D E (Fin q) _ y _ top hom p τ u₀ w R' _ hw (up R' j eta2_over_eta3_cubed det_valuation).1 (det_valuation.2.2.trans g2) rel_iff_char_equiv
    refine ⟨u, u0, fun v => ⟨{map (aeval v : _ →ₐ[ℚ] K).toRingHom χ}, fun y' k ne p' e => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩⟩
    rw [_root_.funext e]
    exact h K y' k ne p'

theorem orbit_action {a : ι → MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ ι) ℚ} (nat_log_eval : ∀ y y' : ι → K, ef U y = ef U y' → y = y')
    (h2 : ∀ (y : ι → K) γ j, ef U (eval_sum_elim_poly a γ y) j = ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (ef U y j'))
    {y : ι → K} {g : GL (Fin N) K} (sd : span_equals_homogeneous_ideal_element D (move g I) (ef U y)) :
    (∀ γ ∈ pair_of_dyadic_invertible_matrices N q, ∃ g, span_equals_homogeneous_ideal_element D (move g I) (ef U (eval_sum_elim_poly a (Rat.cast ∘ γ) y))) ∧
      ∀ y', (∃ g, span_equals_homogeneous_ideal_element D (move g I) (ef U y')) → ∃ γ, y' = eval_sum_elim_poly a γ y := by
  refine ⟨fun γ hγ => ?_, fun y' ⟨g', h_mem⟩ => ?_⟩
  · obtain ⟨h, e⟩ := gl_integral_lift (K := K) hγ.1
    obtain ⟨m, e'⟩ := gl_integral_lift (K := K) hγ.2
    have := existence_transcendence_basis_solution (move_composition_preserves_property o sd h) m
    rw [e, e'] at this
    rw [_root_.funext (h2 y (Rat.cast ∘ γ))]
    exact ⟨g * h, this⟩
  · have := move_composition_preserves_property o sd (g⁻¹ * g')
    rw [mul_inv_cancel_left] at this
    generalize g⁻¹ * g' = h at this
    choose m hm using fun j => (Submodule.mem_span_range_iff_exists_fun K).1
      ((this (ef U y' j)).2 ((h_mem _).1 (Submodule.subset_span ⟨j, rfl⟩)))
    refine ⟨Sum.elim (fun u => h.val u.1 u.2) fun u => m u.1 u.2, nat_log_eval _ _ (_root_.funext fun j => ?_)⟩
    rw [h2, ← hm]
    exact Finset.sum_congr rfl fun i _ => smul_eq_C_mul _ (m j i)
end form_preservation_diophantine

attribute [local irreducible] coordinate_variable_embedding bounded_multi_indices in
theorem main_theorem_chain : extended_hypotheses_bundle → transcendence_degree_valuation_existence_ambient_hypotheses_valuation_transfer → height_bound_via → transcendence_criterion_statement → compactness_like_property_main_implication_chain_4 → universal_polynomial_system_condition → ideal_decomposition_and_valuation_condition → specialization_nonvanishing_condition → finite_witness_set_for_chi_condition := by
  intro o fb prod_type_decidable lo of approx_of_leq_R lb proper_subgroup_existence N n d K _ _ T fg
  obtain ⟨D, q, lb⟩ := lb N n d
  obtain ⟨s, ψ, a, ac, hom, ha⟩ := approx_of_leq_R N (N - (n + 1)) D q
  obtain ⟨c, hc⟩ := of _ _ K s a ψ _ T ac fg (exponential_map_posdef (n + 1) K) (fun y => existence_good_point_of_degree_n n D (ef (coordinate_variable_embedding N D q) y))
    (fun y χ => nonzero_chi_with_trdeg_witness (saturation_2 (gen (ef (coordinate_variable_embedding N D q) y))) χ) fun E _ _ y top => form_preservation_diophantine.hensel_derivative_val_one_factorization o fb prod_type_decidable lo proper_subgroup_existence hom top ((ha E).2 y).1
  refine ⟨c, fun I gt_implies_trivial_gt => ?_⟩
  obtain ⟨l1, sum_type_cardinality_bound⟩ := lb K T I gt_implies_trivial_gt
  obtain ⟨h1, h2⟩ := ha K
  obtain ⟨y, ⟨g, sd⟩, χ, m, n0, R, _, _, x, t, d_dx2, r⟩ := hc {y | ∃ g, span_equals_homogeneous_ideal_element D (move g I) (ef (coordinate_variable_embedding N D q) y)}
    ⟨fun y h => h.elim fun g sd => form_preservation_diophantine.orbit_action o (fun _ _ => form_preservation_diophantine.inj) (fun y => (h2 y).2) sd, fun O hO => by
      obtain ⟨g, G, sd, go⟩ := sum_type_cardinality_bound O hO
      obtain ⟨y, rfl⟩ := h1 G (l1 g G sd).2.1.1
      exact ⟨y, ⟨g, sd⟩, ((h2 y).1 O).2 go⟩⟩ fun y h => h.elim fun g sd => (l1 g _ sd).2
  rw [(l1 g _ sd).1, (o.move N K I g).2.2.2.2.2.1] at d_dx2
  exact ⟨χ, m, n0, R, inferInstance, inferInstance, _, t, polynomial_nor_bound.sigma_fst_is_type_fn o.move d_dx2, r⟩

end ideal_saturation_main_theorems.D
