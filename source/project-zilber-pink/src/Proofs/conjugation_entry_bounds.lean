import Proofs.quadratic_form_bounded_approx
import Proofs.group_action_invariance_2
import Proofs.bounded_entry_estimates

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.B.analytic_root_selection
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex neg_j_times_tau int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma)
open approximation_growth_bounds (E Le)
open W (symplectic_structure over_morphism_component_properties)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain.T (determinant_mul_lie_lattice_entry_bounds inverse_representative_determinant_product equiv_mod_iff_map_eq)
variable {g R : ℕ}

theorem val_adjugate {σ : triplet_structure g} (h : σ ∈ symm_implies g) (witt_trunc_lift : (neg_j_times_tau σ)ᵀ = neg_j_times_tau σ) {W : matrix_over g ℝ} (s : anti_commutes_with_J W) :
    (neg_j_times_tau σ)⁻¹ * Wᵀ * neg_j_times_tau σ = cast_to_complex σ * W * cast_to_complex σ := ext_iff_trace_mul_right.2 fun Y => by
  rw [← matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.val_adjugate period_domain_axiom_holds_matrix_quadratic_form_bounds h s, ← trace_transpose (Yᵀ * _)]
  simp only [transpose_mul, transpose_transpose, witt_trunc_lift, mul_assoc]
theorem property_C_monotone (existence_bound_nat_param : matrix_quadratic_form_bounds.transform_inverse_bound) (iterated_ack_right_bound : matrix_quadratic_form_bounds.matrix_set_entry_bound) (b : approximation_growth_bounds.growth_param_conditions R) (gamma_existence_2 : bounded_inverse_approximation g R) (seq_E6_toM : g ≤ R) : ∀ σ ∈ symm_implies g, ∃ δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g,
    ∀ (ι : Type) (A : ι → matrix_over g ℤ) (ν : ℝ), 0 < ν → (∀ u, anti_commutes_with_J (int_matrix_to_real_matrix_quadratic_form_bounds (A u)) ∧ trace_JAJA (cast_to_complex σ) (int_matrix_to_real_matrix_quadratic_form_bounds (A u)) ≤ ν ∧
      cast_to_complex σ * int_matrix_to_real_matrix_quadratic_form_bounds (A u) * cast_to_complex σ ∈ Submodule.span ℝ (Set.range fun u => int_matrix_to_real_matrix_quadratic_form_bounds (A u))) →
        ∀ u i j, |((δ.1 * A u * δ⁻¹.1) i j : ℝ)| ≤ E 7 R * ν := fun σ hσ => by
  obtain ⟨c, c0, c1, gamma_existence_2⟩ := gamma_existence_2
  obtain ⟨a, a1, a0, existence_bound_nat_param⟩ := existence_bound_nat_param g c c0 R b seq_E6_toM c1
  obtain ⟨C, C1, iterated_ack_right_bound⟩ := iterated_ack_right_bound (fin_g_coproduct g) a a0 (E 2 R) (b.E 2) (by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact approximation_growth_bounds.approximate_function b (Le.add (.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E 1 seq_E6_toM)) (.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E 1 seq_E6_toM)))) a1
  rw [approximation_growth_bounds.E_add_cancel] at C1
  obtain ⟨δ, r⟩ := gamma_existence_2 σ hσ
  refine ⟨δ, fun ι A ν weight_bound_mul h u i j => le_trans ?_ (mul_le_mul_of_nonneg_right C1 weight_bound_mul.le)⟩
  have w := (existence_bound_nat_param _ r).1
  have t : ∀ u, int_matrix_to_real_matrix_quadratic_form_bounds (δ.1 * A u * δ⁻¹.1) = int_matrix_to_real_matrix_quadratic_form_bounds δ.1 * int_matrix_to_real_matrix_quadratic_form_bounds (A u) * int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1 := fun u => by rw [determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds]
  have k : ∀ u, (neg_j_times_tau (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ))⁻¹ * (int_matrix_to_real_matrix_quadratic_form_bounds (δ.1 * A u * δ⁻¹.1))ᵀ * neg_j_times_tau (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ) =
      int_matrix_to_real_matrix_quadratic_form_bounds δ.1 * (cast_to_complex σ * int_matrix_to_real_matrix_quadratic_form_bounds (A u) * cast_to_complex σ) * int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1 := fun u => by
    rw [t, val_adjugate r.1 w.1 (matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.conjugation_preserves_predicate δ (h u).1), matrix_quadratic_form_bounds.gaussian_sum_period_domain.T.equivariance_of_embedding helper_lemma δ hσ]
    simp only [mul_assoc, ← mul_assoc (int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1) (int_matrix_to_real_matrix_quadratic_form_bounds δ.1), inverse_representative_determinant_product, one_mul]
  refine iterated_ack_right_bound _ _ ν (Set.range fun u => δ.1 * A u * δ⁻¹.1) w weight_bound_mul ?_ _ ⟨u, rfl⟩ ?_ i j
  · rintro _ ⟨u, rfl⟩
    refine le_trans (le_of_eq ?_) (h u).2.1
    show ((int_matrix_to_real_matrix_quadratic_form_bounds (δ.1 * A u * δ⁻¹.1))ᵀ * _ * int_matrix_to_real_matrix_quadratic_form_bounds (δ.1 * A u * δ⁻¹.1) * _).trace = _
    rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, k, t, ← mul_assoc, trace_mul_comm _ (int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1), trace_JAJA]
    simp only [mul_assoc, ← mul_assoc (int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1) (int_matrix_to_real_matrix_quadratic_form_bounds δ.1), inverse_representative_determinant_product, one_mul]
  · show _ * (int_matrix_to_real_matrix_quadratic_form_bounds (δ.1 * A u * δ⁻¹.1))ᵀ * _ ∈ _
    rw [k]
    exact Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap
      (LinearMap.mulRight ℝ (int_matrix_to_real_matrix_quadratic_form_bounds δ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (int_matrix_to_real_matrix_quadratic_form_bounds δ.1)) _)).2 (by
        rintro _ ⟨v, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨v, rfl⟩, t v⟩) (h u).2.2)
theorem bounded_coset_covering {G ι : Type} [Group G] [Fintype ι] (H K : Subgroup G) (P : ℕ) (d : K → ι → ℤ) (b : ∀ a i, |(d a i : ℝ)| ≤ P)
    (k : ∀ a b, d a = d b → a.1 * b.1⁻¹ ∈ H) :
    ∃ T : Finset G, T.card ≤ (2 * P + 1) ^ Fintype.card ι ∧ ∀ γ ∈ K, ∃ t ∈ T, t⁻¹ * γ ∈ H := by
  classical
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩ := property_R_monotone_with_params H K P d b k
  have : Finite (K ⧸ H.subgroupOf K) := Nat.finite_of_card_ne_zero i_two_ge_one.ne'
  have := Fintype.ofFinite (K ⧸ H.subgroupOf K)
  refine ⟨Finset.univ.image fun p : K ⧸ H.subgroupOf K => (p.out : K).1,
    Finset.card_image_le.trans (Nat.card_eq_fintype_card.symm.trans_le inv_gamma_mul_eq_one), fun γ m => ⟨_, Finset.mem_image_of_mem _
      (Finset.mem_univ (QuotientGroup.mk ⟨γ, m⟩)), ?_⟩⟩
  exact (QuotientGroup.eq (s := H.subgroupOf K)).1 (QuotientGroup.out_eq' (QuotientGroup.mk (⟨γ, m⟩ : K)))
theorem eval_shift_hom {D : data_bundle_almost_complex_lattice_automorphic} {B : ℕ} {q : ℚ} {l : sq_matrix D.n ℚ} {r : Fin D.n → matrix_over g ℚ} {τ : vec_2 D.n ℝ → triplet_structure g} {y : vec_2 D.n ℝ}
    (h : transfer_structure_embedding_tower_proportionality D l r τ B q) (fx : ∀ v, over_morphism_component_properties l *ᵥ v = v) (hy : y ∈ symplectic_structure D (over_morphism_component_properties l)) (v : vec_2 D.n ℝ) :
    cast_to_complex (τ y) * continuous_linear_map_pi_proj r v * cast_to_complex (τ y) = continuous_linear_map_pi_proj r (-(v + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v)) := by
  rw [map_neg, map_add, map_smul, ← alpha_adjoint_bilinear h hy (fx (ad D.L ℝ y *ᵥ v))]
  exact almost_complex_identity ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 _ (reindexed_product_function h hy)).1 (alpha_adjoint_bilinear h hy (fx v))

end fast_growing_bounds_algebraic.B.analytic_root_selection
