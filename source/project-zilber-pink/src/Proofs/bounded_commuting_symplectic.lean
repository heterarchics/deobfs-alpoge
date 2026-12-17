import Proofs.symplectic_block_embedding
import Proofs.lie_lattice_entry_bounds_2
import Proofs.matrix_diophantine_approximation
import Proofs.gauss_sum_lattice_scaling
import Proofs.automorphism_specialization
import Proofs.automorphism_extension
import Proofs.matrix_tor_preserves
import Proofs.lie_algebra_pos_def
import Proofs.compact_lie_projection
import Proofs.lie_ideal_conjugation
import Proofs.quadratic_form_bounds_6
import Proofs.kronecker_span_surjectivity
import Proofs.matrix_quadratic_form_bounds_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain matrix_quadratic_form_bounds.gaussian_sum_period_domain.T IntermediateField
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g m N : ℕ} {τ τ' : triplet_structure g} {V : Fin m → matrix_over g ℤ}

structure bounded_commuting_family (N : ℕ) (τ : triplet_structure g) (V : Fin m → matrix_over g ℤ) : Prop where
  pt : τ ∈ symm_implies g
  en : ∀ k, omega_is_good (V k) ∈ centralizer_submodule_lie_lattice_entry_bounds τ ∧ transformed_trace_formula (V k) ≤ N
  ce : ∀ A : matrix_over g ℤ, (∀ k, A * V k = V k * A) → omega_is_good A ∈ centralizer_submodule_lie_lattice_entry_bounds τ

theorem norm_via_symplectic_trace (x : matrix_over g ℤ) : transformed_trace_formula x = -(xᵀ * J _ ℤ * x * J _ ℤ).trace := by
  rw [transformed_trace_formula, trace_mul_comm _ (J _ _)]
  simp only [mul_assoc]
theorem bounded_commuting_family.transpose_2 (h : bounded_commuting_family N τ V) (h' : τ' ∈ symm_implies g) {u u' : ℕ → matrix_over g ℤ} (inv_apply_2 : ∀ n, 0 < n → approx_mod_integer n (u' n * u n) 1)
    (weight_div_mul_left : ∀ n, 0 < n → ∃ k : ℤ, approx_mod_integer n ((u n)ᵀ * J _ ℤ * u n) (k • J _ ℤ))
    (span_of_algebra_map_image : ∀ φ, omega_is_good φ ∈ centralizer_submodule_lie_lattice_entry_bounds τ → ∃ ψ, omega_is_good ψ ∈ centralizer_submodule_lie_lattice_entry_bounds τ' ∧ ∀ n, 0 < n → approx_mod_integer n (u n * φ) (ψ * u n)) :
    ∃ V' : Fin m → matrix_over g ℤ, bounded_commuting_family N τ' V' := by
  classical
  choose V' v1 v2 using fun k => span_of_algebra_map_image _ (h.en k).1
  refine ⟨V', h', fun k => ⟨v1 k, ?_⟩, fun A' hA => (bilinear_form_shift_operator.kappa_injective (fin_g_coproduct g)).2 (centralizer_submodule_lie_lattice_entry_bounds τ') A' fun n hn => ?_⟩
  · refine le_of_eq_of_le ?_ (h.en k).2
    rw [norm_via_symplectic_trace, norm_via_symplectic_trace, int_equality_from_all_zmod fun n n0 => trace_congruence_modular (weight_div_mul_left n n0).choose_spec (inv_apply_2 n n0) (v2 k n n0) (v2 k n n0)]
  have matrix_left_inverse : ∀ (t A : matrix_over g ℤ) i j, ((single j i 1 * t - t * single j i 1) * A).trace =
      (t * A - A * t) i j := fun t A i j => by rw [trace_jacobi_identity, trace_single_mul, one_smul]
  obtain ⟨e, he, H⟩ := (bilinear_form_shift_operator.kappa_injective (fin_g_coproduct g)).1 (Finset.univ.image fun p : Fin m × fin_g_coproduct g × fin_g_coproduct g =>
    single p.2.2 p.2.1 1 * V p.1 - V p.1 * single p.2.2 p.2.1 1)
  simp only [Finset.forall_mem_image, matrix_left_inverse] at H
  have hp := Nat.mul_pos he hn
  obtain ⟨A₀, a1, a2⟩ := H n (u' (e * n) * A' * u (e * n)) fun p _ => by
    refine Nat.cast_mul (α := ℤ) e n ▸ (T.equiv_mod_iff_map_eq.2 ?_ : approx_mod_integer (e * n) _ _) p.2.1 p.2.2
    have delta_x_expansion_sum := T.equiv_mod_iff_map_eq.1 (inv_apply_2 _ hp)
    have h_main_implication := T.equiv_mod_iff_map_eq.1 (v2 p.1 _ hp)
    have commutator_prop_imp := congrArg (truncated_composition_in_kernel (e * n)) (hA p.1)
    simp only [map_mul, map_one] at delta_x_expansion_sum h_main_implication commutator_prop_imp ⊢
    have delta_eq_difference := mul_eq_one_comm.1 delta_x_expansion_sum
    generalize truncated_composition_in_kernel (e * n) (u _) = a, truncated_composition_in_kernel (e * n) (u' _) = a', truncated_composition_in_kernel (e * n) (V _) = s, truncated_composition_in_kernel (e * n) (V' _) = s',
      truncated_composition_in_kernel (e * n) A' = b at *
    have f2 : s = a' * s' * a := by rw [mul_assoc, ← h_main_implication, ← mul_assoc, delta_x_expansion_sum, one_mul]
    rw [f2]
    linear_combination (norm := noncomm_ring) a' * (s' * delta_eq_difference * b - b * delta_eq_difference * s' - commutator_prop_imp) * a
  obtain ⟨ψ, q_bracket_bound, pm_identity⟩ := span_of_algebra_map_image A₀ (h.ce _ fun k => (sub_eq_zero.1 (Matrix.ext fun i j => a1 (Finset.mem_univ (k, i, j)))).symm)
  refine ⟨ψ, q_bracket_bound, T.equiv_mod_iff_map_eq.2 ?_⟩
  have f2 := divisibility_scale_down (pm_identity _ hp)
  have l_fixes_vector_c := divisibility_scale_down (inv_apply_2 _ hp)
  replace a2 := T.equiv_mod_iff_map_eq.1 a2
  simp only [T.equiv_mod_iff_map_eq, map_mul, map_one] at f2 l_fixes_vector_c a2
  rw [← mul_one (truncated_composition_in_kernel n ψ), ← mul_eq_one_comm.1 l_fixes_vector_c, ← mul_assoc, ← f2, ← a2, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 l_fixes_vector_c,
    one_mul, mul_assoc, mul_eq_one_comm.1 l_fixes_vector_c, mul_one]

theorem matrix_conjugate (γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g) (hτ : τ ∈ symm_implies g) {φ : matrix_over g ℤ} (h : omega_is_good φ ∈ centralizer_submodule_lie_lattice_entry_bounds τ) : omega_is_good (γ.1 * φ * γ⁻¹.1) ∈ centralizer_submodule_lie_lattice_entry_bounds (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 τ) := by
  change _ = _ at h ⊢
  rw [toR_jacobian_eq] at h ⊢
  rw [T.equivariance_of_embedding helper_lemma γ hτ, determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds]
  linear_combination (norm := noncomm_ring) int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * (cast_to_complex τ * inverse_representative_determinant_product γ * int_matrix_to_real_matrix_quadratic_form_bounds φ - int_matrix_to_real_matrix_quadratic_form_bounds φ * inverse_representative_determinant_product γ * cast_to_complex τ + h) * int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1
theorem gamma_symplectic_properties (γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g) (n : ℕ) : approx_mod_integer n (γ⁻¹.1 * γ.1) 1 ∧ approx_mod_integer n (γ.1ᵀ * J _ ℤ * γ.1) ((1 : ℤ) • J _ ℤ) ∧
    ∀ φ, approx_mod_integer n (γ.1 * φ) (γ.1 * φ * γ⁻¹.1 * γ.1) :=
  ⟨T.equiv_mod_iff_map_eq.2 (by rw [T.approx_mul_inv]), T.equiv_mod_iff_map_eq.2 (by rw [SymplecticGroup.mem_iff'.1 γ.2, one_smul]),
    fun φ => T.equiv_mod_iff_map_eq.2 (by rw [mul_assoc _ _ γ.1, T.approx_mul_inv, mul_one])⟩

theorem bounded_commuting_family.relation_B_unique (h : bounded_commuting_family N τ V) (h' : bounded_commuting_family N τ' V) : τ' = τ := by
  obtain ⟨𝔷, integer_matrix_one, total_scale⟩ := (gl_secondary_theorem g).2.2.2.1 (Set.range fun k => omega_is_good (V k))
  obtain ⟨delta_x_expansion_sum, -, delta_eq_difference, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ h.pt
  obtain ⟨h_main_implication, -, commutator_prop_imp, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ' h'.pt
  have k := commutes_with_span (𝔩 := 𝔷) (Z := cast_to_complex τ) (Y := cast_to_complex τ') (fun A hA => by
    obtain ⟨c, A', hc, e1⟩ := T.scaling A
    refine ((centralizer_submodule_lie_lattice_entry_bounds τ).smul_mem_iff hc).1 (e1 ▸ h.ce A' fun k => T.intEmbed_injective ?_)
    rw [T.int_to_rat_mul, T.int_to_rat_mul, e1, smul_mul_assoc, mul_smul_comm, (integer_matrix_one A).1 hA _ ⟨k, rfl⟩])
    ((total_scale _).2 (by rintro _ ⟨k, rfl⟩; exact (h'.en k).1))
  refine (period_domain_axiom_holds_matrix_quadratic_form_bounds g).2.1 h'.pt h.pt ((delta_eq_difference.add commutator_prop_imp).isUnit.mul_left_cancel ?_)
  rw [neg_j_times_tau, neg_j_times_tau]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (delta_x_expansion_sum - h_main_implication - k)

theorem matrix_eq_entrywise (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ C : ℕ, ∀ (τ : triplet_structure g) (A : matrix_over g ℤ) (N : ℕ), hermite_reduction_conditions c τ → omega_is_good A ∈ centralizer_submodule_lie_lattice_entry_bounds τ → transformed_trace_formula A ≤ N →
    ∀ i j, |(A i j : ℝ)| ≤ (C * (N + 1) : ℕ) := by
  obtain ⟨c', hc', existence_bound_nat_param⟩ := root_counting_bound_unconditional g c hc
  obtain ⟨C, iterated_ack_right_bound⟩ := span_surjectivity_main_result (fin_g_coproduct g) c' hc'
  refine ⟨⌈C⌉₊, fun τ A N r a1 a2 i j => ?_⟩
  obtain ⟨-, delta_x_expansion_sum, delta_eq_difference, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ r.1
  replace delta_x_expansion_sum : _ = _ := delta_x_expansion_sum
  have real_part_of_2i_mu : int_matrix_to_real_matrix_quadratic_form_bounds (J (Fin g) ℤ) = J (Fin g) ℝ := Matrix.map_J _ (Int.castRingHom ℝ)
  have pair_element := J_squared (Fin g) ℝ
  have ad : ∀ A : matrix_over g ℤ, int_matrix_to_real_matrix_quadratic_form_bounds (-(J _ ℤ * Aᵀ * J _ ℤ)) = -(J _ ℝ * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * J _ ℝ) := fun A => by
    rw [← real_part_of_2i_mu, show (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ = int_matrix_to_real_matrix_quadratic_form_bounds Aᵀ from rfl, ← determinant_mul_lie_lattice_entry_bounds, ← determinant_mul_lie_lattice_entry_bounds]
    exact Matrix.map_neg _ (by simp) _
  have matrix_right_inverse : ∀ A : matrix_over g ℤ, omega_is_good A ∈ centralizer_submodule_lie_lattice_entry_bounds τ → omega_is_good (-(J _ ℤ * Aᵀ * J _ ℤ)) ∈ centralizer_submodule_lie_lattice_entry_bounds τ := fun A (h : _ = _) => by
    have := congrArg transpose h
    rw [toR_jacobian_eq, transpose_mul, transpose_mul] at this
    change _ = _
    rw [toR_jacobian_eq, ad]
    have h_exponential_bound : J (Fin g) ℝ * (cast_to_complex τ)ᵀ + cast_to_complex τ * J (Fin g) ℝ = 0 := by
      linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (cast_to_complex τ)ᵀ * pair_element + pair_element * cast_to_complex τ * J (Fin g) ℝ -
        J (Fin g) ℝ * delta_x_expansion_sum * J (Fin g) ℝ
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * delta_x_expansion_sum - h_exponential_bound * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * J (Fin g) ℝ -
      J (Fin g) ℝ * this * J (Fin g) ℝ
  have matrix_left_inverse : ∀ A : matrix_over g ℤ, omega_is_good A ∈ centralizer_submodule_lie_lattice_entry_bounds τ → (neg_j_times_tau τ)⁻¹ * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * neg_j_times_tau τ = int_matrix_to_real_matrix_quadratic_form_bounds (-(J _ ℤ * Aᵀ * J _ ℤ)) := fun A h => by
    have : _ = _ := matrix_right_inverse A h
    rw [toR_jacobian_eq] at this
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left _ (int_matrix_to_real_matrix_quadratic_form_bounds (-_)) delta_eq_difference.det_pos.ne'.isUnit, neg_j_times_tau, neg_mul, mul_assoc (J _ _), this, ad]
    congr 1
    linear_combination (norm := noncomm_ring) -pair_element * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * J (Fin g) ℝ * cast_to_complex τ
  refine (iterated_ack_right_bound _ _ (N + 1) {A | omega_is_good A ∈ centralizer_submodule_lie_lattice_entry_bounds τ ∧ transformed_trace_formula A ≤ N} (existence_bound_nat_param τ r).1 (by positivity) (fun A hA => ?_) A ⟨a1, a2⟩
    (Submodule.subset_span ⟨_, ⟨matrix_right_inverse A a1, le_of_eq_of_le ?_ a2⟩, (matrix_left_inverse A a1).symm⟩) i j).trans ?_
  · rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, matrix_left_inverse A hA.1, ← determinant_mul_lie_lattice_entry_bounds, ← toR_jacobian_eq, T.toR_preserves_trace, int_to_rat_trace_commutes, neg_mul, trace_neg]
    exact_mod_cast Int.le_add_one hA.2
  · rw [transformed_trace_formula, transformed_trace_formula, trace_mul_comm]
    simp only [transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, mul_assoc, J_squared,
      ← mul_assoc (J (Fin g) ℤ) (J _ _), one_mul, mul_one]
  · push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)

theorem abel (hV : ∀ k l, V k * V l = V l * V k) (h : cast_to_complex τ ∈ Submodule.span ℝ (Set.range fun k => int_matrix_to_real_matrix_quadratic_form_bounds (V k))) :
    ∃ 𝔞 : Lie g, 𝔞.toSubmodule = Submodule.span ℚ (Set.range fun k => omega_is_good (V k)) ∧ cast_to_complex τ ∈ matrix_quadratic_form_bounds.real_span_lie 𝔞 ∧
      ∀ A ∈ 𝔞, ∀ B ∈ 𝔞, A * B - B * A = 0 := by
  have k : ∀ A ∈ Submodule.span ℚ (Set.range fun k => omega_is_good (V k)), ∀ B ∈ Submodule.span ℚ (Set.range fun k => omega_is_good (V k)),
      A * B - B * A = 0 := fun A hA B hB => sub_eq_zero.2 (Commute.span_left (by
    rintro _ ⟨k, rfl⟩
    exact Commute.span_right (by rintro _ ⟨l, rfl⟩; exact (T.int_to_rat_mul _ _).symm.trans ((congrArg omega_is_good (hV k l)).trans
      (T.int_to_rat_mul _ _))) B hB) A hA).eq
  refine ⟨⟨_, fun {A B} hA hB => Set.mem_of_eq_of_mem (k A hA B hB) (Submodule.zero_mem _)⟩, rfl, Submodule.span_le.2 ?_ h, k⟩
  rintro _ ⟨k, rfl⟩
  exact Set.mem_of_eq_of_mem (toR_jacobian_eq (V k)).symm (toR_mem_span_toR (Submodule.subset_span ⟨k, rfl⟩))

theorem bounded_family_degree_bound (base : matrix_quadratic_form_bounds.divisibility_base_property) (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ κ : ℕ, ∀ (τ : triplet_structure g) m (V : Fin m → matrix_over g ℤ) (N : ℕ), hermite_reduction_conditions c τ →
    (∀ k, omega_is_good (V k) ∈ centralizer_submodule_lie_lattice_entry_bounds τ ∧ transformed_trace_formula (V k) ≤ N) → (∀ k l, V k * V l = V l * V k) →
    cast_to_complex τ ∈ Submodule.span ℝ (Set.range fun k => int_matrix_to_real_matrix_quadratic_form_bounds (V k)) → ∃ N', bound_predicate τ N' ∧ (N' : ℝ) ≤ (N + 2) ^ κ := by
  obtain ⟨C, en⟩ := matrix_eq_entrywise g hc
  obtain ⟨b, Z⟩ := bilinear_form_shift_operator.Z.total_scale bilinear_form_shift_operator.height_one_real bilinear_form_shift_operator.Z.integer_matrix_one (fin_g_coproduct g)
  obtain ⟨κ, H⟩ := existence_bound_lie_auxiliary lie_algebra_invariant_properties_main (main_theorem_hypotheses_conclusion period_domain_axiom_holds_matrix_quadratic_form_bounds real_lie_algebra_axiom_main lie_algebra_invariant_properties_main tau_plus_U_at_least_one_assertion condition_implies_tau_property_matrix_quadratic_form_bounds root_counting_bound_unconditional span_surjectivity_main_result) bilinear_form_shift_operator.Z.integer_matrix_one g c hc
  refine ⟨((C + 1 + b + 2) * b + 2) * κ, fun τ m V N r h1 h2 h3 => ?_⟩
  obtain ⟨𝔞, a1, a2, a3⟩ := abel h2 h3
  obtain ⟨𝔰, s1, s2⟩ := (gl_secondary_theorem g).2.1
  have ad : good_sequence_properties (𝔞 ⊓ 𝔰) τ := ⟨r.1, fun A hA => (s1 A).1 hA.2, (real_span_inf gl_secondary_theorem _ _).ge ⟨a2, (s2 _).2 ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ r.1).2.1⟩⟩
  have triangular_action_conditions : (0 : ℝ) ≤ N := N.cast_nonneg
  have c0_prime_bound : (2 : ℝ) ≤ N + 2 := by linarith
  have x1 := one_le_two.trans c0_prime_bound
  have t2 : bilinear_form_shift_operator.choice_admissibility (approx_star 𝔰) ((N + 2) ^ b) := by
    convert (Z N triangular_action_conditions).2.1 _ (period_domain_gaussian_sum_triple_product period_domain_axiom_holds_matrix_quadratic_form_bounds base (D1_lt_d period_domain_axiom_holds_matrix_quadratic_form_bounds) g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * omega_is_good _ + omega_is_good _ * A = 0
    rw [← zero_sub, int_to_rat_sub, T.intEmbed_symplectic_form, show omega_is_good (0 : matrix_over g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, anti_commutes_with_J]
  obtain ⟨N', bound_iterated, k_leq_R_bound⟩ := (H _ τ ((maximal_lie_algebra_slice_properties_hold g τ).2.1 _ ad).1).2 _ (by positivity) ((Z ((N + 2) ^ (C + 1 + b)) (by positivity)).2.2
    𝔞.toSubmodule 𝔰.toSubmodule (fun A hA => Submodule.span_mono (by
      rintro _ ⟨k, rfl⟩
      refine ⟨a1.ge (Submodule.subset_span ⟨k, rfl⟩), V k, rfl, fun i j => (en τ _ N r (h1 k).1 (h1 k).2 i j).trans
        (le_trans ?_ ((poly_eval_comp C 1 c0_prime_bound).trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ _))))⟩
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) C.cast_nonneg) (a1.le hA))
    ((Z _ (by positivity)).1 _ _ (pow_le_pow_right₀ x1 (Nat.le_add_left _ _)) t2)).2.1
  exact ⟨N', ⟨_, ⟨ad, fun A hA B hB => (a3 A hA.1 B hB.1).symm ▸ zero_mem _⟩, bound_iterated⟩,
    k_leq_R_bound.trans (T.up c0_prime_bound (by positivity) (T.up c0_prime_bound (by positivity) le_rfl b) κ)⟩

theorem submodule_membership_bound_from_torus_shift (base : matrix_quadratic_form_bounds.divisibility_base_property) (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) (g1 : self_referential_minimal_divisor) (ht : gaussian_sum_period_domain.number_theoretic_transfer) : submodule_membership_bound_matrix_determinant_diophantine_approximation := fun g => by
  obtain ⟨c, hc, gamma_existence_2⟩ := gamma_existence_2 g
  obtain ⟨M₀, m0, bs⟩ := base g c hc
  obtain ⟨M₁, m1, ht⟩ := ht g
  obtain ⟨M₂, double_poly_map, g1⟩ := g1 g
  obtain ⟨C, en⟩ := matrix_eq_entrywise g hc
  obtain ⟨κ, cs⟩ := bounded_family_degree_bound base g hc
  refine ⟨M₀ * M₁, by positivity, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := bs M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₁, ht⟩ := ht M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨C', opaque_implication_3⟩ := opaque_implication_3 helper_lemma (period_domain_gaussian_sum_triple_product period_domain_axiom_holds_matrix_quadratic_form_bounds base (D1_lt_d period_domain_axiom_holds_matrix_quadratic_form_bounds)) (bilinear_form_shift_operator.factorial_le_f bilinear_form_shift_operator.hypothesis_implication_opaque) g M c 𝒯 b hM
  have gamma_in_level3_implies : IsIntegral ℚ _ := ((primitive_root_exp_one_over_8M2 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional gamma_in_level3_implies
  refine ⟨(Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ) + 2) * c₁,
    fun τ hτ N U hU hs => ?_⟩
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ ((fun A : matrix_over g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)
  choose V v1 v2 using f1
  have hm := (Submodule.span ℝ ((fun A : matrix_over g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)).finrank_le
  rw [← f2, ← funext v2] at hs
  clear v2 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ ((fun A : matrix_over g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)) = m at hm V v1 hs
  have p : bounded_commuting_family N τ V := ⟨hτ, fun k => ⟨show _ = _ from toR_jacobian_eq (V k) ▸ (hU _ (v1 k)).2.1, (hU _ (v1 k)).2.2⟩, fun A hA =>
    (Commute.span_left (by
      rintro _ ⟨k, rfl⟩
      rw [toR_jacobian_eq]
      exact (determinant_mul_lie_lattice_entry_bounds _ _).symm.trans ((congrArg int_matrix_to_real_matrix_quadratic_form_bounds (hA k).symm).trans (determinant_mul_lie_lattice_entry_bounds _ _))) _ hs).eq⟩
  have orbit_embedding : ∀ k l, V k * V l = V l * V k := fun k l => (hU _ (v1 k)).1 _ (v1 l)
  obtain ⟨S, s1, s2⟩ := T.floor_log_theta_inverse_over_f (ι := Fin m × fin_g_coproduct g × fin_g_coproduct g) (C * (N + 1))
    (fun d (σ : triplet_structure g) => bounded_commuting_family N σ fun k => Matrix.of fun i j => d (k, i, j)) fun d p q hp hq => hq.relation_B_unique hp
  obtain ⟨k₁, matrix_right_inverse, matrix_left_inverse⟩ := opaque_implication_3 τ _ S this (mem_adjoin_simple_self _ _) fun σ _ => by
    obtain ⟨τ', u, mk, -⟩ := g1 M₂ double_poly_map dvd_rfl σ τ hτ
    obtain ⟨γ, r⟩ := gamma_existence_2 τ' mk.tgt
    obtain ⟨u', -, inv_apply_2⟩ := (torus_fourier_theta_series.automorphism_inverse_symplectic_torus_fourier_theta_series period_domain_axiom_holds_matrix_quadratic_form_bounds g σ τ τ' u mk).1
    obtain ⟨V', p'⟩ := p.transpose_2 mk.tgt inv_apply_2 (fun n hn => (mk.mul n hn).imp fun _ h => h.2) fun φ => T.opaque_ext_implies_bound (torus_fourier_theta_series.automorphism_inverse_symplectic_torus_fourier_theta_series period_domain_axiom_holds_matrix_quadratic_form_bounds) mk
    obtain ⟨V'', p''⟩ := p'.transpose_2 r.1 (fun n _ => (gamma_symplectic_properties γ n).1) (fun n _ => ⟨1, (gamma_symplectic_properties γ n).2.1⟩) fun φ h =>
      ⟨_, matrix_conjugate γ mk.tgt h, fun n _ => (gamma_symplectic_properties γ n).2.2 φ⟩
    exact ⟨τ', u, γ, mk, s2 (fun q => V'' q.1 q.2.1 q.2.2) _ (fun q => en _ _ N r (p''.en _).1 (p''.en _).2 _ _) p''⟩
  obtain ⟨γ, r⟩ := gamma_existence_2 τ hτ
  obtain ⟨N', n1, shift_two⟩ := cs _ m (fun k => γ.1 * V k * γ⁻¹.1) N r (fun k => ⟨matrix_conjugate γ hτ (p.en k).1, le_of_eq_of_le (by
      rw [norm_via_symplectic_trace, norm_via_symplectic_trace, int_equality_from_all_zmod fun n _ => trace_congruence_modular (gamma_symplectic_properties γ n).2.1 (gamma_symplectic_properties γ n).1 ((gamma_symplectic_properties γ n).2.2 _) ((gamma_symplectic_properties γ n).2.2 _)]) (p.en k).2⟩)
    (fun k l => by
      linear_combination (norm := noncomm_ring) γ.1 * (V k * T.approx_mul_inv γ * V l - V l * T.approx_mul_inv γ * V k + orbit_embedding k l) * γ⁻¹.1) (by
      rw [T.equivariance_of_embedding helper_lemma γ hτ]
      refine Submodule.mem_comap (f := LinearMap.mulRight ℝ (int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (int_matrix_to_real_matrix_quadratic_form_bounds γ.1)).1
        (Submodule.span_le.2 ?_ hs)
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, (determinant_mul_lie_lattice_entry_bounds _ _).trans (congrArg (· * _) (determinant_mul_lie_lattice_entry_bounds _ _))⟩)
  replace n1 := (analytic_zeta_polynomial_dependence_result helper_lemma symplectic_group_preserves_slices g γ⁻¹ _).1 _ n1
  obtain ⟨l1, choice_q_H_pi_bound, m_divisible_by_three, choice_cp_log_q_bound⟩ := helper_lemma g
  rw [l1, l1, ← ((choice_cp_log_q_bound _ (choice_q_H_pi_bound γ).1).2 τ hτ).2.2 _ (choice_q_H_pi_bound γ⁻¹).1, ← T.int_to_rat_mul, T.approx_mul_inv, ring_hom_one_matrix_quadratic_form_bounds_2, (m_divisible_by_three τ).1] at n1
  obtain ⟨-, s, s0, hs⟩ | ⟨𝔫, X, x0, x1, c0_prime_bound, -⟩ := ht τ k₁ N' matrix_right_inverse n1
  · refine ⟨Function.ne_iff.2 (nonzero_coordinate_exists_symplectic_block_embedding b hτ), s, s0, fun i => W.matrix_determinant_and_nullspace.mono (hs i).2 ?_⟩
    have triangular_action_conditions : (0 : ℝ) ≤ N := N.cast_nonneg
    have c0_prime_bound : (2 : ℝ) ≤ N + 2 := by linarith
    have theta_log_map : 0 ≤ Real.log (3 * N') := by exact_mod_cast Real.log_natCast_nonneg (3 * N')
    refine T.up c0_prime_bound (by positivity) (le_trans ?_ (poly_eval_comp _ _ c0_prime_bound)) _
    have one_le_y_x : (S.card : ℝ) ≤ (N + 2) ^ ((2 * C + 1 + 1) * (g + g) ^ 4) := by
      have : S.card ≤ ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4 := s1.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans
        (Nat.pow_le_pow_right (by positivity) (by
          simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hm ⊢
          nlinarith [Nat.mul_le_mul_right ((g + g) * (g + g)) hm])))
      rw [pow_mul]
      exact le_trans (by exact_mod_cast this) (pow_le_pow_left₀ (by positivity) (poly_eval_comp (2 * C + 1) 1 c0_prime_bound) _)
    have y2 : Real.log (3 * N') ≤ 3 * (N + 2) ^ κ := (Real.log_le_self (by positivity)).trans (by linarith)
    refine (mul_le_mul (Nat.cast_le.2 matrix_left_inverse) y2 theta_log_map (by positivity)).trans ?_
    rw [pow_add]
    push_cast
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left one_le_y_x C'.cast_nonneg)
      (Nat.cast_nonneg _)) (by positivity)) (by ring)
  · obtain ⟨𝔞, -, a2, a3⟩ := abel orbit_embedding hs
    have le := c0_prime_bound.trans (((gl_secondary_theorem g).2.2.2.2 τ hτ).2 𝔞 a2)
    refine absurd (eq_bot_iff.2 fun A hA => Submodule.span_le (p := ⊥).2 ?_ (x1 hA)) x0
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact a3 x (le hx) y (le hy)

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T
