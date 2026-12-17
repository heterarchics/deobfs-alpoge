import Proofs.analytic_family_bounds
import Proofs.gaussian_theta_transformations_5
import Proofs.isogeny_lattice_decomposition
import Proofs.jacobian_det_expansion
import Proofs.quadratic_form_height
import Proofs.theta_series_norm_bounds
import Proofs.height_bound_quadratic_forms

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework.gaussian_theta_transformations multivariable_power_series_bounds

def complexity_bound_gN (g N : ℕ) : ℕ := (N ^ (2 * g) * (4 * N ^ 2)) ^ (2 * N ^ (2 * g)) + N ^ (2 * g * (g + 1)) + g * N ^ 2 +
  4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) + N ^ 2 * (4 * g + 8) * explicit_nonzero_constant g +
  N ^ (8 * (g + 1)) * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * explicit_nonzero_constant g)) * 4 ^ g) ^ (g + 1)) ^ 4

variable {g N : ℕ}

private theorem finite_card_bound (hN : N ≠ 0) (p : isogeny_structure g N → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (N ^ (2 * g) * (4 * N ^ 2)) ^ (2 * N ^ (2 * g)) := by
  have h : 0 < 4 * N ^ 2 := by positivity
  let f : {s // p s} → doubled_state_space g N → connected_decomposition_group_action (Fin g) N × Polynomial.nthRootsFinset (4 * N ^ 2) (1 : ℂ) := fun s b =>
    (b.elim s.1.left s.1.right, ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.root_of_unity_inner_product b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| isogeny_structure.ext
    (funext fun b => congrArg Prod.fst (congrFun e (.inl b))) (funext fun b => congrArg Prod.fst (congrFun e (.inr b)))
    (funext fun b => congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (connected_decomposition_group_action (Fin g) N) = N ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, Nat.card_sum, e, Nat.card_eq_finsetCard, ← two_mul]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem evaluation_norm_map_identity (hM : N ≠ 0) (s : isogeny_structure g N) (P : matrix_vector_pair g) (r : doubled_state_space g N)
    (t : extended_index_type_matrix_quadratic_forms_3 g) : ‖s.prodLift_x P r t‖ = ‖derivative_coefficient_map N P (r.map s.left s.right) t‖ := by
  rw [isogeny_structure.prodLift_x, Pi.smul_apply, norm_smul, norm_eq_one_of_pow_eq_one (s.root_of_unity_inner_product r) (by positivity),
    one_mul]

private theorem norm_equality_via (hM : N ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (b : connected_decomposition_group_action (Fin g) N) :
    ‖theta_series_zero_linear_term N Ω b‖ = ‖gaussian_lattice_product Ω (scaled_base_point b)‖ := by
  rw [twisted_eval_symmetric_case h.1, norm_mul, norm_eq_one_of_pow_eq_one (root_of_unity_order_bound_matrix_quadratic_forms b) (by positivity),
    one_mul]

private theorem composed_eval_norm_identity (hM : N ≠ 0) (s : isogeny_structure g N) {P : matrix_vector_pair g} (h : symmetric_positive_definite_imaginary P.1)
    (a : connected_decomposition_group_action (Fin g) N) : ‖s.prodLift_x P (.inl a) (.inl (.inl false))‖ = ‖gaussian_lattice_product P.1 (scaled_base_point (s.left a))‖ :=
  (evaluation_norm_map_identity hM s P (.inl a) (.inl (.inl false))).trans (norm_equality_via hM h (s.left a))

private theorem derivative_root_of_unity_scaling {F : ℂ → ℂ} {η c x : ℂ} {n : ℕ} (hn : n ≠ 0) (hη : η ^ n = 1)
    (h : HasDerivAt (fun t => η * F t) (c * (η * x)) 0) : HasDerivAt F (c * x) 0 := by
  have h0 : η ≠ 0 := fun e => by simp [e, hn] at hη
  simpa only [mul_left_comm c, inv_mul_cancel_left₀ h0] using h.const_mul η⁻¹

theorem existence_system_sym2_direct_sum (hN : 2 * def_factorial_power_bound g ≤ N) (h₂ : Even N) : ∃ (S : Type) (_ : Fintype S)
    (X : analytic_family_structure_multivariable_power_series_bounds (Sym2 (Fin g) ⊕ Fin g) (connected_decomposition_group_action (Fin g) N) (connected_decomposition_group_action (Fin g) N) (Option (Fin g) → connected_decomposition_group_action (Fin g) N) S 8
      (4 * (g + 1))) (r t : ℝ), X.conditions (complexity_bound_gN g N) ∧ 4 ^ g * r < t ∧
      (∀ χ, covering_condition_matrix_quadratic_forms_2 χ → X.coeff_bounded_by_q_pow χ t) ∧ X.tree_data_validity r ∧
      ∃ (s : S) (n : ℂ), ∀ P : matrix_vector_pair g, symmetric_positive_definite_imaginary P.1 → ∃ ξ ∈ X.domain, X.base s ξ = theta_series_zero_linear_term N P.1 ∧
        X.fibre s ξ = theta_series_with_shift_gaussian_theta_transformations_3 N P.1 P.2 ∧ X.form s ξ = fun f => n * det_option_matrix N f P ^ 4 := by
  have hL : def_factorial_power_bound g ≤ N := by omega
  have hM : N ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hL).ne'
  obtain ⟨fin, card⟩ := finite_card_bound (g := g) hM isogeny_structure.twist_surjectivity
  let := Fintype.ofFinite {s : isogeny_structure g N // s.twist_surjectivity}
  obtain ⟨o, o₁, o₂⟩ := isogeny_structure.exists_special (g := g) (M := N)
  obtain ⟨mv_poly_ring_weighted_homogeneity_frobenius_approximation, hR⟩ := main_theorem_nonzero_bound g
  have hC := main_norm_bound_natural g hM (mul_ne_zero two_ne_zero mv_poly_ring_weighted_homogeneity_frobenius_approximation)
  obtain ⟨n, hn⟩ : ∃ n, n = N ^ (8 * Fintype.card (Option (Fin g))) := ⟨_, rfl⟩
  let W (s : isogeny_structure g N) (P : matrix_vector_pair g) (f : Option (Fin g) → connected_decomposition_group_action (Fin g) N) : ℂ :=
    (of fun i t : Option (Fin g) => s.prodLift_x P (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det
  have c₁ : Fintype.card (Sym2 (Fin g) ⊕ Fin g) ≤ (g + 2) ^ 2 := by
    have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
    rw [Fintype.card_prod, Fintype.card_fin] at this
    rw [Fintype.card_sum, Fintype.card_fin]
    nlinarith
  have c₂ : Fintype.card (connected_decomposition_group_action (Fin g) N) = N ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : N ^ (2 * g) ≤ N ^ (2 * g * (g + 1)) := Nat.pow_le_pow_right hM.bot_lt (by nlinarith)
  have ex : ∀ (s : isogeny_structure g N) f, bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (construct_lattice_from_symmetric_data N ξ).1} (complexity_bound_gN g N) fun ξ =>
      prod_units_pow (sym2_finsupp_zero_or_m_sq g N) ξ ^ (4 * (g + 1)) * (n * W s (construct_lattice_from_symmetric_data N ξ) f ^ 4) := fun s f => by
    have k := s.determinant_height_bound_matrix_quadratic_forms hM (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
    rw [← hn] at k
    simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option, Fintype.card_fin] at k
    refine k.mono (le_trans ?_ (show 4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) ≤ _ by
      unfold complexity_bound_gN; omega))
    nlinarith [Nat.mul_le_mul_left (g + 1) c₁]
  have up : ∀ (s : isogeny_structure g N) ξ, bounded_below_structure N (2 * explicit_nonzero_constant g) (construct_lattice_from_symmetric_data N ξ) →
      (∀ r t, ‖s.prodLift_x (construct_lattice_from_symmetric_data N ξ) r t‖ ≤ complexity_bound_gN g N) ∧
        ∀ f, ‖n * W s (construct_lattice_from_symmetric_data N ξ) f ^ 4‖ ≤ complexity_bound_gN g N := fun s ξ hξ => by
    have k := fun r t => (evaluation_norm_map_identity hM s _ r t).trans_le (hC _ (bounded_below_structure.sign_of_bool (mul_ne_zero two_ne_zero mv_poly_ring_weighted_homogeneity_frobenius_approximation) hξ) hξ _ _)
    have le : n * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * explicit_nonzero_constant g)) * 4 ^ g) ^ (g + 1)) ^ 4 ≤ complexity_bound_gN g N := by
      rw [hn, Fintype.card_option, Fintype.card_fin]
      exact Nat.le_add_left _ _
    generalize 3 ^ ((g + 4) * (2 * explicit_nonzero_constant g)) * 4 ^ g = C at k le
    refine ⟨fun r t => (k r t).trans (Nat.cast_le.2 (le_trans ?_ le)), fun f => le_trans ?_ (Nat.cast_le.2 le)⟩
    · exact (((Nat.le_self_pow g.succ_ne_zero C).trans (Nat.le_mul_of_pos_left _ (g + 1).factorial_pos)).trans
        (Nat.le_self_pow four_ne_zero _)).trans (Nat.le_mul_of_pos_left _ (hn ▸ pow_pos hM.bot_lt _))
    · rw [norm_mul, norm_pow, Complex.norm_natCast]
      push_cast
      gcongr
      exact (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _).trans_eq (by simp)
  have both : ∀ {s t : isogeny_structure g N} {P Q Z}, s.perm_preserves_agreement_sets P Q → t.perm_preserves_agreement_sets P Z → ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.prodLift_x Q (.inl a) (.inl (.inl false))) = c • (fun a => t.prodLift_x Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.prodLift_x Q (.inr b) (.inl (.inl true))) = d • (fun b => t.prodLift_x Z (.inr b) (.inl (.inl true))) ∧
      (fun f => n * W s Q f ^ 4) = (c ^ 8 * d ^ (4 * (g + 1))) • fun f => n * W t Z f ^ 4 := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_, funext fun b => ?_,
      funext fun f => ?_⟩
    · have e : c * _ = c' * _ := (h₁.branch_scalar (.inl a) false).symm.trans (h₃.branch_scalar (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.branch_scalar (.inr b) true).symm.trans (h₃.branch_scalar (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div,
        ← h₃.lead_from_matrix f, h₁.lead_from_matrix f, mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : analytic_family_structure_multivariable_power_series_bounds (Sym2 (Fin g) ⊕ Fin g) (connected_decomposition_group_action (Fin g) N) (connected_decomposition_group_action (Fin g) N) (Option (Fin g) → connected_decomposition_group_action (Fin g) N)
      {s : isogeny_structure g N // s.twist_surjectivity} 8 (4 * (g + 1)) :=
    { domain := {ξ | symmetric_positive_definite_imaginary (construct_lattice_from_symmetric_data N ξ).1}
      reduced := {ξ | reduced_nonnegative_structure N (construct_lattice_from_symmetric_data N ξ)}
      base := fun s ξ a => s.1.prodLift_x (construct_lattice_from_symmetric_data N ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.prodLift_x (construct_lattice_from_symmetric_data N ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ f => n * W s.1 (construct_lattice_from_symmetric_data N ξ) f ^ 4
      denominator := sym2_finsupp_zero_or_m_sq g N
      size := fun ξ => trace_imaginary (construct_lattice_from_symmetric_data N ξ).1
      isOpen := positivity_set_is_open_matrix_quadratic_forms_2
      isPreconnected := positivity_set_is_preconnected_matrix_quadratic_forms_2
      h_reduced_subset := fun ξ hξ => (reduced_nonnegative_structure.reduced hξ).symm_implies
      floor_scaled_value_in_interval := fun ξ hξ t ht => positivity_preserved_under_upward_shift_matrix_quadratic_forms_2 hξ ht
      bounded_expansion_exists := fun s a => ⟨_, by simpa using s.1.height_bound_2g_base_case hM (.inl a) false⟩
      h_bounded_order_expansion := fun s b => ⟨_, by simpa using s.1.height_bound_2g_base_case hM (.inr b) true⟩
      scaled_bounded := fun s f => ⟨_, ex s.1 f⟩
      conjugate := fun s s' ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨Q, k₁, k₃⟩ := s'.2.1 P h₁
        obtain ⟨index_map_x, rfl⟩ := map_surjective_onto_symmetric hM k₁.1
        exact ⟨index_map_x, k₁, both h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨t, Q, k₁, k₂, k₃⟩ := decomposition_via_lattice hM h₂ h₁
        obtain ⟨index_map_x, rfl⟩ := map_surjective_onto_symmetric hM k₂.reduced.symm
        exact ⟨⟨t, k₁⟩, index_map_x, k₂, both h₃ k₃⟩
      upper := ⟨N ^ 2 * (4 * g + 8) * explicit_nonzero_constant g, complexity_bound_gN g N,
        {ξ | bounded_below_structure N (2 * explicit_nonzero_constant g) (construct_lattice_from_symmetric_data N ξ)}, fun ξ hξ => (hR N hM _ hξ).double_braid_map mv_poly_ring_weighted_homogeneity_frobenius_approximation,
        fun ξ hξ => bounded_below_structure.sign_of_bool (mul_ne_zero two_ne_zero mv_poly_ring_weighted_homogeneity_frobenius_approximation) hξ, fun ξ hξ B hB t ht => (hR N hM _ hξ).shift mv_poly_ring_weighted_homogeneity_frobenius_approximation hB ht,
        fun s ξ hξ => ⟨fun _ => (up s.1 ξ hξ).1 _ _, fun _ => (up s.1 ξ hξ).1 _ _, (up s.1 ξ hξ).2⟩⟩
      lower := fun s ξ hξ => by
        obtain ⟨a, ha⟩ := (reduced_nonnegative_structure.reduced hξ).exists_bounded_evaluation hL
        obtain ⟨b, hb⟩ := reduced_nonnegative_structure.exists_bounded_evaluation hξ hL
        obtain ⟨a, rfl⟩ := s.1.left_surjective a
        obtain ⟨b, rfl⟩ := s.1.right_surjective b
        exact ⟨⟨a, ha.trans_eq (composed_eval_norm_identity hM _ (reduced_nonnegative_structure.reduced hξ).symm_implies a).symm⟩, b,
          hb.trans_eq (evaluation_norm_map_identity hM s.1 (construct_lattice_from_symmetric_data N ξ) (.inr b) (.inl (.inl true))).symm⟩
      compact := fun t => by
        obtain ⟨K, k₁, k₂, k₃⟩ := height_sublevel_set_is_compact (g := g) hM t
        exact ⟨_, preimage_of_compact_is_compact_matrix_quadratic_forms_2 hM k₁, fun ξ hξ => k₂ _ hξ, fun ξ hξ h => k₃ _ hξ h⟩
      reduced_bound := fun s ξ hξ c d v hc hd => by
        have h4 : 4 * N ^ 2 ≠ 0 := by positivity
        simp only [map_additivity_matrix_quadratic_forms] at hc hd
        refine map_injective_matrix_quadratic_forms_2 hM ((reduced_nonnegative_structure.reduced hξ).derivative_uniqueness_implies_zero hL
          (map_output_is_symmetric v) (c := c) (d := d) (fun b => ?_) fun b => ?_)
        · obtain ⟨a, rfl⟩ := s.1.left_surjective b
          exact derivative_root_of_unity_scaling h4 (s.1.root_of_unity_inner_product (.inl a)) (hc a)
        · obtain ⟨a, rfl⟩ := s.1.right_surjective b
          exact derivative_root_of_unity_scaling h4 (s.1.root_of_unity_inner_product (.inr a)) (hd a) }
  obtain ⟨r, c, hc, hr, low⟩ := gaussian_sum_lower_bound_matrix_quadratic_forms hN
  have two : (g + 2) ^ 2 + 2 * g ≤ complexity_bound_gN g N := le_trans (by nlinarith [Nat.zero_le (N ^ 2 + N)])
    (show 4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2)) ≤ _ by unfold complexity_bound_gN; omega)
  have sized : X.conditions (complexity_bound_gN g N) :=
    { card := ⟨by omega, by unfold complexity_bound_gN; omega, by unfold complexity_bound_gN; omega, by
        rw [Fintype.card_fun, c₂, Fintype.card_option, Fintype.card_fin, ← pow_mul, complexity_bound_gN]; omega, by
        rw [← Nat.card_eq_fintype_card, complexity_bound_gN]; omega⟩
      degree := le_trans (b := g * N ^ 2) (by simp [X, sym2_finsupp_zero_or_m_sq, Finsupp.degree_eq_sum])
        (by unfold complexity_bound_gN; omega)
      base := fun s a => by simpa using (s.1.height_bound_2g_base_case hM (.inl a) false).mono (B := complexity_bound_gN g N) (by omega)
      fibre := fun s b => by simpa using (s.1.height_bound_2g_base_case hM (.inr b) true).mono (B := complexity_bound_gN g N) (by omega)
      form := fun s f => ex s.1 f
      upper := fun ξ hξ B hB t ht => by
        have k := (hR N hM _ hξ).shift mv_poly_ring_weighted_homogeneity_frobenius_approximation (le_trans (by unfold complexity_bound_gN; omega) hB) ht
        exact ⟨bounded_below_structure.sign_of_bool (mul_ne_zero two_ne_zero mv_poly_ring_weighted_homogeneity_frobenius_approximation) k, fun s =>
          ⟨fun _ => (up s.1 _ k).1 _ _, fun _ => (up s.1 _ k).1 _ _, (up s.1 _ k).2⟩⟩ }
  refine ⟨_, _, X, r, _, sized, hr, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun s ξ hξ => ?_⟩,
    ⟨c, hc, fun s ξ hξ => ?_⟩, ⟨o, o₁⟩, n, fun P hP => ?_⟩
  · obtain ⟨a, ha⟩ := s.1.symmetric_approximation_existence χ hχ (scaled_lattice_vector_matrix_quadratic_forms_2 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (composed_eval_norm_identity hM _ (reduced_nonnegative_structure.reduced hξ).symm_implies _).trans_le ((reduced_nonnegative_structure.reduced hξ).norm_bound_exponential_decay ha)⟩
  · obtain ⟨f, hf⟩ := low _ (reduced_nonnegative_structure.reduced hξ)
    obtain ⟨f, rfl⟩ := s.1.right_surjective.comp_left f
    refine ⟨f, hf.trans ?_⟩
    have e : W s.1 (construct_lattice_from_symmetric_data N ξ) f =
        (∏ i, s.1.phase (.inr (f i))) * det_option_matrix N (s.1.right ∘ f) (construct_lattice_from_symmetric_data N ξ) := det_mul_column _ _
    change _ ≤ ‖n * W s.1 (construct_lattice_from_symmetric_data N ξ) f ^ 4‖
    rw [e, norm_mul, norm_pow, norm_mul, norm_prod, Complex.norm_natCast,
      Finset.prod_eq_one fun i _ => norm_eq_one_of_pow_eq_one (s.1.root_of_unity_inner_product _) (by positivity), one_mul]
    exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (hn ▸ Nat.pos_of_ne_zero (pow_ne_zero _ hM)))
  · obtain ⟨ξ, rfl⟩ := map_surjective_onto_symmetric hM hP.1
    refine ⟨ξ, hP, ?_, ?_, ?_⟩ <;> simp only [X, W, o₂] <;> rfl

end matrix_quadratic_forms
