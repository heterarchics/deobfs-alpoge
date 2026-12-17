import Proofs.gauss_sum_symplectic_form

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence definable_x equivariance_condition_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range)
open bilinear_form_shift_operator (alternating_bilinear_form_siegel_parabolic_covering evaluate_over_D apply_group_element_at_index structure_morphism_data)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem linear_form_nonzero_image (h0 : quotient_ker_one_minus_sigma_mod_range) {κ : Type} [Fintype κ] {k : height_bounds_and_theta_series_approximation.vector_field_and_frame_conditions} [FiniteDimensional ℚ k] {x : κ → ℂ} (h : triangular_group_structure k x) (ne : x ≠ 0) :
    polynomial_data_structure (scaling_factor_existence x) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  exact (h0.1 _ _).2.1.2 ⟨Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩, fun a b => IntermediateField.isAlgebraic_iff.1
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, div_mem (h _ _) (h _ _)⟩ : k))⟩

theorem scaled_vector_height_bound (h0 : quotient_ker_one_minus_sigma_mod_range) (h1 : main_conjugation_result) {κ κ' : Type} [Fintype κ] [Fintype κ'] {k : height_bounds_and_theta_series_approximation.vector_field_and_frame_conditions} [FiniteDimensional ℚ k] {x : κ → ℂ}
    (h : triangular_group_structure k x) {y : κ' → ℂ} (ne : y ≠ 0) (f : κ' → κ) {s : ℂ} (s0 : s ≠ 0) (e : ∀ i, x (f i) = y i * s) :
    polynomial_data_structure y ∧ minimal_height_height_bounds_and_theta_series_approximation y ≤ minimal_height_height_bounds_and_theta_series_approximation (scaling_factor_existence x) ∧ triangular_group_structure k y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  have r : ∀ a b, y a / y b = scaling_factor_existence x (f a, f b) := fun a b => by rw [scaling_factor_existence, e, e, mul_div_mul_right _ _ s0]
  have a := (h1.1 _ _ ((y i)⁻¹ • y) _ 0 (le_of_factored_as_root_of_unity_times fun a => ⟨1, 1, (f a, f i), one_ne_zero, one_pow 1, by
    rw [← r, one_mul, div_eq_inv_mul]; rfl⟩)).2 (linear_form_nonzero_image h0 h (Function.ne_iff.2 ⟨f i, e i ▸ mul_ne_zero hi s0⟩))
    (smul_ne_zero (inv_ne_zero hi) ne)
  have b := (h1.2.1 _ _ a.1).1 _ hi
  rw [smul_inv_smul₀ hi] at b
  exact ⟨b.1, b.2.trans_le (by simpa using a.2), fun a b => r a b ▸ h _ _⟩

theorem simultaneous_field_extension {I : Type} [Fintype I] (k : height_bounds_and_theta_series_approximation.vector_field_and_frame_conditions) [FiniteDimensional ℚ k] {P : I → height_bounds_and_theta_series_approximation.vector_field_and_frame_conditions → Prop} {b : ℕ}
    (h : ∀ i, ∃ K : height_bounds_and_theta_series_approximation.vector_field_and_frame_conditions, FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ b ∧ ∀ K', K ≤ K' → P i K') :
    ∃ K : height_bounds_and_theta_series_approximation.vector_field_and_frame_conditions, FiniteDimensional ℚ K ∧ k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * b ^ Fintype.card I ∧ ∀ i, P i K := by
  classical
  choose K f d h using h
  suffices H : ∀ s : Finset I, ∃ L : height_bounds_and_theta_series_approximation.vector_field_and_frame_conditions, FiniteDimensional ℚ L ∧ k ≤ L ∧
      Module.finrank ℚ L ≤ Module.finrank ℚ k * b ^ s.card ∧ ∀ i ∈ s, K i ≤ L from
    (H Finset.univ).imp fun L H => ⟨H.1, H.2.1, H.2.2.1, fun i => h i L (H.2.2.2 i (Finset.mem_univ i))⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨k, inferInstance, le_rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨L, _, l1, choice_q_H_pi_bound, m_divisible_by_three⟩ := ih
    refine ⟨L ⊔ K a, inferInstance, le_sup_of_le_left l1, (IntermediateField.finrank_sup_le _ _).trans ?_,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨le_sup_right, fun i hi => le_sup_of_le_left (m_divisible_by_three i hi)⟩⟩
    rw [Finset.card_insert_of_notMem ha, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul choice_q_H_pi_bound (d a)

theorem height_bound_from_rank_lie_algebra_height_and_submodule (h0 : quotient_ker_one_minus_sigma_mod_range) (l_fixes_vector_c : bilinear_form_shift_operator.uniform_scaling_bound) {M : ℕ} {k : height_bounds_and_theta_series_approximation.vector_field_and_frame_conditions} {τ : triplet_structure g} (hk : monotone_predicate_le M k τ) (ne : rational_theta_series M τ ≠ 0) {X : ℝ}
    (d : Module.finrank ℚ k ≤ X) (h : minimal_height_height_bounds_and_theta_series_approximation (rational_theta_series M τ) ≤ X) : bounded_growth_embeddings M k τ (X * X) := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 ne
  have := hk.2.1
  have : NumberField k := {}
  have y0_in_domain_X : (fun i => (⟨_, hk.2.2.2 c i⟩ : k)) ≠ 0 := fun h => div_ne_zero hc hc (congrArg Subtype.val (congrFun h c))
  obtain ⟨s, s0, hs⟩ := l_fixes_vector_c k _ _ y0_in_domain_X
  have d0 : (0 : ℝ) < Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
  rw [((h0.1 _ _).1 _ ⟨k, this, _, _, hc, y0_in_domain_X, fun i => (mul_div_cancel₀ _ hc).symm, (div_mul_cancel₀ _ d0.ne').symm⟩).1,
    div_le_iff₀ d0] at h
  refine ⟨mul_self_nonneg X, s / rational_theta_series M τ c, div_ne_zero (fun h => s0 (Subtype.ext h)) hc, fun i => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact ⟨mul_mem s.2 (hk.2.2.2 c i), (hs i).1.map (k.val.restrictScalars ℤ), fun σ =>
    ((hs i).2 (σ.toRingHom.comp k.val.toRingHom)).trans (Real.exp_le_exp.2 (h.trans (by gcongr; linarith)))⟩

theorem squared_preservation {M : ℕ} (M0 : 0 < M) {τ : triplet_structure g} {C t : ℝ} (h : ∀ y, Real.exp (-t) ≤ ‖box_sum_over_finite_set M τ y‖ ∧ ‖box_sum_over_finite_set M τ y‖ ≤ C) (P x) :
    ∃ a, ‖gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ x‖ ≤ Real.exp (C + t) * ‖definable_x (-J (Fin g) ℤ) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) M P a‖ := by
  have : Nonempty (Fin M) := ⟨⟨0, M0⟩⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖box_sum_over_finite_set M τ P a‖
  have a1 := (h P).1.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ha)
  have a2 := (norm_le_pi_norm _ fun _ => ⟨0, M0⟩).trans (h x).2
  rw [eq_matrix_block_congruence] at a1 a2
  rw [definable_x, show (fun _ => ((⟨0, M0⟩ : Fin M) : ℕ) : fin_g_coproduct g → ℤ) = 0 from rfl, one_zero_id] at a2
  refine ⟨a, a2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left a1 (Real.exp_pos _).le))⟩
  rw [← Real.exp_add, add_neg_cancel_right]
  linarith [Real.add_one_le_exp C]

theorem matrix_vector_identity (v : theta_series_lie_algebra.is_product_function g r ℝ) (j : Fin r) : (v *ᵥ fun i => (fin_enum_to_poly_ring (some ⟨(j, j), le_rfl⟩) i : ℝ)) = vᵀ j :=
  funext fun i => by simp [fin_enum_to_poly_ring, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]

theorem bound_matrix_monotone {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {X Y : ℕ} (h : bounded_rational_submodule U X) (le : X ≤ Y) : bounded_rational_submodule U Y :=
  h.trans (Submodule.span_mono fun _ h => ⟨h.1, h.2.imp fun _ h => ⟨fun i j => (h.1 i j).trans (by exact_mod_cast le), h.2⟩⟩)

theorem trivial_base_result : ext_implies_lie_algebra_height_and_submodule_8 := by
  intro ⟨f, l_fixes_vector_c, _, weight_div_mul_left, _, b, _⟩ h0 h1 n1 period_domain_implies_product_expansion fromBlocks_2 pt dg nat_literal_bound twisted_eval_hom gp c1 g c c0
  refine inf_closed_under_implication (and_of_null_sets (and_of_null_sets (twisted_eval_hom g c c0) (gp g)) (and_of_null_sets (b.2.2.1 g c c0) (f.base_exists_all_c g c c0))) ?_
  rintro M M0 ⟨⟨⟨e₁, twisted_eval_hom⟩, C, gp⟩, ⟨C₀, C0, lo⟩, galois_division_valuation, -⟩ r
  obtain ⟨m, e₂, fromBlocks_2⟩ := fromBlocks_2 (fin_g_coproduct g)
  obtain ⟨e₃, dg⟩ := dg (fin_g_coproduct g)
  obtain ⟨e₄, nat_literal_bound⟩ := nat_literal_bound (fin_g_coproduct g) M (m * r) galois_division_valuation M0
  obtain ⟨e₅, c1⟩ := c1 g r m
  obtain ⟨c₁, n1⟩ := n1 (fin_g_coproduct g) M galois_division_valuation M0
  obtain ⟨A₀, hA⟩ := exists_nat_ge (max C₀ c₁)
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (x + x * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℕ, δ = fun x => (p x + 2) ^ e₂ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ, β = fun x => 2 * (2 * δ x ^ 2 * M) ^ 2 * (C * x ^ 2) * (2 * δ x ^ 2 * M + 2) ^ e₃ *
    (2 * δ x ^ 2 * M + 2) ^ e₃ := ⟨_, rfl⟩
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z : ℕ → ℕ, Z = fun x => C * x ^ 2 * β x ^ Fintype.card (Fin (m * r)) + p x + 2 * (x + A₀ * (x + 1)) +
    (2 * δ x) ^ (2 * Fintype.card (fin_g_coproduct g)) + A₀ * (2 + p x) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : polynomial_growth_bound_matrix_dominated_growth fun x => ((Z x + 2) ^ e₄ + δ x + 2) ^ e₅ + p x := by subst one_point_weighted_sum_probabilistic_independence_bounds hβ hδ hp; fun_prop
  refine ⟨e, fun T k X ⟨hT, hr, boolean_component_weight, _⟩ ⟨_, derive_transcendence_axioms_from_chain, conditional_vector_map, rk, dX, hX⟩ => ?_⟩
  replace hp := congrFun hp X
  replace hδ := congrFun hδ X
  replace hβ := congrFun hβ X
  replace one_point_weighted_sum_probabilistic_independence_bounds := congrFun one_point_weighted_sum_probabilistic_independence_bounds X
  replace he := he X
  beta_reduce at hp hδ hβ one_point_weighted_sum_probabilistic_independence_bounds he
  generalize p X = p at *
  generalize δ X = δ at *
  generalize β X = β at *
  generalize Z X = Z at *
  have double_poly_map : 2 ∣ M := Dvd.dvd.trans ⟨2, rfl⟩ galois_division_valuation
  have d := frame_implies_standard_rational_evaluation f g
  have co := ((b.2.1 g r).1 T hT).2.2.2 M
  have ne := fun N triangular_action_conditions shift_two y => eq_matrix_block_congruence N _ y ▸ (b.1 g N triangular_action_conditions shift_two _ hr.1).1 y
  simp only [eq_matrix_block_congruence] at co
  have z0 : ∀ v : theta_series_lie_algebra.is_product_function g r ℝ, v *ᵥ evaluate_over_D 0 = 0 := fun v => by simp [show evaluate_over_D (0 : Fin r → ℤ) = 0 from funext fun _ => Int.cast_zero]
  have integer_matrix_one : ∀ (v : theta_series_lie_algebra.is_product_function g r ℝ) j, v *ᵥ evaluate_over_D (Pi.single j 1) = vᵀ j := fun v j => funext fun i => by
    simp [mulVec, dotProduct, evaluate_over_D, Pi.single_apply]
  have nu : rational_theta_series M (delta_i T) = definable_x (-J (Fin g) ℤ) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra (delta_i T)) M 0 := funext fun a => by
    rw [gauss_sum_nat_to_lattice_scaling (frame_implies_standard_rational_evaluation f) hr.1]
    simp [definable_x, structure_morphism_data, alternating_bilinear_form_siegel_parabolic_covering, theta_zero_x]
  have s0 := scaled_vector_height_bound h0 h1 rk (ne M M0 double_poly_map 0) (fun a => (none, a)) one_ne_zero fun a => by rw [(co (none, a)).2, nu, mul_one]
  have coordinate_in_W_one := fun j a => (co (some ⟨(j, j), le_rfl⟩, a)).1
  simp only [matrix_vector_identity] at coordinate_in_W_one
  have s1 := fun j => scaled_vector_height_bound h0 h1 rk (ne M M0 double_poly_map ((abs_ev T)ᵀ j)) (fun a => (some ⟨(j, j), le_rfl⟩, a)) (torus_fourier_theta_series.complex_exp_ne_zero_torus_fourier_theta_series _) (coordinate_in_W_one j)
  clear co coordinate_in_W_one b weight_div_mul_left hT rk
  generalize delta_i T = τ at *
  generalize abs_ev T = v at *
  have hk : monotone_predicate_le M k τ := ⟨hr.1, derive_transcendence_axioms_from_chain, conditional_vector_map, fun a b => by rw [growth_factor_growth_sequence_moments, nu]; exact s0.2.2 _ _⟩
  have T' := (d.2 τ hr.1).1
  have schwarz_form_and_metric_smoothness : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, 𝔩, hl, block_matrix_assembly⟩ := twisted_eval_hom τ k _ hr hk (height_bound_from_rank_lie_algebra_height_and_submodule h0 l_fixes_vector_c hk (nu ▸ ne M M0 double_poly_map 0) dX (nu ▸ s0.2.1.trans hX))
  clear twisted_eval_hom
  have restrict_first_coords : (Module.finrank ℚ k + X * X + 2 : ℝ) ^ e₁ ≤ p := by
    rw [hp]
    push_cast
    gcongr
  obtain ⟨A, D, a1, a2⟩ := fromBlocks_2 _ _ p T'.to_mvpolynomial d.1 (Nat.cast_nonneg _) (monotone_in_Y_bound card_le_two_pow_T restrict_first_coords)
  clear fromBlocks_2
  rw [show ((p : ℝ) + 2) ^ e₂ = δ by exact_mod_cast hδ.symm] at a1
  have h_delta_bound_8 : ∀ l, D l ≤ δ := fun l => by exact_mod_cast (a1 l).2.1
  obtain ⟨k₁, _, l1, d1, gp⟩ := gp τ k hk
  replace d1 := d1.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.cast_le.1 dX) 2))
  have nz : nonvanishing_on_set_homogeneous_polynomial_nonvanishing (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) := fun P => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (ne 2 two_pos dvd_rfl P)
    exact ⟨a, by convert right_ne_zero_of_mul ha using 3; ext i; simp [bilinear_form_shift_operator.unit_factor_two, apply_group_element_at_index]⟩
  replace pt := fun l P k => pt _ _ _ _ (A l) (D l) M P k T' nz (period_domain_implies_product_expansion.2 g τ hr.1) (a1 l).1 M0 double_poly_map
  have triangular_action_conditions : ∀ l, 0 < 2 * D l ^ 2 * M := fun l => by have := (a1 l).1.1; positivity
  obtain ⟨k₂, _, choice_q_H_pi_bound, d2, r2⟩ := simultaneous_field_extension k₁ (b := β) (P := fun (i : Fin (m * r)) K => triangular_group_structure K (definable_x (-J (Fin g) ℤ) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) M
      ((D i.divNat : ℝ)⁻¹ • toR (omega_is_good (extract_off_diagonal_block_lie_algebra_height_and_submodule (A i.divNat))) *ᵥ vᵀ i.modNat))) fun i => by
    have G := fun K (le : k₁ ≤ K) σ hσ => gp r v K le (fun j a b => le (l1 ((s1 j).2.2 a b))) σ hσ _ (triangular_action_conditions i.divNat)
    obtain ⟨K₁, _, u1, one_le_y_x, w_of_EE_identity⟩ := root_adjoin_finite_extension_bound k₁ (n := 2 * (2 * D i.divNat ^ 2 * M) ^ 2) (by have := triangular_action_conditions i.divNat; positivity)
    have : NumberField K₁ := {}
    obtain ⟨K₂, _, double_submodule_via_product, w_of_WEx_identity, y2⟩ := dg _ _ _ K₁ _ _ T' (triangular_action_conditions _) fun σ hσ => G K₁ u1 σ hσ (Pi.single i.modNat 1)
    have : NumberField K₂ := {}
    obtain ⟨K₃, _, triple_product_of_t_minus_one_is_zero, W_cubed_zero, h_zero_set_cover⟩ := dg _ _ _ K₂ _ _ T' (triangular_action_conditions _) fun σ hσ => G K₂ (u1.trans double_submodule_via_product) σ hσ 0
    rw [integer_matrix_one] at y2
    rw [z0] at h_zero_set_cover
    refine ⟨K₃, inferInstance, W_cubed_zero.trans ((Nat.mul_le_mul_right _ (w_of_WEx_identity.trans (Nat.mul_le_mul_right _ w_of_EE_identity))).trans ?_),
      fun K le a b => le ((pt _ _ K₃).2 (triple_product_of_t_minus_one_is_zero (double_submodule_via_product one_le_y_x)) (fun a b => triple_product_of_t_minus_one_is_zero (y2 a b)) h_zero_set_cover a b)⟩
    have := h_delta_bound_8 i.divNat
    rw [hβ]
    gcongr
  clear dg
  have : NumberField k₂ := {}
  obtain ⟨𝒜, shift_two, -, degree_triple⟩ := n1 _ _ _ g T' (gaussian_sum_period_domain.two_pow_d_le_D g τ hr.1) (by simp) s0.1
  clear n1
  have p0 : 0 ≤ minimal_height_height_bounds_and_theta_series_approximation (definable_x (-J (Fin g) ℤ) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) M 0) := s0.1.elim fun t h =>
    ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  have hC : c₁ * (minimal_height_height_bounds_and_theta_series_approximation (definable_x (-J (Fin g) ℤ) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) M 0) + 1) ≤ A₀ * (X + 1) :=
    mul_le_mul ((le_max_right _ _).trans hA) (by linarith [s0.2.1]) (by linarith) (Nat.cast_nonneg _)
  have twist_unit : ∀ y : ℕ, y ≤ Z → ∀ {t : ℝ}, t ≤ y → t ≤ Z := fun y h t ht => ht.trans (Nat.cast_le.2 h)
  have R := nat_literal_bound _ _ _ g k₂ Z (of fun i : Fin (m * r) => (D i.divNat : ℝ)⁻¹ • toR (omega_is_good (extract_off_diagonal_block_lie_algebra_height_and_submodule (A i.divNat))) *ᵥ vᵀ i.modNat)ᵀ
    T' (gaussian_sum_period_domain.two_pow_d_le_D g τ hr.1) (by simp) d.1 (Nat.cast_le.2 (d2.trans ((Nat.mul_le_mul_right _ d1).trans (by omega))))
    (fun i j => twist_unit p (by omega) ((abs_neg _).trans_le ((bound_iterated i j).trans restrict_first_coords))) s0.1 (twist_unit X (by omega) (s0.2.1.trans hX))
    (fun i => by
      have q_bracket_bound := (degree_triple _ ((shift_two _).2 (s1 i.modNat).1)).1 _ (triangular_action_conditions i.divNat) (dvd_mul_left _ _)
      have pm_identity := (degree_triple _ ((shift_two _).2 s0.1)).1 _ (triangular_action_conditions i.divNat) (dvd_mul_left _ _)
      refine ((pt _ _ k).1 q_bracket_bound.1 pm_identity.1).imp_right fun h => twist_unit (2 * (X + A₀ * (X + 1)) +
        (2 * δ) ^ (2 * Fintype.card (fin_g_coproduct g))) (by omega) (h.trans ?_)
      have := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (a1 i.divNat).2.1 zero_le_two)
        (2 * Fintype.card (fin_g_coproduct g))
      push_cast
      linarith [q_bracket_bound.2, pm_identity.2, s0.2.1, (s1 i.modNat).2.1])
    (fun P x => (squared_preservation M0 (lo τ hr) P x).imp fun a h => h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (twist_unit (A₀ * (2 + p)) (by omega) (by
        push_cast
        nlinarith [(le_max_left _ _).trans hA, mul_le_mul_of_nonneg_left (k_leq_R_bound.trans restrict_first_coords) C0.le, Nat.cast_nonneg (α := ℝ) p])))
      (norm_nonneg _))) (gp _ _ k₂ choice_q_H_pi_bound r2)
  obtain ⟨q, v₀, U, q0, one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term⟩ := c1 τ hr.1 v (fun l => extract_off_diagonal_block_lie_algebra_height_and_submodule (A l)) D ((Z + 2) ^ e₄ + δ) boolean_component_weight (fun l => ⟨(a1 l).1.1,
    (h_delta_bound_8 l).trans (by omega), (a1 l).2.2.1, fun i j => (show |A l (i, 0) (j, 1)| ≤ δ by exact_mod_cast (a1 l).2.2.2 _ _).trans
      (by omega)⟩) a2 (R.mono (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) δ]))
  have perm_cond_apply : (p : ℝ) ≤ (X + 2) ^ e := by exact_mod_cast (Nat.le_add_left _ _).trans he
  replace he := (Nat.le_add_right _ _).trans he
  exact ⟨𝔩, q, v₀, U, hl, monotone_in_Y_bound block_matrix_assembly (restrict_first_coords.trans perm_cond_apply), monotone_in_Y_bound card_le_two_pow_T (restrict_first_coords.trans perm_cond_apply), q0, one_le_y_x.trans he,
    fun i j => (y2 i j).trans (by exact_mod_cast he), bound_matrix_monotone h_zero_set_cover he, def_delta_weighted_term⟩

end theta_series_lie_algebra.lie_algebra_height_and_submodule
